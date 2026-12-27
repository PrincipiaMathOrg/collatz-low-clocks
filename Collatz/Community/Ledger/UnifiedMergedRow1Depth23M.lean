import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 M: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23M
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 5611889 (mod 8388608): B = 6464896210 (mod 9663676416), clock 30, endpoint 259180166 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨6464896210, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6464896210 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 5611954 (mod 8388608): B = 6464971090 (mod 9663676416), clock 30, endpoint 777549503 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨6464971090, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6464971090 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 5612111 (mod 8388608): B = 6465151954 (mod 9663676416), clock 30, endpoint 86396807 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨6465151954, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6465151954 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 5612121 (mod 8388608): B = 6465163474 (mod 9663676416), clock 30, endpoint 777572642 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨6465163474, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6465163474 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 5612296 (mod 8388608): B = 6465365074 (mod 9663676416), clock 30, endpoint 777596888 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨6465365074, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6465365074 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 5612535 (mod 8388608): B = 6465640402 (mod 9663676416), clock 30, endpoint 259210001 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨6465640402, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6465640402 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 5612634 (mod 8388608): B = 6465754450 (mod 9663676416), clock 30, endpoint 259214573 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨6465754450, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6465754450 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 5612691 (mod 8388608): B = 6465820114 (mod 9663676416), clock 30, endpoint 777651617 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨6465820114, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6465820114 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 5613731 (mod 8388608): B = 6467018194 (mod 9663676416), clock 30, endpoint 86421746 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨6467018194, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6467018194 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 5614377 (mod 8388608): B = 6467762386 (mod 9663676416), clock 30, endpoint 86431691 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨6467762386, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6467762386 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5614511 (mod 8388608): B = 6467916754 (mod 9663676416), clock 30, endpoint 259301261 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨6467916754, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6467916754 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5614591 (mod 8388608): B = 6468008914 (mod 9663676416), clock 30, endpoint 777914867 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨6468008914, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468008914 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 5614686 (mod 8388608): B = 6468118354 (mod 9663676416), clock 30, endpoint 259309343 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨6468118354, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468118354 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5614757 (mod 8388608): B = 6468200146 (mod 9663676416), clock 30, endpoint 86437541 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨6468200146, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468200146 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 5614939 (mod 8388608): B = 6468409810 (mod 9663676416), clock 30, endpoint 28813448 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨6468409810, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468409810 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 5615007 (mod 8388608): B = 6468488146 (mod 9663676416), clock 30, endpoint 777972503 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨6468488146, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468488146 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 5615261 (mod 8388608): B = 6468780754 (mod 9663676416), clock 30, endpoint 259335899 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨6468780754, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468780754 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5615339 (mod 8388608): B = 6468870610 (mod 9663676416), clock 30, endpoint 259339502 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨6468870610, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468870610 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5615417 (mod 8388608): B = 6468960466 (mod 9663676416), clock 30, endpoint 86447702 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨6468960466, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468960466 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5615966 (mod 8388608): B = 6469592914 (mod 9663676416), clock 30, endpoint 2334316124 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨6469592914, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6469592914 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5616581 (mod 8388608): B = 6470301394 (mod 9663676416), clock 30, endpoint 86465621 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨6470301394, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6470301394 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5617011 (mod 8388608): B = 6470796754 (mod 9663676416), clock 30, endpoint 778250162 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨6470796754, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6470796754 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5617111 (mod 8388608): B = 6470911954 (mod 9663676416), clock 30, endpoint 2334792053 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨6470911954, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6470911954 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5617215 (mod 8388608): B = 6471031762 (mod 9663676416), clock 30, endpoint 2334835280 + 3486784401 z. -/
def route23 : Chain :=
  ⟨⟨6471031762, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6471031762 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5617493 (mod 8388608): B = 6471352018 (mod 9663676416), clock 30, endpoint 86479661 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨6471352018, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6471352018 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5617721 (mod 8388608): B = 6471614674 (mod 9663676416), clock 30, endpoint 86483171 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨6471614674, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6471614674 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5617802 (mod 8388608): B = 6471707986 (mod 9663676416), clock 30, endpoint 259453253 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨6471707986, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6471707986 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5617911 (mod 8388608): B = 6471833554 (mod 9663676416), clock 30, endpoint 86486096 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨6471833554, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6471833554 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5617940 (mod 8388608): B = 6471866962 (mod 9663676416), clock 30, endpoint 778378877 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨6471866962, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6471866962 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5618093 (mod 8388608): B = 6472043218 (mod 9663676416), clock 30, endpoint 9609878 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨6472043218, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6472043218 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5618270 (mod 8388608): B = 6472247122 (mod 9663676416), clock 30, endpoint 778424600 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨6472247122, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6472247122 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5618320 (mod 8388608): B = 6472304722 (mod 9663676416), clock 30, endpoint 778431527 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨6472304722, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6472304722 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5618374 (mod 8388608): B = 6472366930 (mod 9663676416), clock 30, endpoint 86493224 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨6472366930, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6472366930 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5618861 (mod 8388608): B = 6472927954 (mod 9663676416), clock 30, endpoint 86500721 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨6472927954, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6472927954 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5619151 (mod 8388608): B = 6473262034 (mod 9663676416), clock 30, endpoint 778546667 + 1162261467 z. -/
def route34 : Chain :=
  ⟨⟨6473262034, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6473262034 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5619418 (mod 8388608): B = 6473569618 (mod 9663676416), clock 30, endpoint 7007252915 + 10460353203 z. -/
def route35 : Chain :=
  ⟨⟨6473569618, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6473569618 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5619545 (mod 8388608): B = 6473715922 (mod 9663676416), clock 30, endpoint 86511251 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨6473715922, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6473715922 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5619710 (mod 8388608): B = 6473906002 (mod 9663676416), clock 30, endpoint 259541372 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨6473906002, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6473906002 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5619854 (mod 8388608): B = 6474071890 (mod 9663676416), clock 30, endpoint 259548023 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨6474071890, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6474071890 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5619889 (mod 8388608): B = 6474112210 (mod 9663676416), clock 30, endpoint 778648916 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨6474112210, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6474112210 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5620156 (mod 8388608): B = 6474419794 (mod 9663676416), clock 30, endpoint 259561970 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨6474419794, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6474419794 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5620440 (mod 8388608): B = 6474746962 (mod 9663676416), clock 30, endpoint 2336175773 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨6474746962, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6474746962 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5620550 (mod 8388608): B = 6474873682 (mod 9663676416), clock 30, endpoint 778740500 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨6474873682, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6474873682 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5620729 (mod 8388608): B = 6475079890 (mod 9663676416), clock 30, endpoint 9614387 + 14348907 z. -/
def route43 : Chain :=
  ⟨⟨6475079890, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6475079890 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5620968 (mod 8388608): B = 6475355218 (mod 9663676416), clock 30, endpoint 778798415 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨6475355218, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6475355218 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5621231 (mod 8388608): B = 6475658194 (mod 9663676416), clock 30, endpoint 86537207 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨6475658194, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6475658194 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5621267 (mod 8388608): B = 6475699666 (mod 9663676416), clock 30, endpoint 259613282 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨6475699666, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6475699666 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5621445 (mod 8388608): B = 6475904722 (mod 9663676416), clock 30, endpoint 778864511 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨6475904722, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6475904722 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5621566 (mod 8388608): B = 6476044114 (mod 9663676416), clock 30, endpoint 86542364 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨6476044114, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6476044114 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5621779 (mod 8388608): B = 6476289490 (mod 9663676416), clock 30, endpoint 778910780 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨6476289490, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6476289490 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5622676 (mod 8388608): B = 6477322834 (mod 9663676416), clock 30, endpoint 779035061 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨6477322834, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6477322834 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 5623094 (mod 8388608): B = 6477804370 (mod 9663676416), clock 30, endpoint 779092976 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨6477804370, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6477804370 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 5623374 (mod 8388608): B = 6478126930 (mod 9663676416), clock 30, endpoint 2337395312 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨6478126930, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6478126930 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 5623550 (mod 8388608): B = 6478329682 (mod 9663676416), clock 30, endpoint 779156156 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨6478329682, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6478329682 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 5624387 (mod 8388608): B = 6479293906 (mod 9663676416), clock 30, endpoint 28861931 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨6479293906, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6479293906 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 5624440 (mod 8388608): B = 6479354962 (mod 9663676416), clock 30, endpoint 86586608 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨6479354962, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6479354962 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 5624668 (mod 8388608): B = 6479617618 (mod 9663676416), clock 30, endpoint 86590118 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨6479617618, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6479617618 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 5624815 (mod 8388608): B = 6479786962 (mod 9663676416), clock 30, endpoint 259777145 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨6479786962, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6479786962 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 5625670 (mod 8388608): B = 6480771922 (mod 9663676416), clock 30, endpoint 86605544 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨6480771922, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6480771922 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 5625744 (mod 8388608): B = 6480857170 (mod 9663676416), clock 30, endpoint 779460140 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨6480857170, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6480857170 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 5626275 (mod 8388608): B = 6481468882 (mod 9663676416), clock 30, endpoint 86614859 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨6481468882, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6481468882 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 5626353 (mod 8388608): B = 6481558738 (mod 9663676416), clock 30, endpoint 259848173 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨6481558738, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6481558738 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 5626718 (mod 8388608): B = 6481979218 (mod 9663676416), clock 30, endpoint 2338785272 + 3486784401 z. -/
def route62 : Chain :=
  ⟨⟨6481979218, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6481979218 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 5626910 (mod 8388608): B = 6482200402 (mod 9663676416), clock 30, endpoint 2338865075 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨6482200402, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6482200402 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 5626915 (mod 8388608): B = 6482206162 (mod 9663676416), clock 30, endpoint 259874129 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨6482206162, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6482206162 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 5627497 (mod 8388608): B = 6482876626 (mod 9663676416), clock 30, endpoint 779703023 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨6482876626, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6482876626 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 5627518 (mod 8388608): B = 6482900818 (mod 9663676416), clock 30, endpoint 86633993 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨6482900818, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6482900818 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 5627786 (mod 8388608): B = 6483209554 (mod 9663676416), clock 30, endpoint 779743064 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨6483209554, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6483209554 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 5627974 (mod 8388608): B = 6483426130 (mod 9663676416), clock 30, endpoint 86641013 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨6483426130, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6483426130 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 5628461 (mod 8388608): B = 6483987154 (mod 9663676416), clock 30, endpoint 28882838 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨6483987154, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6483987154 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 5628658 (mod 8388608): B = 6484214098 (mod 9663676416), clock 30, endpoint 86651543 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨6484214098, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6484214098 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 5628823 (mod 8388608): B = 6484404178 (mod 9663676416), clock 30, endpoint 259962248 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨6484404178, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6484404178 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 5628975 (mod 8388608): B = 6484579282 (mod 9663676416), clock 30, endpoint 259969268 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨6484579282, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6484579282 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 5629175 (mod 8388608): B = 6484809682 (mod 9663676416), clock 30, endpoint 28886501 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨6484809682, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6484809682 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 5629241 (mod 8388608): B = 6484885714 (mod 9663676416), clock 30, endpoint 259981553 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨6484885714, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6484885714 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 5629311 (mod 8388608): B = 6484966354 (mod 9663676416), clock 30, endpoint 86661596 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨6484966354, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6484966354 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 5629877 (mod 8388608): B = 6485618386 (mod 9663676416), clock 30, endpoint 260010926 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨6485618386, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6485618386 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 5630195 (mod 8388608): B = 6485984722 (mod 9663676416), clock 30, endpoint 780076838 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨6485984722, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6485984722 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 5630201 (mod 8388608): B = 6485991634 (mod 9663676416), clock 30, endpoint 28891766 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨6485991634, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6485991634 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 5630378 (mod 8388608): B = 6486195538 (mod 9663676416), clock 30, endpoint 7020919721 + 10460353203 z. -/
def route79 : Chain :=
  ⟨⟨6486195538, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6486195538 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 5630543 (mod 8388608): B = 6486385618 (mod 9663676416), clock 30, endpoint 28893521 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨6486385618, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6486385618 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 5631089 (mod 8388608): B = 6487014610 (mod 9663676416), clock 30, endpoint 780200702 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨6487014610, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6487014610 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 5631295 (mod 8388608): B = 6487251922 (mod 9663676416), clock 30, endpoint 780229244 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨6487251922, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6487251922 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 5631339 (mod 8388608): B = 6487302610 (mod 9663676416), clock 30, endpoint 260078447 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨6487302610, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6487302610 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 5631627 (mod 8388608): B = 6487634386 (mod 9663676416), clock 30, endpoint 260091749 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨6487634386, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6487634386 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 5631798 (mod 8388608): B = 6487831378 (mod 9663676416), clock 30, endpoint 2340896807 + 3486784401 z. -/
def route85 : Chain :=
  ⟨⟨6487831378, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6487831378 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 5632071 (mod 8388608): B = 6488145874 (mod 9663676416), clock 30, endpoint 86704085 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨6488145874, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6488145874 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 5632126 (mod 8388608): B = 6488209234 (mod 9663676416), clock 30, endpoint 7023099431 + 10460353203 z. -/
def route87 : Chain :=
  ⟨⟨6488209234, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6488209234 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 5632275 (mod 8388608): B = 6488380882 (mod 9663676416), clock 30, endpoint 86707226 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨6488380882, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6488380882 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 5633394 (mod 8388608): B = 6489669970 (mod 9663676416), clock 30, endpoint 780520070 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨6489669970, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6489669970 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 5633560 (mod 8388608): B = 6489861202 (mod 9663676416), clock 30, endpoint 780543065 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨6489861202, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6489861202 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 5633634 (mod 8388608): B = 6489946450 (mod 9663676416), clock 30, endpoint 260184440 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨6489946450, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6489946450 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 5633849 (mod 8388608): B = 6490194130 (mod 9663676416), clock 30, endpoint 28910486 + 43046721 z. -/
def route92 : Chain :=
  ⟨⟨6490194130, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6490194130 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 5633895 (mod 8388608): B = 6490247122 (mod 9663676416), clock 30, endpoint 86732165 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨6490247122, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6490247122 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 5634009 (mod 8388608): B = 6490378450 (mod 9663676416), clock 30, endpoint 86733920 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨6490378450, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6490378450 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 5634520 (mod 8388608): B = 6490967122 (mod 9663676416), clock 30, endpoint 780676076 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨6490967122, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6490967122 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 5634820 (mod 8388608): B = 6491312722 (mod 9663676416), clock 30, endpoint 260239214 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨6491312722, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6491312722 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 5634842 (mod 8388608): B = 6491338066 (mod 9663676416), clock 30, endpoint 780720689 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨6491338066, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6491338066 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 5634994 (mod 8388608): B = 6491513170 (mod 9663676416), clock 30, endpoint 780741749 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨6491513170, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6491513170 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 5635329 (mod 8388608): B = 6491899090 (mod 9663676416), clock 30, endpoint 260262722 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨6491899090, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6491899090 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 5635569 (mod 8388608): B = 6492175570 (mod 9663676416), clock 30, endpoint 780821417 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨6492175570, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6492175570 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 5635618 (mod 8388608): B = 6492232018 (mod 9663676416), clock 30, endpoint 260276069 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨6492232018, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6492232018 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 5635694 (mod 8388608): B = 6492319570 (mod 9663676416), clock 30, endpoint 260279579 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨6492319570, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6492319570 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 5635731 (mod 8388608): B = 6492362194 (mod 9663676416), clock 30, endpoint 260281289 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨6492362194, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6492362194 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 5635833 (mod 8388608): B = 6492479698 (mod 9663676416), clock 30, endpoint 86762000 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨6492479698, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6492479698 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 5636009 (mod 8388608): B = 6492682450 (mod 9663676416), clock 30, endpoint 780882383 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨6492682450, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6492682450 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 5636063 (mod 8388608): B = 6492744658 (mod 9663676416), clock 30, endpoint 780889862 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨6492744658, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6492744658 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 5636175 (mod 8388608): B = 6492873682 (mod 9663676416), clock 30, endpoint 2342716139 + 3486784401 z. -/
def route107 : Chain :=
  ⟨⟨6492873682, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6492873682 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 5637811 (mod 8388608): B = 6494758354 (mod 9663676416), clock 30, endpoint 781132052 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨6494758354, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6494758354 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 5639030 (mod 8388608): B = 6496162642 (mod 9663676416), clock 30, endpoint 260433650 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨6496162642, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6496162642 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 5639662 (mod 8388608): B = 6496890706 (mod 9663676416), clock 30, endpoint 2344165535 + 3486784401 z. -/
def route110 : Chain :=
  ⟨⟨6496890706, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6496890706 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 5640235 (mod 8388608): B = 6497550802 (mod 9663676416), clock 30, endpoint 781467902 + 1162261467 z. -/
def route111 : Chain :=
  ⟨⟨6497550802, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6497550802 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 5641022 (mod 8388608): B = 6498457426 (mod 9663676416), clock 30, endpoint 260525648 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨6498457426, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6498457426 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 5641265 (mod 8388608): B = 6498737362 (mod 9663676416), clock 30, endpoint 260536871 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨6498737362, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6498737362 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 5641631 (mod 8388608): B = 6499158994 (mod 9663676416), clock 30, endpoint 781661321 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨6499158994, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6499158994 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 5642063 (mod 8388608): B = 6499656658 (mod 9663676416), clock 30, endpoint 260573726 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨6499656658, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6499656658 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 5642226 (mod 8388608): B = 6499844434 (mod 9663676416), clock 30, endpoint 2345231279 + 3486784401 z. -/
def route116 : Chain :=
  ⟨⟨6499844434, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6499844434 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 5642747 (mod 8388608): B = 6500444626 (mod 9663676416), clock 30, endpoint 260605316 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨6500444626, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6500444626 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 5643070 (mod 8388608): B = 6500816722 (mod 9663676416), clock 30, endpoint 781860701 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨6500816722, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6500816722 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 5643086 (mod 8388608): B = 6500835154 (mod 9663676416), clock 30, endpoint 781862915 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨6500835154, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6500835154 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 5643141 (mod 8388608): B = 6500898514 (mod 9663676416), clock 30, endpoint 260623514 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨6500898514, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6500898514 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 5643173 (mod 8388608): B = 6500935378 (mod 9663676416), clock 30, endpoint 260624990 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨6500935378, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6500935378 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 5643314 (mod 8388608): B = 6501097810 (mod 9663676416), clock 30, endpoint 781894505 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨6501097810, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6501097810 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 5643352 (mod 8388608): B = 6501141586 (mod 9663676416), clock 30, endpoint 781899770 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨6501141586, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6501141586 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 5643466 (mod 8388608): B = 6501272914 (mod 9663676416), clock 30, endpoint 781915565 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨6501272914, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6501272914 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 5643591 (mod 8388608): B = 6501416914 (mod 9663676416), clock 30, endpoint 260644295 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨6501416914, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6501416914 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 5644100 (mod 8388608): B = 6502003282 (mod 9663676416), clock 30, endpoint 260667803 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨6502003282, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6502003282 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 5644102 (mod 8388608): B = 6502005586 (mod 9663676416), clock 30, endpoint 28963100 + 43046721 z. -/
def route127 : Chain :=
  ⟨⟨6502005586, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6502005586 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 5644229 (mod 8388608): B = 6502151890 (mod 9663676416), clock 30, endpoint 260673761 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨6502151890, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6502151890 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 5644306 (mod 8388608): B = 6502240594 (mod 9663676416), clock 30, endpoint 2346095846 + 3486784401 z. -/
def route129 : Chain :=
  ⟨⟨6502240594, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6502240594 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 5644344 (mod 8388608): B = 6502284370 (mod 9663676416), clock 30, endpoint 2346111641 + 3486784401 z. -/
def route130 : Chain :=
  ⟨⟨6502284370, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6502284370 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 5644682 (mod 8388608): B = 6502673746 (mod 9663676416), clock 30, endpoint 782084045 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨6502673746, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6502673746 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 5644686 (mod 8388608): B = 6502678354 (mod 9663676416), clock 30, endpoint 2346253796 + 3486784401 z. -/
def route132 : Chain :=
  ⟨⟨6502678354, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6502678354 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 5644791 (mod 8388608): B = 6502799314 (mod 9663676416), clock 30, endpoint 782099147 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨6502799314, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6502799314 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 5644910 (mod 8388608): B = 6502936402 (mod 9663676416), clock 30, endpoint 782115635 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨6502936402, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6502936402 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 5645457 (mod 8388608): B = 6503566546 (mod 9663676416), clock 30, endpoint 782191424 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨6503566546, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6503566546 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 5645470 (mod 8388608): B = 6503581522 (mod 9663676416), clock 30, endpoint 782193224 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨6503581522, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6503581522 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 5646159 (mod 8388608): B = 6504375250 (mod 9663676416), clock 30, endpoint 782288687 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨6504375250, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6504375250 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 5646437 (mod 8388608): B = 6504695506 (mod 9663676416), clock 30, endpoint 782327204 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨6504695506, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6504695506 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 5647095 (mod 8388608): B = 6505453522 (mod 9663676416), clock 30, endpoint 86935376 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨6505453522, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6505453522 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 5647160 (mod 8388608): B = 6505528402 (mod 9663676416), clock 30, endpoint 7041846395 + 10460353203 z. -/
def route140 : Chain :=
  ⟨⟨6505528402, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6505528402 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 5647267 (mod 8388608): B = 6505651666 (mod 9663676416), clock 30, endpoint 260814068 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨6505651666, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6505651666 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 5648121 (mod 8388608): B = 6506635474 (mod 9663676416), clock 30, endpoint 86951171 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨6506635474, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6506635474 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 5648148 (mod 8388608): B = 6506666578 (mod 9663676416), clock 30, endpoint 782564267 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨6506666578, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6506666578 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 5648326 (mod 8388608): B = 6506871634 (mod 9663676416), clock 30, endpoint 260862977 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨6506871634, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6506871634 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 5649109 (mod 8388608): B = 6507773650 (mod 9663676416), clock 30, endpoint 260899139 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨6507773650, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6507773650 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 5649162 (mod 8388608): B = 6507834706 (mod 9663676416), clock 30, endpoint 260901587 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨6507834706, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6507834706 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 5649300 (mod 8388608): B = 6507993682 (mod 9663676416), clock 30, endpoint 782723879 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨6507993682, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6507993682 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 5649490 (mod 8388608): B = 6508212562 (mod 9663676416), clock 30, endpoint 782750204 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨6508212562, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6508212562 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 5649511 (mod 8388608): B = 6508236754 (mod 9663676416), clock 30, endpoint 260917706 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨6508236754, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6508236754 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 5649984 (mod 8388608): B = 6508781650 (mod 9663676416), clock 30, endpoint 782818649 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨6508781650, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6508781650 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 5650358 (mod 8388608): B = 6509212498 (mod 9663676416), clock 30, endpoint 28995203 + 43046721 z. -/
def route151 : Chain :=
  ⟨⟨6509212498, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6509212498 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 5650494 (mod 8388608): B = 6509369170 (mod 9663676416), clock 30, endpoint 86987702 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨6509369170, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6509369170 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 5651064 (mod 8388608): B = 6510025810 (mod 9663676416), clock 30, endpoint 782968286 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨6510025810, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510025810 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 5651191 (mod 8388608): B = 6510172114 (mod 9663676416), clock 30, endpoint 28999478 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨6510172114, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510172114 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 5651209 (mod 8388608): B = 6510192850 (mod 9663676416), clock 30, endpoint 86998709 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨6510192850, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510192850 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 5651302 (mod 8388608): B = 6510299986 (mod 9663676416), clock 30, endpoint 783001262 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨6510299986, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510299986 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 5651412 (mod 8388608): B = 6510426706 (mod 9663676416), clock 30, endpoint 261005501 + 387420489 z. -/
def route157 : Chain :=
  ⟨⟨6510426706, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510426706 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 5651416 (mod 8388608): B = 6510431314 (mod 9663676416), clock 30, endpoint 783017057 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨6510431314, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510431314 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 5651494 (mod 8388608): B = 6510521170 (mod 9663676416), clock 30, endpoint 783027863 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨6510521170, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510521170 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 5651733 (mod 8388608): B = 6510796498 (mod 9663676416), clock 30, endpoint 29002259 + 43046721 z. -/
def route160 : Chain :=
  ⟨⟨6510796498, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510796498 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 5651754 (mod 8388608): B = 6510820690 (mod 9663676416), clock 30, endpoint 261021296 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨6510820690, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510820690 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 5651792 (mod 8388608): B = 6510864466 (mod 9663676416), clock 30, endpoint 261023051 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨6510864466, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510864466 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 5652210 (mod 8388608): B = 6511346002 (mod 9663676416), clock 30, endpoint 261042356 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨6511346002, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6511346002 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 5652894 (mod 8388608): B = 6512133970 (mod 9663676416), clock 30, endpoint 261073946 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨6512133970, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6512133970 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 5653514 (mod 8388608): B = 6512848210 (mod 9663676416), clock 30, endpoint 783307739 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨6512848210, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6512848210 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 5653599 (mod 8388608): B = 6512946130 (mod 9663676416), clock 30, endpoint 2349958547 + 3486784401 z. -/
def route166 : Chain :=
  ⟨⟨6512946130, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6512946130 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 5653639 (mod 8388608): B = 6512992210 (mod 9663676416), clock 30, endpoint 261108353 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨6512992210, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6512992210 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 5654095 (mod 8388608): B = 6513517522 (mod 9663676416), clock 30, endpoint 261129413 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨6513517522, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6513517522 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 5654654 (mod 8388608): B = 6514161490 (mod 9663676416), clock 30, endpoint 783465689 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨6514161490, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6514161490 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 5655312 (mod 8388608): B = 6514919506 (mod 9663676416), clock 30, endpoint 783556856 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨6514919506, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6514919506 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 5655608 (mod 8388608): B = 6515260498 (mod 9663676416), clock 30, endpoint 2350793603 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨6515260498, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6515260498 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 5655710 (mod 8388608): B = 6515378002 (mod 9663676416), clock 30, endpoint 783612002 + 1162261467 z. -/
def route172 : Chain :=
  ⟨⟨6515378002, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6515378002 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 5655950 (mod 8388608): B = 6515654482 (mod 9663676416), clock 30, endpoint 2350935758 + 3486784401 z. -/
def route173 : Chain :=
  ⟨⟨6515654482, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6515654482 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 5656494 (mod 8388608): B = 6516281170 (mod 9663676416), clock 30, endpoint 2351161874 + 3486784401 z. -/
def route174 : Chain :=
  ⟨⟨6516281170, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6516281170 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 5657014 (mod 8388608): B = 6516880210 (mod 9663676416), clock 30, endpoint 2351378018 + 3486784401 z. -/
def route175 : Chain :=
  ⟨⟨6516880210, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6516880210 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 5657256 (mod 8388608): B = 6517158994 (mod 9663676416), clock 30, endpoint 261275402 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨6517158994, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6517158994 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 5657947 (mod 8388608): B = 6517955026 (mod 9663676416), clock 30, endpoint 261307316 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨6517955026, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6517955026 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 5658058 (mod 8388608): B = 6518082898 (mod 9663676416), clock 30, endpoint 2351811962 + 3486784401 z. -/
def route178 : Chain :=
  ⟨⟨6518082898, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6518082898 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 5658331 (mod 8388608): B = 6518397394 (mod 9663676416), clock 30, endpoint 29036117 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨6518397394, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6518397394 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 5658579 (mod 8388608): B = 6518683090 (mod 9663676416), clock 30, endpoint 261336503 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨6518683090, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6518683090 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 5659187 (mod 8388608): B = 6519383506 (mod 9663676416), clock 30, endpoint 261364583 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨6519383506, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6519383506 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 5659493 (mod 8388608): B = 6519736018 (mod 9663676416), clock 30, endpoint 87126239 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨6519736018, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6519736018 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 5659640 (mod 8388608): B = 6519905362 (mod 9663676416), clock 30, endpoint 784156511 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨6519905362, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6519905362 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 5659967 (mod 8388608): B = 6520282066 (mod 9663676416), clock 30, endpoint 7057816355 + 10460353203 z. -/
def route184 : Chain :=
  ⟨⟨6520282066, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6520282066 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 5659993 (mod 8388608): B = 6520312018 (mod 9663676416), clock 30, endpoint 261401807 + 387420489 z. -/
def route185 : Chain :=
  ⟨⟨6520312018, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6520312018 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 5660248 (mod 8388608): B = 6520605778 (mod 9663676416), clock 30, endpoint 784240751 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨6520605778, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6520605778 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 5660249 (mod 8388608): B = 6520606930 (mod 9663676416), clock 30, endpoint 261413630 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨6520606930, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6520606930 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 5660290 (mod 8388608): B = 6520654162 (mod 9663676416), clock 30, endpoint 2352739709 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨6520654162, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6520654162 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 5660517 (mod 8388608): B = 6520915666 (mod 9663676416), clock 30, endpoint 261426008 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨6520915666, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6520915666 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 5660719 (mod 8388608): B = 6521148370 (mod 9663676416), clock 30, endpoint 784306010 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨6521148370, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6521148370 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 5660905 (mod 8388608): B = 6521362642 (mod 9663676416), clock 30, endpoint 261443927 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨6521362642, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6521362642 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 5661133 (mod 8388608): B = 6521625298 (mod 9663676416), clock 30, endpoint 261454457 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨6521625298, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6521625298 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 5661667 (mod 8388608): B = 6522240466 (mod 9663676416), clock 30, endpoint 87159707 + 129140163 z. -/
def route193 : Chain :=
  ⟨⟨6522240466, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6522240466 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 5661745 (mod 8388608): B = 6522330322 (mod 9663676416), clock 30, endpoint 784448165 + 1162261467 z. -/
def route194 : Chain :=
  ⟨⟨6522330322, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6522330322 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 5661862 (mod 8388608): B = 6522465106 (mod 9663676416), clock 30, endpoint 784464374 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨6522465106, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6522465106 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 5661889 (mod 8388608): B = 6522496210 (mod 9663676416), clock 30, endpoint 784468115 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨6522496210, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6522496210 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 5662341 (mod 8388608): B = 6523016914 (mod 9663676416), clock 30, endpoint 261510248 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨6523016914, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6523016914 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 5662671 (mod 8388608): B = 6523397074 (mod 9663676416), clock 30, endpoint 87175163 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨6523397074, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6523397074 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 5663279 (mod 8388608): B = 6524097490 (mod 9663676416), clock 30, endpoint 87184523 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨6524097490, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6524097490 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 5663318 (mod 8388608): B = 6524142418 (mod 9663676416), clock 30, endpoint 784666106 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨6524142418, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6524142418 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 5663999 (mod 8388608): B = 6524926930 (mod 9663676416), clock 30, endpoint 2354281382 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨6524926930, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6524926930 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 5664500 (mod 8388608): B = 6525504082 (mod 9663676416), clock 30, endpoint 261609959 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨6525504082, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6525504082 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 5664965 (mod 8388608): B = 6526039762 (mod 9663676416), clock 30, endpoint 87210479 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨6526039762, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6526039762 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 5665018 (mod 8388608): B = 6526100818 (mod 9663676416), clock 30, endpoint 784901645 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨6526100818, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6526100818 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 5665110 (mod 8388608): B = 6526206802 (mod 9663676416), clock 30, endpoint 784914392 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨6526206802, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6526206802 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 5665322 (mod 8388608): B = 6526451026 (mod 9663676416), clock 30, endpoint 784943765 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨6526451026, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6526451026 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 5665734 (mod 8388608): B = 6526925650 (mod 9663676416), clock 30, endpoint 29074106 + 43046721 z. -/
def route207 : Chain :=
  ⟨⟨6526925650, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6526925650 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 5665880 (mod 8388608): B = 6527093842 (mod 9663676416), clock 30, endpoint 785021078 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨6527093842, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6527093842 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 5666096 (mod 8388608): B = 6527342674 (mod 9663676416), clock 30, endpoint 261683669 + 387420489 z. -/
def route209 : Chain :=
  ⟨⟨6527342674, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6527342674 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 5666127 (mod 8388608): B = 6527378386 (mod 9663676416), clock 30, endpoint 2355165902 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨6527378386, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6527378386 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 5666180 (mod 8388608): B = 6527439442 (mod 9663676416), clock 30, endpoint 261687548 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨6527439442, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6527439442 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 5666260 (mod 8388608): B = 6527531602 (mod 9663676416), clock 30, endpoint 785073728 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨6527531602, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6527531602 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 5666696 (mod 8388608): B = 6528033874 (mod 9663676416), clock 30, endpoint 785134136 + 1162261467 z. -/
def route213 : Chain :=
  ⟨⟨6528033874, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6528033874 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 5666932 (mod 8388608): B = 6528305746 (mod 9663676416), clock 30, endpoint 261722279 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨6528305746, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6528305746 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 5667134 (mod 8388608): B = 6528538450 (mod 9663676416), clock 30, endpoint 785194823 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨6528538450, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6528538450 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 5667218 (mod 8388608): B = 6528635218 (mod 9663676416), clock 30, endpoint 7066858142 + 10460353203 z. -/
def route216 : Chain :=
  ⟨⟨6528635218, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6528635218 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 5667472 (mod 8388608): B = 6528927826 (mod 9663676416), clock 30, endpoint 261747218 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨6528927826, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6528927826 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 5667885 (mod 8388608): B = 6529403602 (mod 9663676416), clock 30, endpoint 87255431 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨6529403602, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6529403602 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 5667890 (mod 8388608): B = 6529409362 (mod 9663676416), clock 30, endpoint 261766523 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨6529409362, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6529409362 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 5668042 (mod 8388608): B = 6529584466 (mod 9663676416), clock 30, endpoint 261773543 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨6529584466, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6529584466 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 5668067 (mod 8388608): B = 6529613266 (mod 9663676416), clock 30, endpoint 87258233 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨6529613266, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6529613266 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 5668219 (mod 8388608): B = 6529788370 (mod 9663676416), clock 30, endpoint 87260573 + 129140163 z. -/
def route222 : Chain :=
  ⟨⟨6529788370, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6529788370 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 5668638 (mod 8388608): B = 6530271058 (mod 9663676416), clock 30, endpoint 2356209614 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨6530271058, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6530271058 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 5669462 (mod 8388608): B = 6531220306 (mod 9663676416), clock 30, endpoint 2356552115 + 3486784401 z. -/
def route224 : Chain :=
  ⟨⟨6531220306, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6531220306 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 5669476 (mod 8388608): B = 6531236434 (mod 9663676416), clock 30, endpoint 261839771 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨6531236434, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6531236434 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 5669479 (mod 8388608): B = 6531239890 (mod 9663676416), clock 30, endpoint 2356559183 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨6531239890, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6531239890 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 5670286 (mod 8388608): B = 6532169554 (mod 9663676416), clock 30, endpoint 785631539 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨6532169554, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6532169554 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 5670552 (mod 8388608): B = 6532475986 (mod 9663676416), clock 30, endpoint 785668394 + 1162261467 z. -/
def route228 : Chain :=
  ⟨⟨6532475986, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6532475986 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 5670894 (mod 8388608): B = 6532869970 (mod 9663676416), clock 30, endpoint 785715779 + 1162261467 z. -/
def route229 : Chain :=
  ⟨⟨6532869970, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6532869970 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 5671066 (mod 8388608): B = 6533068114 (mod 9663676416), clock 30, endpoint 2357218829 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨6533068114, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6533068114 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 5671144 (mod 8388608): B = 6533157970 (mod 9663676416), clock 30, endpoint 785750417 + 1162261467 z. -/
def route231 : Chain :=
  ⟨⟨6533157970, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6533157970 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 5671896 (mod 8388608): B = 6534024274 (mod 9663676416), clock 30, endpoint 2357563826 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨6534024274, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6534024274 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 5672062 (mod 8388608): B = 6534215506 (mod 9663676416), clock 30, endpoint 261959204 + 387420489 z. -/
def route233 : Chain :=
  ⟨⟨6534215506, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6534215506 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 5672342 (mod 8388608): B = 6534538066 (mod 9663676416), clock 30, endpoint 2357749208 + 3486784401 z. -/
def route234 : Chain :=
  ⟨⟨6534538066, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6534538066 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 5672411 (mod 8388608): B = 6534617554 (mod 9663676416), clock 30, endpoint 261975323 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨6534617554, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6534617554 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 5673076 (mod 8388608): B = 6535383634 (mod 9663676416), clock 30, endpoint 87335345 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨6535383634, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6535383634 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 5673496 (mod 8388608): B = 6535867474 (mod 9663676416), clock 30, endpoint 786076292 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨6535867474, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6535867474 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 5673499 (mod 8388608): B = 6535870930 (mod 9663676416), clock 30, endpoint 262025570 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨6535870930, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6535870930 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 5674411 (mod 8388608): B = 6536921554 (mod 9663676416), clock 30, endpoint 262067690 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨6536921554, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6536921554 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 5675016 (mod 8388608): B = 6537618514 (mod 9663676416), clock 30, endpoint 786286892 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨6537618514, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6537618514 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 5675054 (mod 8388608): B = 6537662290 (mod 9663676416), clock 30, endpoint 786292157 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨6537662290, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6537662290 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 5675103 (mod 8388608): B = 6537718738 (mod 9663676416), clock 30, endpoint 262099649 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨6537718738, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6537718738 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 5675126 (mod 8388608): B = 6537745234 (mod 9663676416), clock 30, endpoint 2358906401 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨6537745234, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6537745234 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 5675635 (mod 8388608): B = 6538331602 (mod 9663676416), clock 30, endpoint 262124219 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨6538331602, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6538331602 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 5675781 (mod 8388608): B = 6538499794 (mod 9663676416), clock 30, endpoint 87376988 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨6538499794, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6538499794 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 5676152 (mod 8388608): B = 6538927186 (mod 9663676416), clock 30, endpoint 2359332866 + 3486784401 z. -/
def route246 : Chain :=
  ⟨⟨6538927186, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6538927186 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 5676195 (mod 8388608): B = 6538976722 (mod 9663676416), clock 30, endpoint 262150082 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨6538976722, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6538976722 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 5676574 (mod 8388608): B = 6539413330 (mod 9663676416), clock 30, endpoint 786502757 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨6539413330, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6539413330 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 5676671 (mod 8388608): B = 6539525074 (mod 9663676416), clock 30, endpoint 29130230 + 43046721 z. -/
def route249 : Chain :=
  ⟨⟨6539525074, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6539525074 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 5676691 (mod 8388608): B = 6539548114 (mod 9663676416), clock 30, endpoint 262172990 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨6539548114, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6539548114 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 5677231 (mod 8388608): B = 6540170194 (mod 9663676416), clock 30, endpoint 262197929 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨6540170194, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6540170194 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 5677269 (mod 8388608): B = 6540213970 (mod 9663676416), clock 30, endpoint 262199684 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨6540213970, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6540213970 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 5677325 (mod 8388608): B = 6540278482 (mod 9663676416), clock 30, endpoint 87400757 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨6540278482, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6540278482 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 5678503 (mod 8388608): B = 6541635538 (mod 9663676416), clock 30, endpoint 87418892 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨6541635538, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6541635538 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 5678622 (mod 8388608): B = 6541772626 (mod 9663676416), clock 30, endpoint 262262171 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨6541772626, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6541772626 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 5678745 (mod 8388608): B = 6541914322 (mod 9663676416), clock 30, endpoint 87422618 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨6541914322, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6541914322 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 5679551 (mod 8388608): B = 6542842834 (mod 9663676416), clock 30, endpoint 786915227 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨6542842834, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6542842834 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 5679567 (mod 8388608): B = 6542861266 (mod 9663676416), clock 30, endpoint 87435272 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨6542861266, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6542861266 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 5680023 (mod 8388608): B = 6543386578 (mod 9663676416), clock 30, endpoint 87442292 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨6543386578, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6543386578 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 5680484 (mod 8388608): B = 6543917650 (mod 9663676416), clock 30, endpoint 262348166 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨6543917650, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6543917650 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 5680543 (mod 8388608): B = 6543985618 (mod 9663676416), clock 30, endpoint 2361158012 + 3486784401 z. -/
def route261 : Chain :=
  ⟨⟨6543985618, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6543985618 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 5681054 (mod 8388608): B = 6544574290 (mod 9663676416), clock 30, endpoint 262374491 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨6544574290, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6544574290 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 5681391 (mod 8388608): B = 6544962514 (mod 9663676416), clock 30, endpoint 87463352 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨6544962514, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6544962514 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 5681837 (mod 8388608): B = 6545476306 (mod 9663676416), clock 30, endpoint 87470219 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨6545476306, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6545476306 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 5681876 (mod 8388608): B = 6545521234 (mod 9663676416), clock 30, endpoint 787237361 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨6545521234, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6545521234 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 5682386 (mod 8388608): B = 6546108754 (mod 9663676416), clock 30, endpoint 787308023 + 1162261467 z. -/
def route266 : Chain :=
  ⟨⟨6546108754, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6546108754 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 5682498 (mod 8388608): B = 6546237778 (mod 9663676416), clock 30, endpoint 262441181 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨6546237778, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6546237778 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 5682531 (mod 8388608): B = 6546275794 (mod 9663676416), clock 30, endpoint 87480902 + 129140163 z. -/
def route268 : Chain :=
  ⟨⟨6546275794, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6546275794 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 5682543 (mod 8388608): B = 6546289618 (mod 9663676416), clock 30, endpoint 262443260 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨6546289618, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6546289618 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 5682946 (mod 8388608): B = 6546753874 (mod 9663676416), clock 30, endpoint 787385612 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨6546753874, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6546753874 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 5683103 (mod 8388608): B = 6546934738 (mod 9663676416), clock 30, endpoint 787407365 + 1162261467 z. -/
def route271 : Chain :=
  ⟨⟨6546934738, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6546934738 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 5683215 (mod 8388608): B = 6547063762 (mod 9663676416), clock 30, endpoint 87491432 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨6547063762, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6547063762 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 5683304 (mod 8388608): B = 6547166290 (mod 9663676416), clock 30, endpoint 262478405 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨6547166290, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6547166290 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 5683331 (mod 8388608): B = 6547197394 (mod 9663676416), clock 30, endpoint 787438955 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨6547197394, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6547197394 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 5683557 (mod 8388608): B = 6547457746 (mod 9663676416), clock 30, endpoint 87496697 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨6547457746, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6547457746 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 5683570 (mod 8388608): B = 6547472722 (mod 9663676416), clock 30, endpoint 262490690 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨6547472722, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6547472722 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 5683635 (mod 8388608): B = 6547547602 (mod 9663676416), clock 30, endpoint 787481075 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨6547547602, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6547547602 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 5683646 (mod 8388608): B = 6547560274 (mod 9663676416), clock 30, endpoint 262494200 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨6547560274, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6547560274 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 5683683 (mod 8388608): B = 6547602898 (mod 9663676416), clock 30, endpoint 262495910 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨6547602898, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6547602898 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 5683954 (mod 8388608): B = 6547915090 (mod 9663676416), clock 30, endpoint 787525274 + 1162261467 z. -/
def route280 : Chain :=
  ⟨⟨6547915090, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6547915090 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 5684581 (mod 8388608): B = 6548637394 (mod 9663676416), clock 30, endpoint 2362836440 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨6548637394, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6548637394 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 5684630 (mod 8388608): B = 6548693842 (mod 9663676416), clock 30, endpoint 787618934 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨6548693842, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6548693842 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 5684862 (mod 8388608): B = 6548961106 (mod 9663676416), clock 30, endpoint 262550360 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨6548961106, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6548961106 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 5685470 (mod 8388608): B = 6549661522 (mod 9663676416), clock 30, endpoint 262578440 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨6549661522, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6549661522 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 5685495 (mod 8388608): B = 6549690322 (mod 9663676416), clock 30, endpoint 87526532 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨6549690322, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6549690322 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 5686334 (mod 8388608): B = 6550656850 (mod 9663676416), clock 30, endpoint 262618343 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨6550656850, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6550656850 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 5686514 (mod 8388608): B = 6550864210 (mod 9663676416), clock 30, endpoint 87542219 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨6550864210, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6550864210 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 5686574 (mod 8388608): B = 6550933330 (mod 9663676416), clock 30, endpoint 787888280 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨6550933330, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6550933330 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 5686840 (mod 8388608): B = 6551239762 (mod 9663676416), clock 30, endpoint 787925135 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨6551239762, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6551239762 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 5687278 (mod 8388608): B = 6551744338 (mod 9663676416), clock 30, endpoint 2363957462 + 3486784401 z. -/
def route290 : Chain :=
  ⟨⟨6551744338, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6551744338 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 5687832 (mod 8388608): B = 6552382546 (mod 9663676416), clock 30, endpoint 2364187736 + 3486784401 z. -/
def route291 : Chain :=
  ⟨⟨6552382546, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6552382546 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 5688212 (mod 8388608): B = 6552820306 (mod 9663676416), clock 30, endpoint 2364345686 + 3486784401 z. -/
def route292 : Chain :=
  ⟨⟨6552820306, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6552820306 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 5688241 (mod 8388608): B = 6552853714 (mod 9663676416), clock 30, endpoint 788119247 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨6552853714, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6552853714 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 5688630 (mod 8388608): B = 6553301842 (mod 9663676416), clock 30, endpoint 2364519431 + 3486784401 z. -/
def route294 : Chain :=
  ⟨⟨6553301842, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6553301842 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 5688642 (mod 8388608): B = 6553315666 (mod 9663676416), clock 30, endpoint 87574979 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨6553315666, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6553315666 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 5689841 (mod 8388608): B = 6554696914 (mod 9663676416), clock 30, endpoint 2365022792 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨6554696914, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6554696914 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 5690071 (mod 8388608): B = 6554961874 (mod 9663676416), clock 30, endpoint 9732998 + 14348907 z. -/
def route297 : Chain :=
  ⟨⟨6554961874, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6554961874 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 5690289 (mod 8388608): B = 6555213010 (mod 9663676416), clock 30, endpoint 262801001 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨6555213010, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6555213010 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 5690351 (mod 8388608): B = 6555284434 (mod 9663676416), clock 30, endpoint 29200430 + 43046721 z. -/
def route299 : Chain :=
  ⟨⟨6555284434, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6555284434 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 5690647 (mod 8388608): B = 6555625426 (mod 9663676416), clock 30, endpoint 788452604 + 1162261467 z. -/
def route300 : Chain :=
  ⟨⟨6555625426, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6555625426 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 5690927 (mod 8388608): B = 6555947986 (mod 9663676416), clock 30, endpoint 262830467 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨6555947986, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6555947986 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 5691038 (mod 8388608): B = 6556075858 (mod 9663676416), clock 30, endpoint 788506778 + 1162261467 z. -/
def route302 : Chain :=
  ⟨⟨6556075858, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6556075858 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 5691155 (mod 8388608): B = 6556210642 (mod 9663676416), clock 30, endpoint 262840997 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨6556210642, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6556210642 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 5691266 (mod 8388608): B = 6556338514 (mod 9663676416), clock 30, endpoint 788538368 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨6556338514, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6556338514 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 5691646 (mod 8388608): B = 6556776274 (mod 9663676416), clock 30, endpoint 788591018 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨6556776274, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6556776274 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 5691798 (mod 8388608): B = 6556951378 (mod 9663676416), clock 30, endpoint 788612078 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨6556951378, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6556951378 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 5691954 (mod 8388608): B = 6557131090 (mod 9663676416), clock 30, endpoint 2365901075 + 3486784401 z. -/
def route307 : Chain :=
  ⟨⟨6557131090, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6557131090 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 5692183 (mod 8388608): B = 6557394898 (mod 9663676416), clock 30, endpoint 87629492 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨6557394898, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6557394898 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 5692328 (mod 8388608): B = 6557561938 (mod 9663676416), clock 30, endpoint 87631724 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨6557561938, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6557561938 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 5692569 (mod 8388608): B = 6557839570 (mod 9663676416), clock 30, endpoint 262906301 + 387420489 z. -/
def route310 : Chain :=
  ⟨⟨6557839570, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6557839570 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 5693207 (mod 8388608): B = 6558574546 (mod 9663676416), clock 30, endpoint 262935767 + 387420489 z. -/
def route311 : Chain :=
  ⟨⟨6558574546, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6558574546 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 5693519 (mod 8388608): B = 6558933970 (mod 9663676416), clock 30, endpoint 262950176 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨6558933970, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6558933970 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 5693671 (mod 8388608): B = 6559109074 (mod 9663676416), clock 30, endpoint 262957196 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨6559109074, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6559109074 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 5693965 (mod 8388608): B = 6559447762 (mod 9663676416), clock 30, endpoint 262970774 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨6559447762, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6559447762 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 5693998 (mod 8388608): B = 6559485778 (mod 9663676416), clock 30, endpoint 262972298 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨6559485778, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6559485778 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 5694207 (mod 8388608): B = 6559726546 (mod 9663676416), clock 30, endpoint 788945852 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨6559726546, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6559726546 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 5694677 (mod 8388608): B = 6560267986 (mod 9663676416), clock 30, endpoint 87667886 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨6560267986, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6560267986 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 5694835 (mod 8388608): B = 6560450002 (mod 9663676416), clock 30, endpoint 789032861 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨6560450002, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6560450002 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 5695297 (mod 8388608): B = 6560982226 (mod 9663676416), clock 30, endpoint 263032292 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨6560982226, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6560982226 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 5695461 (mod 8388608): B = 6561171154 (mod 9663676416), clock 30, endpoint 789119597 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨6561171154, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6561171154 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 5695855 (mod 8388608): B = 6561625042 (mod 9663676416), clock 30, endpoint 87686021 + 129140163 z. -/
def route321 : Chain :=
  ⟨⟨6561625042, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6561625042 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 5696404 (mod 8388608): B = 6562257490 (mod 9663676416), clock 30, endpoint 789250250 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨6562257490, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6562257490 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 5696425 (mod 8388608): B = 6562281682 (mod 9663676416), clock 30, endpoint 87694796 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨6562281682, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6562281682 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 5696433 (mod 8388608): B = 6562290898 (mod 9663676416), clock 30, endpoint 2367762803 + 3486784401 z. -/
def route324 : Chain :=
  ⟨⟨6562290898, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6562290898 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 5696544 (mod 8388608): B = 6562418770 (mod 9663676416), clock 30, endpoint 263089883 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨6562418770, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6562418770 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 5697071 (mod 8388608): B = 6563025874 (mod 9663676416), clock 30, endpoint 87704741 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨6563025874, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6563025874 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 5697177 (mod 8388608): B = 6563147986 (mod 9663676416), clock 30, endpoint 29235458 + 43046721 z. -/
def route327 : Chain :=
  ⟨⟨6563147986, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6563147986 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 5697496 (mod 8388608): B = 6563515474 (mod 9663676416), clock 30, endpoint 789401549 + 1162261467 z. -/
def route328 : Chain :=
  ⟨⟨6563515474, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6563515474 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 5697791 (mod 8388608): B = 6563855314 (mod 9663676416), clock 30, endpoint 2368327268 + 3486784401 z. -/
def route329 : Chain :=
  ⟨⟨6563855314, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6563855314 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 5697886 (mod 8388608): B = 6563964754 (mod 9663676416), clock 30, endpoint 789455585 + 1162261467 z. -/
def route330 : Chain :=
  ⟨⟨6563964754, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6563964754 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 5698050 (mod 8388608): B = 6564153682 (mod 9663676416), clock 30, endpoint 789478307 + 1162261467 z. -/
def route331 : Chain :=
  ⟨⟨6564153682, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6564153682 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 5698142 (mod 8388608): B = 6564259666 (mod 9663676416), clock 30, endpoint 789491054 + 1162261467 z. -/
def route332 : Chain :=
  ⟨⟨6564259666, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6564259666 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 5698262 (mod 8388608): B = 6564397906 (mod 9663676416), clock 30, endpoint 263169227 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨6564397906, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6564397906 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 5698392 (mod 8388608): B = 6564547666 (mod 9663676416), clock 30, endpoint 789525692 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨6564547666, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6564547666 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 5698642 (mod 8388608): B = 6564835666 (mod 9663676416), clock 30, endpoint 263186777 + 387420489 z. -/
def route335 : Chain :=
  ⟨⟨6564835666, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6564835666 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 5698798 (mod 8388608): B = 6565015378 (mod 9663676416), clock 30, endpoint 789581945 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨6565015378, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6565015378 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 5699224 (mod 8388608): B = 6565506130 (mod 9663676416), clock 30, endpoint 7106768705 + 10460353203 z. -/
def route337 : Chain :=
  ⟨⟨6565506130, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6565506130 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 5699239 (mod 8388608): B = 6565523410 (mod 9663676416), clock 30, endpoint 789643046 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨6565523410, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6565523410 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 5699326 (mod 8388608): B = 6565623634 (mod 9663676416), clock 30, endpoint 263218367 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨6565623634, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6565623634 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 5699424 (mod 8388608): B = 6565736530 (mod 9663676416), clock 30, endpoint 789668678 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨6565736530, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6565736530 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 5699731 (mod 8388608): B = 6566090194 (mod 9663676416), clock 30, endpoint 87745691 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨6566090194, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6566090194 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 5699934 (mod 8388608): B = 6566324050 (mod 9663676416), clock 30, endpoint 263246447 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨6566324050, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6566324050 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 5699946 (mod 8388608): B = 6566337874 (mod 9663676416), clock 30, endpoint 789741002 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨6566337874, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6566337874 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 5699972 (mod 8388608): B = 6566367826 (mod 9663676416), clock 30, endpoint 263248202 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨6566367826, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6566367826 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 5700940 (mod 8388608): B = 6567482962 (mod 9663676416), clock 30, endpoint 87764303 + 129140163 z. -/
def route345 : Chain :=
  ⟨⟨6567482962, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6567482962 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 5701154 (mod 8388608): B = 6567729490 (mod 9663676416), clock 30, endpoint 789908375 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨6567729490, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6567729490 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 5701214 (mod 8388608): B = 6567798610 (mod 9663676416), clock 30, endpoint 2369750060 + 3486784401 z. -/
def route347 : Chain :=
  ⟨⟨6567798610, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6567798610 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 5701282 (mod 8388608): B = 6567876946 (mod 9663676416), clock 30, endpoint 87769568 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨6567876946, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6567876946 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 5701861 (mod 8388608): B = 6568543954 (mod 9663676416), clock 30, endpoint 790006331 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨6568543954, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6568543954 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 5702115 (mod 8388608): B = 6568836562 (mod 9663676416), clock 30, endpoint 87782393 + 129140163 z. -/
def route350 : Chain :=
  ⟨⟨6568836562, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6568836562 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 5702234 (mod 8388608): B = 6568973650 (mod 9663676416), clock 30, endpoint 2370174029 + 3486784401 z. -/
def route351 : Chain :=
  ⟨⟨6568973650, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6568973650 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 5702439 (mod 8388608): B = 6569209810 (mod 9663676416), clock 30, endpoint 7110777719 + 10460353203 z. -/
def route352 : Chain :=
  ⟨⟨6569209810, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6569209810 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 5702786 (mod 8388608): B = 6569609554 (mod 9663676416), clock 30, endpoint 790134491 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨6569609554, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6569609554 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 5702958 (mod 8388608): B = 6569807698 (mod 9663676416), clock 30, endpoint 2370474965 + 3486784401 z. -/
def route354 : Chain :=
  ⟨⟨6569807698, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6569807698 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 5703270 (mod 8388608): B = 6570167122 (mod 9663676416), clock 30, endpoint 263400518 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨6570167122, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6570167122 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 5703902 (mod 8388608): B = 6570895186 (mod 9663676416), clock 30, endpoint 2370867347 + 3486784401 z. -/
def route356 : Chain :=
  ⟨⟨6570895186, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6570895186 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 5704284 (mod 8388608): B = 6571335250 (mod 9663676416), clock 30, endpoint 87815783 + 129140163 z. -/
def route357 : Chain :=
  ⟨⟨6571335250, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6571335250 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 5704448 (mod 8388608): B = 6571524178 (mod 9663676416), clock 30, endpoint 790364765 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨6571524178, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6571524178 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 5704813 (mod 8388608): B = 6571944658 (mod 9663676416), clock 30, endpoint 263471780 + 387420489 z. -/
def route359 : Chain :=
  ⟨⟨6571944658, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6571944658 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 5705461 (mod 8388608): B = 6572691154 (mod 9663676416), clock 30, endpoint 9759323 + 14348907 z. -/
def route360 : Chain :=
  ⟨⟨6572691154, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6572691154 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 5705665 (mod 8388608): B = 6572926162 (mod 9663676416), clock 30, endpoint 263511128 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨6572926162, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6572926162 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 5705783 (mod 8388608): B = 6573062098 (mod 9663676416), clock 30, endpoint 790549733 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨6573062098, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6573062098 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 5706075 (mod 8388608): B = 6573398482 (mod 9663676416), clock 30, endpoint 263530064 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨6573398482, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6573398482 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 5706189 (mod 8388608): B = 6573529810 (mod 9663676416), clock 30, endpoint 263535329 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨6573529810, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6573529810 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 5706647 (mod 8388608): B = 6574057426 (mod 9663676416), clock 30, endpoint 790669442 + 1162261467 z. -/
def route365 : Chain :=
  ⟨⟨6574057426, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6574057426 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 5707071 (mod 8388608): B = 6574545874 (mod 9663676416), clock 30, endpoint 263576063 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨6574545874, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6574545874 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 5707250 (mod 8388608): B = 6574752082 (mod 9663676416), clock 30, endpoint 790752989 + 1162261467 z. -/
def route367 : Chain :=
  ⟨⟨6574752082, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6574752082 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 5707478 (mod 8388608): B = 6575014738 (mod 9663676416), clock 30, endpoint 790784579 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨6575014738, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6575014738 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 5707603 (mod 8388608): B = 6575158738 (mod 9663676416), clock 30, endpoint 263600633 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨6575158738, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6575158738 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 5707630 (mod 8388608): B = 6575189842 (mod 9663676416), clock 30, endpoint 790805639 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨6575189842, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6575189842 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 5707899 (mod 8388608): B = 6575499730 (mod 9663676416), clock 30, endpoint 263614304 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨6575499730, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6575499730 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 5708015 (mod 8388608): B = 6575633362 (mod 9663676416), clock 30, endpoint 87873221 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨6575633362, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6575633362 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 5708424 (mod 8388608): B = 6576104530 (mod 9663676416), clock 30, endpoint 263638550 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨6576104530, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6576104530 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 5708629 (mod 8388608): B = 6576340690 (mod 9663676416), clock 30, endpoint 263648018 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨6576340690, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6576340690 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 5708671 (mod 8388608): B = 6576389074 (mod 9663676416), clock 30, endpoint 7118548859 + 10460353203 z. -/
def route375 : Chain :=
  ⟨⟨6576389074, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6576389074 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 5708677 (mod 8388608): B = 6576395986 (mod 9663676416), clock 30, endpoint 29294471 + 43046721 z. -/
def route376 : Chain :=
  ⟨⟨6576395986, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6576395986 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 5708819 (mod 8388608): B = 6576559570 (mod 9663676416), clock 30, endpoint 263656793 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨6576559570, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6576559570 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 5708954 (mod 8388608): B = 6576715090 (mod 9663676416), clock 30, endpoint 2372967245 + 3486784401 z. -/
def route378 : Chain :=
  ⟨⟨6576715090, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6576715090 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 5709206 (mod 8388608): B = 6577005394 (mod 9663676416), clock 30, endpoint 791023997 + 1162261467 z. -/
def route379 : Chain :=
  ⟨⟨6577005394, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6577005394 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 5709589 (mod 8388608): B = 6577446610 (mod 9663676416), clock 30, endpoint 29299151 + 43046721 z. -/
def route380 : Chain :=
  ⟨⟨6577446610, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6577446610 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 5709689 (mod 8388608): B = 6577561810 (mod 9663676416), clock 30, endpoint 263696978 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨6577561810, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6577561810 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 5709773 (mod 8388608): B = 6577658578 (mod 9663676416), clock 30, endpoint 791102558 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨6577658578, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6577658578 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 5709871 (mod 8388608): B = 6577771474 (mod 9663676416), clock 30, endpoint 2373348404 + 3486784401 z. -/
def route383 : Chain :=
  ⟨⟨6577771474, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6577771474 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 5710222 (mod 8388608): B = 6578175826 (mod 9663676416), clock 30, endpoint 7120482896 + 10460353203 z. -/
def route384 : Chain :=
  ⟨⟨6578175826, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6578175826 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 5710488 (mod 8388608): B = 6578482258 (mod 9663676416), clock 30, endpoint 7120814591 + 10460353203 z. -/
def route385 : Chain :=
  ⟨⟨6578482258, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6578482258 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 5710705 (mod 8388608): B = 6578732242 (mod 9663676416), clock 30, endpoint 791231687 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨6578732242, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6578732242 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 5710737 (mod 8388608): B = 6578769106 (mod 9663676416), clock 30, endpoint 87915125 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨6578769106, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6578769106 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 5711573 (mod 8388608): B = 6579732178 (mod 9663676416), clock 30, endpoint 87927995 + 129140163 z. -/
def route388 : Chain :=
  ⟨⟨6579732178, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6579732178 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 5711621 (mod 8388608): B = 6579787474 (mod 9663676416), clock 30, endpoint 263786201 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨6579787474, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6579787474 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 5711635 (mod 8388608): B = 6579803602 (mod 9663676416), clock 30, endpoint 791360543 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨6579803602, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6579803602 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 5711687 (mod 8388608): B = 6579863506 (mod 9663676416), clock 30, endpoint 87929750 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨6579863506, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6579863506 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 5711699 (mod 8388608): B = 6579877330 (mod 9663676416), clock 30, endpoint 263789804 + 387420489 z. -/
def route392 : Chain :=
  ⟨⟨6579877330, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6579877330 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 5712224 (mod 8388608): B = 6580482130 (mod 9663676416), clock 30, endpoint 263814050 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨6580482130, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6580482130 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 5712467 (mod 8388608): B = 6580762066 (mod 9663676416), clock 30, endpoint 29313920 + 43046721 z. -/
def route394 : Chain :=
  ⟨⟨6580762066, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6580762066 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 5712970 (mod 8388608): B = 6581341522 (mod 9663676416), clock 30, endpoint 791545508 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨6581341522, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6581341522 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 5713160 (mod 8388608): B = 6581560402 (mod 9663676416), clock 30, endpoint 791571833 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨6581560402, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6581560402 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 5713290 (mod 8388608): B = 6581710162 (mod 9663676416), clock 30, endpoint 791589845 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨6581710162, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6581710162 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 5713566 (mod 8388608): B = 6582028114 (mod 9663676416), clock 30, endpoint 791628086 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨6582028114, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6582028114 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 5713608 (mod 8388608): B = 6582076498 (mod 9663676416), clock 30, endpoint 2374901714 + 3486784401 z. -/
def route399 : Chain :=
  ⟨⟨6582076498, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6582076498 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 5713676 (mod 8388608): B = 6582154834 (mod 9663676416), clock 30, endpoint 263881109 + 387420489 z. -/
def route400 : Chain :=
  ⟨⟨6582154834, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6582154834 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 5714162 (mod 8388608): B = 6582714706 (mod 9663676416), clock 30, endpoint 263903555 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨6582714706, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6582714706 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 5714314 (mod 8388608): B = 6582889810 (mod 9663676416), clock 30, endpoint 263910575 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨6582889810, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6582889810 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 5714474 (mod 8388608): B = 6583074130 (mod 9663676416), clock 30, endpoint 263917964 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨6583074130, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6583074130 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 5714626 (mod 8388608): B = 6583249234 (mod 9663676416), clock 30, endpoint 263924984 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨6583249234, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6583249234 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 5714833 (mod 8388608): B = 6583487698 (mod 9663676416), clock 30, endpoint 29326061 + 43046721 z. -/
def route405 : Chain :=
  ⟨⟨6583487698, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6583487698 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 5715208 (mod 8388608): B = 6583919698 (mod 9663676416), clock 30, endpoint 7126700294 + 10460353203 z. -/
def route406 : Chain :=
  ⟨⟨6583919698, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6583919698 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 5715294 (mod 8388608): B = 6584018770 (mod 9663676416), clock 30, endpoint 791867504 + 1162261467 z. -/
def route407 : Chain :=
  ⟨⟨6584018770, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6584018770 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 5715603 (mod 8388608): B = 6584374738 (mod 9663676416), clock 30, endpoint 791910317 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨6584374738, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6584374738 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 5715998 (mod 8388608): B = 6584829778 (mod 9663676416), clock 30, endpoint 791965046 + 1162261467 z. -/
def route409 : Chain :=
  ⟨⟨6584829778, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6584829778 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 5716060 (mod 8388608): B = 6584901202 (mod 9663676416), clock 30, endpoint 263991212 + 387420489 z. -/
def route410 : Chain :=
  ⟨⟨6584901202, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6584901202 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 5716195 (mod 8388608): B = 6585056722 (mod 9663676416), clock 30, endpoint 791992343 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨6585056722, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6585056722 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 5716222 (mod 8388608): B = 6585087826 (mod 9663676416), clock 30, endpoint 263998694 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨6585087826, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6585087826 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 5716439 (mod 8388608): B = 6585337810 (mod 9663676416), clock 30, endpoint 792026147 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨6585337810, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6585337810 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 5716519 (mod 8388608): B = 6585429970 (mod 9663676416), clock 30, endpoint 2376111692 + 3486784401 z. -/
def route414 : Chain :=
  ⟨⟨6585429970, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6585429970 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 5716823 (mod 8388608): B = 6585780178 (mod 9663676416), clock 30, endpoint 2376238052 + 3486784401 z. -/
def route415 : Chain :=
  ⟨⟨6585780178, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6585780178 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 5717134 (mod 8388608): B = 6586138450 (mod 9663676416), clock 30, endpoint 264040814 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨6586138450, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6586138450 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 5717184 (mod 8388608): B = 6586196050 (mod 9663676416), clock 30, endpoint 792129368 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨6586196050, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6586196050 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 5717328 (mod 8388608): B = 6586361938 (mod 9663676416), clock 30, endpoint 792149321 + 1162261467 z. -/
def route418 : Chain :=
  ⟨⟨6586361938, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6586361938 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 5717470 (mod 8388608): B = 6586525522 (mod 9663676416), clock 30, endpoint 88018778 + 129140163 z. -/
def route419 : Chain :=
  ⟨⟨6586525522, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6586525522 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 5717716 (mod 8388608): B = 6586808914 (mod 9663676416), clock 30, endpoint 792203078 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨6586808914, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6586808914 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 5717812 (mod 8388608): B = 6586919506 (mod 9663676416), clock 30, endpoint 88024043 + 129140163 z. -/
def route421 : Chain :=
  ⟨⟨6586919506, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6586919506 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 5718064 (mod 8388608): B = 6587209810 (mod 9663676416), clock 30, endpoint 88027922 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨6587209810, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6587209810 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 5718324 (mod 8388608): B = 6587509330 (mod 9663676416), clock 30, endpoint 792287318 + 1162261467 z. -/
def route423 : Chain :=
  ⟨⟨6587509330, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6587509330 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 5718639 (mod 8388608): B = 6587872210 (mod 9663676416), clock 30, endpoint 2376992891 + 3486784401 z. -/
def route424 : Chain :=
  ⟨⟨6587872210, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6587872210 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 5718760 (mod 8388608): B = 6588011602 (mod 9663676416), clock 30, endpoint 264115910 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨6588011602, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6588011602 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 5719074 (mod 8388608): B = 6588373330 (mod 9663676416), clock 30, endpoint 792391232 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨6588373330, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6588373330 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 5719126 (mod 8388608): B = 6588433234 (mod 9663676416), clock 30, endpoint 2377195310 + 3486784401 z. -/
def route427 : Chain :=
  ⟨⟨6588433234, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6588433234 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 5719166 (mod 8388608): B = 6588479314 (mod 9663676416), clock 30, endpoint 88044887 + 129140163 z. -/
def route428 : Chain :=
  ⟨⟨6588479314, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6588479314 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 5719170 (mod 8388608): B = 6588483922 (mod 9663676416), clock 30, endpoint 2377213598 + 3486784401 z. -/
def route429 : Chain :=
  ⟨⟨6588483922, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6588483922 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 5719240 (mod 8388608): B = 6588564562 (mod 9663676416), clock 30, endpoint 2377242695 + 3486784401 z. -/
def route430 : Chain :=
  ⟨⟨6588564562, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6588564562 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 5719621 (mod 8388608): B = 6589003474 (mod 9663676416), clock 30, endpoint 29350631 + 43046721 z. -/
def route431 : Chain :=
  ⟨⟨6589003474, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6589003474 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 5720063 (mod 8388608): B = 6589512658 (mod 9663676416), clock 30, endpoint 29352899 + 43046721 z. -/
def route432 : Chain :=
  ⟨⟨6589512658, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6589512658 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 5720182 (mod 8388608): B = 6589649746 (mod 9663676416), clock 30, endpoint 264181583 + 387420489 z. -/
def route433 : Chain :=
  ⟨⟨6589649746, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6589649746 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 5720197 (mod 8388608): B = 6589667026 (mod 9663676416), clock 30, endpoint 264182276 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨6589667026, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6589667026 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 5720237 (mod 8388608): B = 6589713106 (mod 9663676416), clock 30, endpoint 88061375 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨6589713106, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6589713106 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 5720306 (mod 8388608): B = 6589792594 (mod 9663676416), clock 30, endpoint 88062437 + 129140163 z. -/
def route436 : Chain :=
  ⟨⟨6589792594, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6589792594 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 5720646 (mod 8388608): B = 6590184274 (mod 9663676416), clock 30, endpoint 2377827110 + 3486784401 z. -/
def route437 : Chain :=
  ⟨⟨6590184274, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6590184274 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 5720736 (mod 8388608): B = 6590287954 (mod 9663676416), clock 30, endpoint 792621506 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨6590287954, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6590287954 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 5720914 (mod 8388608): B = 6590493010 (mod 9663676416), clock 30, endpoint 88071797 + 129140163 z. -/
def route439 : Chain :=
  ⟨⟨6590493010, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6590493010 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 5721467 (mod 8388608): B = 6591130066 (mod 9663676416), clock 30, endpoint 88080311 + 129140163 z. -/
def route440 : Chain :=
  ⟨⟨6591130066, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6591130066 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 5721795 (mod 8388608): B = 6591507922 (mod 9663676416), clock 30, endpoint 88085360 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨6591507922, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6591507922 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 5722230 (mod 8388608): B = 6592009042 (mod 9663676416), clock 30, endpoint 792828506 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨6592009042, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6592009042 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 5722409 (mod 8388608): B = 6592215250 (mod 9663676416), clock 30, endpoint 264284435 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨6592215250, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6592215250 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 5722930 (mod 8388608): B = 6592815442 (mod 9663676416), clock 30, endpoint 792925490 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨6592815442, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6592815442 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 5723059 (mod 8388608): B = 6592964050 (mod 9663676416), clock 30, endpoint 792943364 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨6592964050, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6592964050 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 5723082 (mod 8388608): B = 6592990546 (mod 9663676416), clock 30, endpoint 792946550 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨6592990546, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6592990546 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 5723277 (mod 8388608): B = 6593215186 (mod 9663676416), clock 30, endpoint 88108175 + 129140163 z. -/
def route447 : Chain :=
  ⟨⟨6593215186, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6593215186 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 5723483 (mod 8388608): B = 6593452498 (mod 9663676416), clock 30, endpoint 29370449 + 43046721 z. -/
def route448 : Chain :=
  ⟨⟨6593452498, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6593452498 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 5723815 (mod 8388608): B = 6593834962 (mod 9663676416), clock 30, endpoint 264349370 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨6593834962, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6593834962 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 5723961 (mod 8388608): B = 6594003154 (mod 9663676416), clock 30, endpoint 88118705 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨6594003154, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6594003154 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 5723967 (mod 8388608): B = 6594010066 (mod 9663676416), clock 30, endpoint 264356390 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨6594010066, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6594010066 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 5724302 (mod 8388608): B = 6594395986 (mod 9663676416), clock 30, endpoint 2379346751 + 3486784401 z. -/
def route452 : Chain :=
  ⟨⟨6594395986, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6594395986 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 5725076 (mod 8388608): B = 6595287634 (mod 9663676416), clock 30, endpoint 793222823 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨6595287634, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6595287634 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 5725229 (mod 8388608): B = 6595463890 (mod 9663676416), clock 30, endpoint 88138226 + 129140163 z. -/
def route454 : Chain :=
  ⟨⟨6595463890, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6595463890 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 5725586 (mod 8388608): B = 6595875154 (mod 9663676416), clock 30, endpoint 264431162 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨6595875154, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6595875154 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 5726021 (mod 8388608): B = 6596376274 (mod 9663676416), clock 30, endpoint 88150418 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨6596376274, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6596376274 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 5726241 (mod 8388608): B = 6596629714 (mod 9663676416), clock 30, endpoint 88153805 + 129140163 z. -/
def route457 : Chain :=
  ⟨⟨6596629714, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6596629714 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 5726441 (mod 8388608): B = 6596860114 (mod 9663676416), clock 30, endpoint 793411949 + 1162261467 z. -/
def route458 : Chain :=
  ⟨⟨6596860114, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6596860114 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 5726619 (mod 8388608): B = 6597065170 (mod 9663676416), clock 30, endpoint 264478871 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨6597065170, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6597065170 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 5726669 (mod 8388608): B = 6597122770 (mod 9663676416), clock 30, endpoint 793443539 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨6597122770, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6597122770 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 5726705 (mod 8388608): B = 6597164242 (mod 9663676416), clock 30, endpoint 793448525 + 1162261467 z. -/
def route461 : Chain :=
  ⟨⟨6597164242, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6597164242 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 5727779 (mod 8388608): B = 6598401490 (mod 9663676416), clock 30, endpoint 793597331 + 1162261467 z. -/
def route462 : Chain :=
  ⟨⟨6598401490, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6598401490 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 5728151 (mod 8388608): B = 6598830034 (mod 9663676416), clock 30, endpoint 793648874 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨6598830034, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6598830034 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 5728246 (mod 8388608): B = 6598939474 (mod 9663676416), clock 30, endpoint 264554012 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨6598939474, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6598939474 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 5728322 (mod 8388608): B = 6599027026 (mod 9663676416), clock 30, endpoint 264557522 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨6599027026, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6599027026 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 5728723 (mod 8388608): B = 6599488978 (mod 9663676416), clock 30, endpoint 2381184371 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨6599488978, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6599488978 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 5728916 (mod 8388608): B = 6599711314 (mod 9663676416), clock 30, endpoint 793754864 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨6599711314, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6599711314 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 5729062 (mod 8388608): B = 6599879506 (mod 9663676416), clock 30, endpoint 29399078 + 43046721 z. -/
def route468 : Chain :=
  ⟨⟨6599879506, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6599879506 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 5729198 (mod 8388608): B = 6600036178 (mod 9663676416), clock 30, endpoint 793793936 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨6600036178, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6600036178 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 5729508 (mod 8388608): B = 6600393298 (mod 9663676416), clock 30, endpoint 264612296 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨6600393298, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6600393298 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 5729774 (mod 8388608): B = 6600699730 (mod 9663676416), clock 30, endpoint 264624581 + 387420489 z. -/
def route471 : Chain :=
  ⟨⟨6600699730, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6600699730 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 5729918 (mod 8388608): B = 6600865618 (mod 9663676416), clock 30, endpoint 264631232 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨6600865618, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6600865618 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 5730328 (mod 8388608): B = 6601337938 (mod 9663676416), clock 30, endpoint 793950500 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨6601337938, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6601337938 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 5730420 (mod 8388608): B = 6601443922 (mod 9663676416), clock 30, endpoint 264654416 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨6601443922, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6601443922 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 5730646 (mod 8388608): B = 6601704274 (mod 9663676416), clock 30, endpoint 2381983679 + 3486784401 z. -/
def route475 : Chain :=
  ⟨⟨6601704274, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6601704274 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 5731126 (mod 8388608): B = 6602257234 (mod 9663676416), clock 30, endpoint 794061065 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨6602257234, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6602257234 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 5731636 (mod 8388608): B = 6602844754 (mod 9663676416), clock 30, endpoint 264710576 + 387420489 z. -/
def route477 : Chain :=
  ⟨⟨6602844754, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6602844754 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 5731891 (mod 8388608): B = 6603138514 (mod 9663676416), clock 30, endpoint 794167058 + 1162261467 z. -/
def route478 : Chain :=
  ⟨⟨6603138514, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6603138514 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 5732722 (mod 8388608): B = 6604095826 (mod 9663676416), clock 30, endpoint 794282195 + 1162261467 z. -/
def route479 : Chain :=
  ⟨⟨6604095826, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6604095826 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 5733106 (mod 8388608): B = 6604538194 (mod 9663676416), clock 30, endpoint 2383006196 + 3486784401 z. -/
def route480 : Chain :=
  ⟨⟨6604538194, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6604538194 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 5733215 (mod 8388608): B = 6604663762 (mod 9663676416), clock 30, endpoint 2383051502 + 3486784401 z. -/
def route481 : Chain :=
  ⟨⟨6604663762, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6604663762 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 5733619 (mod 8388608): B = 6605129170 (mod 9663676416), clock 30, endpoint 794406476 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨6605129170, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6605129170 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 5733814 (mod 8388608): B = 6605353810 (mod 9663676416), clock 30, endpoint 794433494 + 1162261467 z. -/
def route483 : Chain :=
  ⟨⟨6605353810, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6605353810 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 5733896 (mod 8388608): B = 6605448274 (mod 9663676416), clock 30, endpoint 88271651 + 129140163 z. -/
def route484 : Chain :=
  ⟨⟨6605448274, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6605448274 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 5735015 (mod 8388608): B = 6606737362 (mod 9663676416), clock 30, endpoint 7151399057 + 10460353203 z. -/
def route485 : Chain :=
  ⟨⟨6606737362, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6606737362 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 5735476 (mod 8388608): B = 6607268434 (mod 9663676416), clock 30, endpoint 794663768 + 1162261467 z. -/
def route486 : Chain :=
  ⟨⟨6607268434, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6607268434 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 5735566 (mod 8388608): B = 6607372114 (mod 9663676416), clock 30, endpoint 2384028713 + 3486784401 z. -/
def route487 : Chain :=
  ⟨⟨6607372114, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6607372114 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 5735822 (mod 8388608): B = 6607667026 (mod 9663676416), clock 30, endpoint 2384135120 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨6607667026, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6607667026 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 5736074 (mod 8388608): B = 6607957330 (mod 9663676416), clock 30, endpoint 264915542 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨6607957330, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6607957330 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 5736713 (mod 8388608): B = 6608693458 (mod 9663676416), clock 30, endpoint 264945053 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨6608693458, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6608693458 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 5737470 (mod 8388608): B = 6609565522 (mod 9663676416), clock 30, endpoint 794940041 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨6609565522, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6609565522 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 5737542 (mod 8388608): B = 6609648466 (mod 9663676416), clock 30, endpoint 2384850053 + 3486784401 z. -/
def route492 : Chain :=
  ⟨⟨6609648466, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6609648466 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 5737627 (mod 8388608): B = 6609746386 (mod 9663676416), clock 30, endpoint 88329089 + 129140163 z. -/
def route493 : Chain :=
  ⟨⟨6609746386, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6609746386 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 5737967 (mod 8388608): B = 6610138066 (mod 9663676416), clock 30, endpoint 265002968 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨6610138066, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6610138066 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 5738083 (mod 8388608): B = 6610271698 (mod 9663676416), clock 30, endpoint 88336109 + 129140163 z. -/
def route495 : Chain :=
  ⟨⟨6610271698, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6610271698 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 5738143 (mod 8388608): B = 6610340818 (mod 9663676416), clock 30, endpoint 795033287 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨6610340818, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6610340818 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 5738355 (mod 8388608): B = 6610585042 (mod 9663676416), clock 30, endpoint 265020887 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨6610585042, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6610585042 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 5738496 (mod 8388608): B = 6610747474 (mod 9663676416), clock 30, endpoint 795082196 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨6610747474, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6610747474 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 5738648 (mod 8388608): B = 6610922578 (mod 9663676416), clock 30, endpoint 795103256 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨6610922578, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6610922578 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 5739043 (mod 8388608): B = 6611377618 (mod 9663676416), clock 30, endpoint 795157985 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨6611377618, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6611377618 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 5739191 (mod 8388608): B = 6611548114 (mod 9663676416), clock 30, endpoint 265059497 + 387420489 z. -/
def route501 : Chain :=
  ⟨⟨6611548114, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6611548114 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 5739221 (mod 8388608): B = 6611582674 (mod 9663676416), clock 30, endpoint 265060883 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨6611582674, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6611582674 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 5739511 (mod 8388608): B = 6611916754 (mod 9663676416), clock 30, endpoint 795222827 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨6611916754, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6611916754 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 5739512 (mod 8388608): B = 6611917906 (mod 9663676416), clock 30, endpoint 795222965 + 1162261467 z. -/
def route504 : Chain :=
  ⟨⟨6611917906, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6611917906 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 5739636 (mod 8388608): B = 6612060754 (mod 9663676416), clock 30, endpoint 795240146 + 1162261467 z. -/
def route505 : Chain :=
  ⟨⟨6612060754, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6612060754 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 5739879 (mod 8388608): B = 6612340690 (mod 9663676416), clock 30, endpoint 795273815 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨6612340690, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6612340690 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 5740430 (mod 8388608): B = 6612975442 (mod 9663676416), clock 30, endpoint 265116719 + 387420489 z. -/
def route507 : Chain :=
  ⟨⟨6612975442, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6612975442 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 5740711 (mod 8388608): B = 6613299154 (mod 9663676416), clock 30, endpoint 265129697 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨6613299154, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6613299154 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 5741498 (mod 8388608): B = 6614205778 (mod 9663676416), clock 30, endpoint 2386494389 + 3486784401 z. -/
def route509 : Chain :=
  ⟨⟨6614205778, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6614205778 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 5741703 (mod 8388608): B = 6614441938 (mod 9663676416), clock 30, endpoint 795526535 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨6614441938, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6614441938 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 5741845 (mod 8388608): B = 6614605522 (mod 9663676416), clock 30, endpoint 88394024 + 129140163 z. -/
def route511 : Chain :=
  ⟨⟨6614605522, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6614605522 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 5742839 (mod 8388608): B = 6615750610 (mod 9663676416), clock 30, endpoint 265227977 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨6615750610, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6615750610 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 5742871 (mod 8388608): B = 6615787474 (mod 9663676416), clock 30, endpoint 88409819 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨6615787474, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6615787474 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 5743318 (mod 8388608): B = 6616302418 (mod 9663676416), clock 30, endpoint 265250099 + 387420489 z. -/
def route514 : Chain :=
  ⟨⟨6616302418, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6616302418 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 5743656 (mod 8388608): B = 6616691794 (mod 9663676416), clock 30, endpoint 795797126 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨6616691794, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6616691794 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 5743767 (mod 8388608): B = 6616819666 (mod 9663676416), clock 30, endpoint 2387437517 + 3486784401 z. -/
def route516 : Chain :=
  ⟨⟨6616819666, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6616819666 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 5743983 (mod 8388608): B = 6617068498 (mod 9663676416), clock 30, endpoint 795842435 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨6617068498, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6617068498 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 5744035 (mod 8388608): B = 6617128402 (mod 9663676416), clock 30, endpoint 88427738 + 129140163 z. -/
def route518 : Chain :=
  ⟨⟨6617128402, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6617128402 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 5744116 (mod 8388608): B = 6617221714 (mod 9663676416), clock 30, endpoint 265286954 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨6617221714, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6617221714 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 5744339 (mod 8388608): B = 6617478610 (mod 9663676416), clock 30, endpoint 88432418 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨6617478610, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6617478610 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 5744489 (mod 8388608): B = 6617651410 (mod 9663676416), clock 30, endpoint 2387737622 + 3486784401 z. -/
def route521 : Chain :=
  ⟨⟨6617651410, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6617651410 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 5744719 (mod 8388608): B = 6617916370 (mod 9663676416), clock 30, endpoint 88438268 + 129140163 z. -/
def route522 : Chain :=
  ⟨⟨6617916370, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6617916370 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 5745106 (mod 8388608): B = 6618362194 (mod 9663676416), clock 30, endpoint 795998027 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨6618362194, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6618362194 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 5745175 (mod 8388608): B = 6618441682 (mod 9663676416), clock 30, endpoint 88445288 + 129140163 z. -/
def route524 : Chain :=
  ⟨⟨6618441682, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6618441682 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 5745280 (mod 8388608): B = 6618562642 (mod 9663676416), clock 30, endpoint 796022135 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨6618562642, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6618562642 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 5745287 (mod 8388608): B = 6618570706 (mod 9663676416), clock 30, endpoint 2388069317 + 3486784401 z. -/
def route526 : Chain :=
  ⟨⟨6618570706, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6618570706 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 5745415 (mod 8388608): B = 6618718162 (mod 9663676416), clock 30, endpoint 265346948 + 387420489 z. -/
def route527 : Chain :=
  ⟨⟨6618718162, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6618718162 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 5745837 (mod 8388608): B = 6619204306 (mod 9663676416), clock 30, endpoint 796099310 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨6619204306, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6619204306 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 5746252 (mod 8388608): B = 6619682386 (mod 9663676416), clock 30, endpoint 265385603 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨6619682386, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6619682386 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 5746312 (mod 8388608): B = 6619751506 (mod 9663676416), clock 30, endpoint 796165121 + 1162261467 z. -/
def route530 : Chain :=
  ⟨⟨6619751506, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6619751506 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 5746404 (mod 8388608): B = 6619857490 (mod 9663676416), clock 30, endpoint 265392623 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨6619857490, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6619857490 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 5746594 (mod 8388608): B = 6620076370 (mod 9663676416), clock 30, endpoint 265401398 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨6620076370, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6620076370 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 5746616 (mod 8388608): B = 6620101714 (mod 9663676416), clock 30, endpoint 796207241 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨6620101714, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6620101714 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 5746788 (mod 8388608): B = 6620299858 (mod 9663676416), clock 30, endpoint 796231073 + 1162261467 z. -/
def route534 : Chain :=
  ⟨⟨6620299858, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6620299858 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 5746861 (mod 8388608): B = 6620383954 (mod 9663676416), clock 30, endpoint 88471244 + 129140163 z. -/
def route535 : Chain :=
  ⟨⟨6620383954, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6620383954 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 5746885 (mod 8388608): B = 6620411602 (mod 9663676416), clock 30, endpoint 88471613 + 129140163 z. -/
def route536 : Chain :=
  ⟨⟨6620411602, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6620411602 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 5746936 (mod 8388608): B = 6620470354 (mod 9663676416), clock 30, endpoint 265417193 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨6620470354, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6620470354 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 5747528 (mod 8388608): B = 6621152338 (mod 9663676416), clock 30, endpoint 796333601 + 1162261467 z. -/
def route538 : Chain :=
  ⟨⟨6621152338, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6621152338 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 5747544 (mod 8388608): B = 6621170770 (mod 9663676416), clock 30, endpoint 265445273 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨6621170770, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6621170770 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 5747571 (mod 8388608): B = 6621201874 (mod 9663676416), clock 30, endpoint 796339559 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨6621201874, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6621201874 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 5748037 (mod 8388608): B = 6621738706 (mod 9663676416), clock 30, endpoint 265468043 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨6621738706, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6621738706 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 5748109 (mod 8388608): B = 6621821650 (mod 9663676416), clock 30, endpoint 88490456 + 129140163 z. -/
def route542 : Chain :=
  ⟨⟨6621821650, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6621821650 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 5748494 (mod 8388608): B = 6622265170 (mod 9663676416), clock 30, endpoint 265489148 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨6622265170, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6622265170 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 5748607 (mod 8388608): B = 6622395346 (mod 9663676416), clock 30, endpoint 265494368 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨6622395346, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6622395346 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 5749087 (mod 8388608): B = 6622948306 (mod 9663676416), clock 30, endpoint 265516535 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨6622948306, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6622948306 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 5749171 (mod 8388608): B = 6623045074 (mod 9663676416), clock 30, endpoint 2389683728 + 3486784401 z. -/
def route546 : Chain :=
  ⟨⟨6623045074, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6623045074 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 5749353 (mod 8388608): B = 6623254738 (mod 9663676416), clock 30, endpoint 265528820 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨6623254738, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6623254738 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 5749674 (mod 8388608): B = 6623624530 (mod 9663676416), clock 30, endpoint 796630934 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨6623624530, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6623624530 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 5750274 (mod 8388608): B = 6624315730 (mod 9663676416), clock 30, endpoint 88523786 + 129140163 z. -/
def route549 : Chain :=
  ⟨⟨6624315730, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6624315730 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 5750510 (mod 8388608): B = 6624587602 (mod 9663676416), clock 30, endpoint 796746764 + 1162261467 z. -/
def route550 : Chain :=
  ⟨⟨6624587602, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6624587602 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 5750834 (mod 8388608): B = 6624960850 (mod 9663676416), clock 30, endpoint 2390374964 + 3486784401 z. -/
def route551 : Chain :=
  ⟨⟨6624960850, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6624960850 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 5751096 (mod 8388608): B = 6625262674 (mod 9663676416), clock 30, endpoint 88536440 + 129140163 z. -/
def route552 : Chain :=
  ⟨⟨6625262674, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6625262674 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 5751222 (mod 8388608): B = 6625407826 (mod 9663676416), clock 30, endpoint 265615139 + 387420489 z. -/
def route553 : Chain :=
  ⟨⟨6625407826, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6625407826 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 5751732 (mod 8388608): B = 6625995346 (mod 9663676416), clock 30, endpoint 265638692 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨6625995346, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6625995346 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 5751747 (mod 8388608): B = 6626012626 (mod 9663676416), clock 30, endpoint 265639385 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨6626012626, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6626012626 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 5752939 (mod 8388608): B = 6627385810 (mod 9663676416), clock 30, endpoint 265694438 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨6627385810, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6627385810 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 5753139 (mod 8388608): B = 6627616210 (mod 9663676416), clock 30, endpoint 797111018 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨6627616210, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6627616210 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 5753302 (mod 8388608): B = 6627803986 (mod 9663676416), clock 30, endpoint 797133602 + 1162261467 z. -/
def route558 : Chain :=
  ⟨⟨6627803986, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6627803986 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 5753374 (mod 8388608): B = 6627886930 (mod 9663676416), clock 30, endpoint 2391430736 + 3486784401 z. -/
def route559 : Chain :=
  ⟨⟨6627886930, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6627886930 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 5753623 (mod 8388608): B = 6628173778 (mod 9663676416), clock 30, endpoint 265726028 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨6628173778, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6628173778 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 5754483 (mod 8388608): B = 6629164498 (mod 9663676416), clock 30, endpoint 265765745 + 387420489 z. -/
def route561 : Chain :=
  ⟨⟨6629164498, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6629164498 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 5754567 (mod 8388608): B = 6629261266 (mod 9663676416), clock 30, endpoint 265769624 + 387420489 z. -/
def route562 : Chain :=
  ⟨⟨6629261266, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6629261266 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 5754597 (mod 8388608): B = 6629295826 (mod 9663676416), clock 30, endpoint 265771010 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨6629295826, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6629295826 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 5754936 (mod 8388608): B = 6629686354 (mod 9663676416), clock 30, endpoint 797359997 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨6629686354, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6629686354 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 5754985 (mod 8388608): B = 6629742802 (mod 9663676416), clock 30, endpoint 265788929 + 387420489 z. -/
def route565 : Chain :=
  ⟨⟨6629742802, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6629742802 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 5755262 (mod 8388608): B = 6630061906 (mod 9663676416), clock 30, endpoint 797405168 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨6630061906, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6630061906 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 5755375 (mod 8388608): B = 6630192082 (mod 9663676416), clock 30, endpoint 29534105 + 43046721 z. -/
def route567 : Chain :=
  ⟨⟨6630192082, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6630192082 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 5755615 (mod 8388608): B = 6630468562 (mod 9663676416), clock 30, endpoint 797454074 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨6630468562, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6630468562 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 5755691 (mod 8388608): B = 6630556114 (mod 9663676416), clock 30, endpoint 797464604 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨6630556114, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6630556114 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 5755863 (mod 8388608): B = 6630754258 (mod 9663676416), clock 30, endpoint 797488436 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨6630754258, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6630754258 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 5756042 (mod 8388608): B = 6630960466 (mod 9663676416), clock 30, endpoint 2392539707 + 3486784401 z. -/
def route571 : Chain :=
  ⟨⟨6630960466, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6630960466 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 5756376 (mod 8388608): B = 6631345234 (mod 9663676416), clock 30, endpoint 265853171 + 387420489 z. -/
def route572 : Chain :=
  ⟨⟨6631345234, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6631345234 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 5756414 (mod 8388608): B = 6631389010 (mod 9663676416), clock 30, endpoint 265854926 + 387420489 z. -/
def route573 : Chain :=
  ⟨⟨6631389010, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6631389010 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 5756574 (mod 8388608): B = 6631573330 (mod 9663676416), clock 30, endpoint 2392760837 + 3486784401 z. -/
def route574 : Chain :=
  ⟨⟨6631573330, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6631573330 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 5756879 (mod 8388608): B = 6631924690 (mod 9663676416), clock 30, endpoint 88625468 + 129140163 z. -/
def route575 : Chain :=
  ⟨⟨6631924690, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6631924690 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 5757435 (mod 8388608): B = 6632565202 (mod 9663676416), clock 30, endpoint 88634027 + 129140163 z. -/
def route576 : Chain :=
  ⟨⟨6632565202, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6632565202 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 5757592 (mod 8388608): B = 6632746066 (mod 9663676416), clock 30, endpoint 265909331 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨6632746066, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6632746066 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 5758703 (mod 8388608): B = 6634025938 (mod 9663676416), clock 30, endpoint 88653548 + 129140163 z. -/
def route578 : Chain :=
  ⟨⟨6634025938, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6634025938 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 5758917 (mod 8388608): B = 6634272466 (mod 9663676416), clock 30, endpoint 88656842 + 129140163 z. -/
def route579 : Chain :=
  ⟨⟨6634272466, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6634272466 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 5759117 (mod 8388608): B = 6634502866 (mod 9663676416), clock 30, endpoint 265979762 + 387420489 z. -/
def route580 : Chain :=
  ⟨⟨6634502866, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6634502866 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 5759472 (mod 8388608): B = 6634911826 (mod 9663676416), clock 30, endpoint 29555129 + 43046721 z. -/
def route581 : Chain :=
  ⟨⟨6634911826, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6634911826 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 5759615 (mod 8388608): B = 6635076562 (mod 9663676416), clock 30, endpoint 88667588 + 129140163 z. -/
def route582 : Chain :=
  ⟨⟨6635076562, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6635076562 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 5760100 (mod 8388608): B = 6635635282 (mod 9663676416), clock 30, endpoint 266025161 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨6635635282, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6635635282 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 5760335 (mod 8388608): B = 6635906002 (mod 9663676416), clock 30, endpoint 266036015 + 387420489 z. -/
def route584 : Chain :=
  ⟨⟨6635906002, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6635906002 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 5760665 (mod 8388608): B = 6636286162 (mod 9663676416), clock 30, endpoint 88683752 + 129140163 z. -/
def route585 : Chain :=
  ⟨⟨6636286162, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6636286162 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 5760741 (mod 8388608): B = 6636373714 (mod 9663676416), clock 30, endpoint 88684922 + 129140163 z. -/
def route586 : Chain :=
  ⟨⟨6636373714, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6636373714 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 5761019 (mod 8388608): B = 6636693970 (mod 9663676416), clock 30, endpoint 266067605 + 387420489 z. -/
def route587 : Chain :=
  ⟨⟨6636693970, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6636693970 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 5761235 (mod 8388608): B = 6636942802 (mod 9663676416), clock 30, endpoint 88692527 + 129140163 z. -/
def route588 : Chain :=
  ⟨⟨6636942802, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6636942802 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 5761446 (mod 8388608): B = 6637185874 (mod 9663676416), clock 30, endpoint 2394785918 + 3486784401 z. -/
def route589 : Chain :=
  ⟨⟨6637185874, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6637185874 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 5761784 (mod 8388608): B = 6637575250 (mod 9663676416), clock 30, endpoint 798308804 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨6637575250, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6637575250 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 5761919 (mod 8388608): B = 6637730770 (mod 9663676416), clock 30, endpoint 88703057 + 129140163 z. -/
def route591 : Chain :=
  ⟨⟨6637730770, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6637730770 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 5762152 (mod 8388608): B = 6637999186 (mod 9663676416), clock 30, endpoint 266119931 + 387420489 z. -/
def route592 : Chain :=
  ⟨⟨6637999186, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6637999186 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 5762312 (mod 8388608): B = 6638183506 (mod 9663676416), clock 30, endpoint 266127320 + 387420489 z. -/
def route593 : Chain :=
  ⟨⟨6638183506, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6638183506 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 5762451 (mod 8388608): B = 6638343634 (mod 9663676416), clock 30, endpoint 88711247 + 129140163 z. -/
def route594 : Chain :=
  ⟨⟨6638343634, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6638343634 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 5762578 (mod 8388608): B = 6638489938 (mod 9663676416), clock 30, endpoint 266139605 + 387420489 z. -/
def route595 : Chain :=
  ⟨⟨6638489938, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6638489938 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 5762920 (mod 8388608): B = 6638883922 (mod 9663676416), clock 30, endpoint 266155400 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨6638883922, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6638883922 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 5763360 (mod 8388608): B = 6639390802 (mod 9663676416), clock 30, endpoint 798527162 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨6639390802, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6639390802 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 5763380 (mod 8388608): B = 6639413842 (mod 9663676416), clock 30, endpoint 798529934 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨6639413842, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6639413842 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 5763441 (mod 8388608): B = 6639484114 (mod 9663676416), clock 30, endpoint 798538385 + 1162261467 z. -/
def route599 : Chain :=
  ⟨⟨6639484114, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6639484114 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 5763691 (mod 8388608): B = 6639772114 (mod 9663676416), clock 30, endpoint 798573026 + 1162261467 z. -/
def route600 : Chain :=
  ⟨⟨6639772114, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6639772114 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 5763710 (mod 8388608): B = 6639794002 (mod 9663676416), clock 30, endpoint 266191886 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨6639794002, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6639794002 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 5763824 (mod 8388608): B = 6639925330 (mod 9663676416), clock 30, endpoint 266197151 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨6639925330, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6639925330 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 5764067 (mod 8388608): B = 6640205266 (mod 9663676416), clock 30, endpoint 29578709 + 43046721 z. -/
def route603 : Chain :=
  ⟨⟨6640205266, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6640205266 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 5764781 (mod 8388608): B = 6641027794 (mod 9663676416), clock 30, endpoint 266241350 + 387420489 z. -/
def route604 : Chain :=
  ⟨⟨6641027794, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6641027794 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 5764997 (mod 8388608): B = 6641276626 (mod 9663676416), clock 30, endpoint 88750442 + 129140163 z. -/
def route605 : Chain :=
  ⟨⟨6641276626, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6641276626 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 5765508 (mod 8388608): B = 6641865298 (mod 9663676416), clock 30, endpoint 798824774 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨6641865298, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6641865298 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 5765848 (mod 8388608): B = 6642256978 (mod 9663676416), clock 30, endpoint 798871880 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨6642256978, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6642256978 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 5766190 (mod 8388608): B = 6642650962 (mod 9663676416), clock 30, endpoint 798919265 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨6642650962, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6642650962 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 5766469 (mod 8388608): B = 6642972370 (mod 9663676416), clock 30, endpoint 88773104 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨6642972370, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6642972370 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 5767078 (mod 8388608): B = 6643673938 (mod 9663676416), clock 30, endpoint 2397126899 + 3486784401 z. -/
def route610 : Chain :=
  ⟨⟨6643673938, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6643673938 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 5767638 (mod 8388608): B = 6644319058 (mod 9663676416), clock 30, endpoint 2397359666 + 3486784401 z. -/
def route611 : Chain :=
  ⟨⟨6644319058, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6644319058 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 5768861 (mod 8388608): B = 6645727954 (mod 9663676416), clock 30, endpoint 266429780 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨6645727954, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6645727954 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 5769079 (mod 8388608): B = 6645979090 (mod 9663676416), clock 30, endpoint 29604428 + 43046721 z. -/
def route613 : Chain :=
  ⟨⟨6645979090, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6645979090 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 5769155 (mod 8388608): B = 6646066642 (mod 9663676416), clock 30, endpoint 29604818 + 43046721 z. -/
def route614 : Chain :=
  ⟨⟨6646066642, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6646066642 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 5769455 (mod 8388608): B = 6646412242 (mod 9663676416), clock 30, endpoint 266457215 + 387420489 z. -/
def route615 : Chain :=
  ⟨⟨6646412242, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6646412242 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 5770019 (mod 8388608): B = 6647061970 (mod 9663676416), clock 30, endpoint 266483261 + 387420489 z. -/
def route616 : Chain :=
  ⟨⟨6647061970, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6647061970 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 5770095 (mod 8388608): B = 6647149522 (mod 9663676416), clock 30, endpoint 266486771 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨6647149522, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6647149522 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 5770462 (mod 8388608): B = 6647572306 (mod 9663676416), clock 30, endpoint 88834574 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨6647572306, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6647572306 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 5770567 (mod 8388608): B = 6647693266 (mod 9663676416), clock 30, endpoint 799525709 + 1162261467 z. -/
def route619 : Chain :=
  ⟨⟨6647693266, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6647693266 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 5770637 (mod 8388608): B = 6647773906 (mod 9663676416), clock 30, endpoint 29612423 + 43046721 z. -/
def route620 : Chain :=
  ⟨⟨6647773906, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6647773906 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 5770695 (mod 8388608): B = 6647840722 (mod 9663676416), clock 30, endpoint 266514482 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨6647840722, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6647840722 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 5770758 (mod 8388608): B = 6647913298 (mod 9663676416), clock 30, endpoint 29613044 + 43046721 z. -/
def route622 : Chain :=
  ⟨⟨6647913298, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6647913298 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 5770771 (mod 8388608): B = 6647928274 (mod 9663676416), clock 30, endpoint 266517992 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨6647928274, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6647928274 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 5770882 (mod 8388608): B = 6648056146 (mod 9663676416), clock 30, endpoint 799569353 + 1162261467 z. -/
def route624 : Chain :=
  ⟨⟨6648056146, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6648056146 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 5770979 (mod 8388608): B = 6648167890 (mod 9663676416), clock 30, endpoint 29614178 + 43046721 z. -/
def route625 : Chain :=
  ⟨⟨6648167890, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6648167890 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 5771186 (mod 8388608): B = 6648406354 (mod 9663676416), clock 30, endpoint 799611473 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨6648406354, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6648406354 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 5771262 (mod 8388608): B = 6648493906 (mod 9663676416), clock 30, endpoint 799622003 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨6648493906, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6648493906 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 5771343 (mod 8388608): B = 6648587218 (mod 9663676416), clock 30, endpoint 799633226 + 1162261467 z. -/
def route628 : Chain :=
  ⟨⟨6648587218, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6648587218 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 5771767 (mod 8388608): B = 6649075666 (mod 9663676416), clock 30, endpoint 266563991 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨6649075666, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6649075666 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 5771951 (mod 8388608): B = 6649287634 (mod 9663676416), clock 30, endpoint 9873056 + 14348907 z. -/
def route630 : Chain :=
  ⟨⟨6649287634, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6649287634 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 5772071 (mod 8388608): B = 6649425874 (mod 9663676416), clock 30, endpoint 7197606821 + 10460353203 z. -/
def route631 : Chain :=
  ⟨⟨6649425874, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6649425874 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 5772147 (mod 8388608): B = 6649513426 (mod 9663676416), clock 30, endpoint 266581541 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨6649513426, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6649513426 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 5772246 (mod 8388608): B = 6649627474 (mod 9663676416), clock 30, endpoint 266586113 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨6649627474, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6649627474 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 5772322 (mod 8388608): B = 6649715026 (mod 9663676416), clock 30, endpoint 266589623 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨6649715026, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6649715026 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 5773401 (mod 8388608): B = 6650958034 (mod 9663676416), clock 30, endpoint 29626607 + 43046721 z. -/
def route635 : Chain :=
  ⟨⟨6650958034, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6650958034 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 5773893 (mod 8388608): B = 6651524818 (mod 9663676416), clock 30, endpoint 88887395 + 129140163 z. -/
def route636 : Chain :=
  ⟨⟨6651524818, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6651524818 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 5773989 (mod 8388608): B = 6651635410 (mod 9663676416), clock 30, endpoint 88888871 + 129140163 z. -/
def route637 : Chain :=
  ⟨⟨6651635410, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6651635410 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 5774064 (mod 8388608): B = 6651721810 (mod 9663676416), clock 30, endpoint 29630009 + 43046721 z. -/
def route638 : Chain :=
  ⟨⟨6651721810, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6651721810 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 5774165 (mod 8388608): B = 6651838162 (mod 9663676416), clock 30, endpoint 800024222 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨6651838162, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6651838162 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 5774771 (mod 8388608): B = 6652536274 (mod 9663676416), clock 30, endpoint 800108183 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨6652536274, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6652536274 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 5775935 (mod 8388608): B = 6653877202 (mod 9663676416), clock 30, endpoint 2400808373 + 3486784401 z. -/
def route641 : Chain :=
  ⟨⟨6653877202, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6653877202 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 5776343 (mod 8388608): B = 6654347218 (mod 9663676416), clock 30, endpoint 2400977963 + 3486784401 z. -/
def route642 : Chain :=
  ⟨⟨6654347218, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6654347218 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 5776383 (mod 8388608): B = 6654393298 (mod 9663676416), clock 30, endpoint 88925726 + 129140163 z. -/
def route643 : Chain :=
  ⟨⟨6654393298, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6654393298 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 5776423 (mod 8388608): B = 6654439378 (mod 9663676416), clock 30, endpoint 7203033641 + 10460353203 z. -/
def route644 : Chain :=
  ⟨⟨6654439378, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6654439378 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 5776502 (mod 8388608): B = 6654530386 (mod 9663676416), clock 30, endpoint 266782673 + 387420489 z. -/
def route645 : Chain :=
  ⟨⟨6654530386, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6654530386 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 5776793 (mod 8388608): B = 6654865618 (mod 9663676416), clock 30, endpoint 29644013 + 43046721 z. -/
def route646 : Chain :=
  ⟨⟨6654865618, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6654865618 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 5776839 (mod 8388608): B = 6654918610 (mod 9663676416), clock 30, endpoint 88932746 + 129140163 z. -/
def route647 : Chain :=
  ⟨⟨6654918610, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6654918610 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 5777248 (mod 8388608): B = 6655389778 (mod 9663676416), clock 30, endpoint 800451377 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨6655389778, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6655389778 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 5777350 (mod 8388608): B = 6655507282 (mod 9663676416), clock 30, endpoint 7204189592 + 10460353203 z. -/
def route649 : Chain :=
  ⟨⟨6655507282, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6655507282 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 5777422 (mod 8388608): B = 6655590226 (mod 9663676416), clock 30, endpoint 266825162 + 387420489 z. -/
def route650 : Chain :=
  ⟨⟨6655590226, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6655590226 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 5777581 (mod 8388608): B = 6655773394 (mod 9663676416), clock 30, endpoint 266832506 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨6655773394, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6655773394 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 5777751 (mod 8388608): B = 6655969234 (mod 9663676416), clock 30, endpoint 88946786 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨6655969234, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6655969234 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 5777758 (mod 8388608): B = 6655977298 (mod 9663676416), clock 30, endpoint 800522039 + 1162261467 z. -/
def route653 : Chain :=
  ⟨⟨6655977298, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6655977298 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 5777832 (mod 8388608): B = 6656062546 (mod 9663676416), clock 30, endpoint 266844098 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨6656062546, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6656062546 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 5778258 (mod 8388608): B = 6656553298 (mod 9663676416), clock 30, endpoint 266863772 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨6656553298, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6656553298 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 5778638 (mod 8388608): B = 6656991058 (mod 9663676416), clock 30, endpoint 266881322 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨6656991058, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6656991058 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 5778642 (mod 8388608): B = 6656995666 (mod 9663676416), clock 30, endpoint 800644520 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨6656995666, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6656995666 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 5778663 (mod 8388608): B = 6657019858 (mod 9663676416), clock 30, endpoint 2401942286 + 3486784401 z. -/
def route658 : Chain :=
  ⟨⟨6657019858, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6657019858 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 5778752 (mod 8388608): B = 6657122386 (mod 9663676416), clock 30, endpoint 266886587 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨6657122386, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6657122386 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 5778910 (mod 8388608): B = 6657304402 (mod 9663676416), clock 30, endpoint 266893886 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨6657304402, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6657304402 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 5779086 (mod 8388608): B = 6657507154 (mod 9663676416), clock 30, endpoint 266902013 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨6657507154, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6657507154 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 5779119 (mod 8388608): B = 6657545170 (mod 9663676416), clock 30, endpoint 88967846 + 129140163 z. -/
def route662 : Chain :=
  ⟨⟨6657545170, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6657545170 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 5779323 (mod 8388608): B = 6657780178 (mod 9663676416), clock 30, endpoint 800738885 + 1162261467 z. -/
def route663 : Chain :=
  ⟨⟨6657780178, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6657780178 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 5779782 (mod 8388608): B = 6658308946 (mod 9663676416), clock 30, endpoint 800802470 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨6658308946, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6658308946 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 5779854 (mod 8388608): B = 6658391890 (mod 9663676416), clock 30, endpoint 266937482 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨6658391890, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6658391890 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 5779917 (mod 8388608): B = 6658464466 (mod 9663676416), clock 30, endpoint 88980131 + 129140163 z. -/
def route666 : Chain :=
  ⟨⟨6658464466, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6658464466 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 5780527 (mod 8388608): B = 6659167186 (mod 9663676416), clock 30, endpoint 800905691 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨6659167186, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6659167186 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 5780784 (mod 8388608): B = 6659463250 (mod 9663676416), clock 30, endpoint 88993478 + 129140163 z. -/
def route668 : Chain :=
  ⟨⟨6659463250, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6659463250 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 5781359 (mod 8388608): B = 6660125650 (mod 9663676416), clock 30, endpoint 267006989 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨6660125650, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6660125650 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 5781908 (mod 8388608): B = 6660758098 (mod 9663676416), clock 30, endpoint 801097031 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨6660758098, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6660758098 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 5782055 (mod 8388608): B = 6660927442 (mod 9663676416), clock 30, endpoint 7210056584 + 10460353203 z. -/
def route671 : Chain :=
  ⟨⟨6660927442, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6660927442 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 5782098 (mod 8388608): B = 6660976978 (mod 9663676416), clock 30, endpoint 801123356 + 1162261467 z. -/
def route672 : Chain :=
  ⟨⟨6660976978, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6660976978 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 5782119 (mod 8388608): B = 6661001170 (mod 9663676416), clock 30, endpoint 267042089 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨6661001170, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6661001170 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 5782174 (mod 8388608): B = 6661064530 (mod 9663676416), clock 30, endpoint 801133886 + 1162261467 z. -/
def route674 : Chain :=
  ⟨⟨6661064530, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6661064530 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 5782366 (mod 8388608): B = 6661285714 (mod 9663676416), clock 30, endpoint 801160490 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨6661285714, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6661285714 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 5782370 (mod 8388608): B = 6661290322 (mod 9663676416), clock 30, endpoint 267053681 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨6661290322, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6661290322 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 5782760 (mod 8388608): B = 6661739602 (mod 9663676416), clock 30, endpoint 89023898 + 129140163 z. -/
def route677 : Chain :=
  ⟨⟨6661739602, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6661739602 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 5783411 (mod 8388608): B = 6662489554 (mod 9663676416), clock 30, endpoint 267101759 + 387420489 z. -/
def route678 : Chain :=
  ⟨⟨6662489554, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6662489554 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 5784361 (mod 8388608): B = 6663583954 (mod 9663676416), clock 30, endpoint 267145634 + 387420489 z. -/
def route679 : Chain :=
  ⟨⟨6663583954, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6663583954 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 5784696 (mod 8388608): B = 6663969874 (mod 9663676416), clock 30, endpoint 2404449947 + 3486784401 z. -/
def route680 : Chain :=
  ⟨⟨6663969874, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6663969874 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 5785222 (mod 8388608): B = 6664575826 (mod 9663676416), clock 30, endpoint 29687267 + 43046721 z. -/
def route681 : Chain :=
  ⟨⟨6664575826, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6664575826 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 5785585 (mod 8388608): B = 6664994002 (mod 9663676416), clock 30, endpoint 267202163 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨6664994002, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6664994002 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 5785919 (mod 8388608): B = 6665378770 (mod 9663676416), clock 30, endpoint 267217589 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨6665378770, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6665378770 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 5786013 (mod 8388608): B = 6665487058 (mod 9663676416), clock 30, endpoint 29691326 + 43046721 z. -/
def route684 : Chain :=
  ⟨⟨6665487058, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6665487058 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 5786127 (mod 8388608): B = 6665618386 (mod 9663676416), clock 30, endpoint 29691911 + 43046721 z. -/
def route685 : Chain :=
  ⟨⟨6665618386, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6665618386 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 5786345 (mod 8388608): B = 6665869522 (mod 9663676416), clock 30, endpoint 267237263 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨6665869522, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6665869522 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 5786419 (mod 8388608): B = 6665954770 (mod 9663676416), clock 30, endpoint 2405166122 + 3486784401 z. -/
def route687 : Chain :=
  ⟨⟨6665954770, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6665954770 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 5786539 (mod 8388608): B = 6666093010 (mod 9663676416), clock 30, endpoint 801738668 + 1162261467 z. -/
def route688 : Chain :=
  ⟨⟨6666093010, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6666093010 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 5786643 (mod 8388608): B = 6666212818 (mod 9663676416), clock 30, endpoint 801753077 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨6666212818, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6666212818 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 5786687 (mod 8388608): B = 6666263506 (mod 9663676416), clock 30, endpoint 267253058 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨6666263506, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6666263506 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 5787094 (mod 8388608): B = 6666732370 (mod 9663676416), clock 30, endpoint 801815564 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨6666732370, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6666732370 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 5787206 (mod 8388608): B = 6666861394 (mod 9663676416), clock 30, endpoint 89092343 + 129140163 z. -/
def route692 : Chain :=
  ⟨⟨6666861394, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6666861394 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 5787295 (mod 8388608): B = 6666963922 (mod 9663676416), clock 30, endpoint 267281138 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨6666963922, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6666963922 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 5787409 (mod 8388608): B = 6667095250 (mod 9663676416), clock 30, endpoint 267286403 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨6667095250, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6667095250 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 5787474 (mod 8388608): B = 6667170130 (mod 9663676416), clock 30, endpoint 801868214 + 1162261467 z. -/
def route695 : Chain :=
  ⟨⟨6667170130, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6667170130 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 5787550 (mod 8388608): B = 6667257682 (mod 9663676416), clock 30, endpoint 801878744 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨6667257682, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6667257682 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 5787561 (mod 8388608): B = 6667270354 (mod 9663676416), clock 30, endpoint 267293423 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨6667270354, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6667270354 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 5787781 (mod 8388608): B = 6667523794 (mod 9663676416), clock 30, endpoint 267303584 + 387420489 z. -/
def route698 : Chain :=
  ⟨⟨6667523794, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6667523794 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 5788401 (mod 8388608): B = 6668238034 (mod 9663676416), clock 30, endpoint 801996653 + 1162261467 z. -/
def route699 : Chain :=
  ⟨⟨6668238034, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6668238034 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 5788543 (mod 8388608): B = 6668401618 (mod 9663676416), clock 30, endpoint 89112926 + 129140163 z. -/
def route700 : Chain :=
  ⟨⟨6668401618, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6668401618 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 5788663 (mod 8388608): B = 6668539858 (mod 9663676416), clock 30, endpoint 267344318 + 387420489 z. -/
def route701 : Chain :=
  ⟨⟨6668539858, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6668539858 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 5789031 (mod 8388608): B = 6668963794 (mod 9663676416), clock 30, endpoint 2406251819 + 3486784401 z. -/
def route702 : Chain :=
  ⟨⟨6668963794, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6668963794 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 5790499 (mod 8388608): B = 6670654930 (mod 9663676416), clock 30, endpoint 802287335 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨6670654930, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6670654930 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 5790505 (mod 8388608): B = 6670661842 (mod 9663676416), clock 30, endpoint 89143130 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨6670661842, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6670661842 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 5790983 (mod 8388608): B = 6671212498 (mod 9663676416), clock 30, endpoint 802354394 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨6671212498, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6671212498 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 5791251 (mod 8388608): B = 6671521234 (mod 9663676416), clock 30, endpoint 802391528 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨6671521234, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6671521234 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 5791379 (mod 8388608): B = 6671668690 (mod 9663676416), clock 30, endpoint 89156585 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨6671668690, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6671668690 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 5791657 (mod 8388608): B = 6671988946 (mod 9663676416), clock 30, endpoint 267482594 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨6671988946, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6671988946 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 5791759 (mod 8388608): B = 6672106450 (mod 9663676416), clock 30, endpoint 89162435 + 129140163 z. -/
def route709 : Chain :=
  ⟨⟨6672106450, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6672106450 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 5792063 (mod 8388608): B = 6672456658 (mod 9663676416), clock 30, endpoint 89167115 + 129140163 z. -/
def route710 : Chain :=
  ⟨⟨6672456658, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6672456658 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 5792215 (mod 8388608): B = 6672631762 (mod 9663676416), clock 30, endpoint 89169455 + 129140163 z. -/
def route711 : Chain :=
  ⟨⟨6672631762, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6672631762 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 5792450 (mod 8388608): B = 6672902482 (mod 9663676416), clock 30, endpoint 802557650 + 1162261467 z. -/
def route712 : Chain :=
  ⟨⟨6672902482, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6672902482 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 5792555 (mod 8388608): B = 6673023442 (mod 9663676416), clock 30, endpoint 2407716596 + 3486784401 z. -/
def route713 : Chain :=
  ⟨⟨6673023442, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6673023442 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 5792586 (mod 8388608): B = 6673059154 (mod 9663676416), clock 30, endpoint 802576493 + 1162261467 z. -/
def route714 : Chain :=
  ⟨⟨6673059154, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6673059154 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 5792835 (mod 8388608): B = 6673346002 (mod 9663676416), clock 30, endpoint 802610993 + 1162261467 z. -/
def route715 : Chain :=
  ⟨⟨6673346002, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6673346002 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 5792847 (mod 8388608): B = 6673359826 (mod 9663676416), clock 30, endpoint 802612658 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨6673359826, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6673359826 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 5792967 (mod 8388608): B = 6673498066 (mod 9663676416), clock 30, endpoint 29727011 + 43046721 z. -/
def route717 : Chain :=
  ⟨⟨6673498066, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6673498066 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 5793447 (mod 8388608): B = 6674051026 (mod 9663676416), clock 30, endpoint 2408087360 + 3486784401 z. -/
def route718 : Chain :=
  ⟨⟨6674051026, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6674051026 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 5793519 (mod 8388608): B = 6674133970 (mod 9663676416), clock 30, endpoint 802705763 + 1162261467 z. -/
def route719 : Chain :=
  ⟨⟨6674133970, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6674133970 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 5793930 (mod 8388608): B = 6674607442 (mod 9663676416), clock 30, endpoint 267587570 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨6674607442, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6674607442 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 5794723 (mod 8388608): B = 6675520978 (mod 9663676416), clock 30, endpoint 89208065 + 129140163 z. -/
def route721 : Chain :=
  ⟨⟨6675520978, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6675520978 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 5794930 (mod 8388608): B = 6675759442 (mod 9663676416), clock 30, endpoint 802901261 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨6675759442, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6675759442 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 5795230 (mod 8388608): B = 6676105042 (mod 9663676416), clock 30, endpoint 267647609 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨6676105042, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6676105042 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 5795374 (mod 8388608): B = 6676270930 (mod 9663676416), clock 30, endpoint 267654260 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨6676270930, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6676270930 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 5795903 (mod 8388608): B = 6676880338 (mod 9663676416), clock 30, endpoint 803036072 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨6676880338, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6676880338 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 5796184 (mod 8388608): B = 6677204050 (mod 9663676416), clock 30, endpoint 803075006 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨6677204050, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6677204050 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 5796431 (mod 8388608): B = 6677488594 (mod 9663676416), clock 30, endpoint 2409327686 + 3486784401 z. -/
def route727 : Chain :=
  ⟨⟨6677488594, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6677488594 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 5796815 (mod 8388608): B = 6677930962 (mod 9663676416), clock 30, endpoint 803162432 + 1162261467 z. -/
def route728 : Chain :=
  ⟨⟨6677930962, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6677930962 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 5796849 (mod 8388608): B = 6677970130 (mod 9663676416), clock 30, endpoint 267722381 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨6677970130, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6677970130 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 5797172 (mod 8388608): B = 6678342226 (mod 9663676416), clock 30, endpoint 803211896 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨6678342226, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6678342226 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 5797573 (mod 8388608): B = 6678804178 (mod 9663676416), clock 30, endpoint 89251940 + 129140163 z. -/
def route731 : Chain :=
  ⟨⟨6678804178, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6678804178 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 5797778 (mod 8388608): B = 6679040338 (mod 9663676416), clock 30, endpoint 803295857 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨6679040338, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6679040338 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 5797930 (mod 8388608): B = 6679215442 (mod 9663676416), clock 30, endpoint 803316917 + 1162261467 z. -/
def route733 : Chain :=
  ⟨⟨6679215442, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6679215442 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 5797941 (mod 8388608): B = 6679228114 (mod 9663676416), clock 30, endpoint 267772817 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨6679228114, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6679228114 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 5797952 (mod 8388608): B = 6679240786 (mod 9663676416), clock 30, endpoint 803319965 + 1162261467 z. -/
def route735 : Chain :=
  ⟨⟨6679240786, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6679240786 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 5798482 (mod 8388608): B = 6679851346 (mod 9663676416), clock 30, endpoint 2410180193 + 3486784401 z. -/
def route736 : Chain :=
  ⟨⟨6679851346, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6679851346 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 5798509 (mod 8388608): B = 6679882450 (mod 9663676416), clock 30, endpoint 29755451 + 43046721 z. -/
def route737 : Chain :=
  ⟨⟨6679882450, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6679882450 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 5798654 (mod 8388608): B = 6680049490 (mod 9663676416), clock 30, endpoint 803417231 + 1162261467 z. -/
def route738 : Chain :=
  ⟨⟨6680049490, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6680049490 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 5798742 (mod 8388608): B = 6680150866 (mod 9663676416), clock 30, endpoint 2410288265 + 3486784401 z. -/
def route739 : Chain :=
  ⟨⟨6680150866, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6680150866 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 5799122 (mod 8388608): B = 6680588626 (mod 9663676416), clock 30, endpoint 2410446215 + 3486784401 z. -/
def route740 : Chain :=
  ⟨⟨6680588626, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6680588626 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 5799565 (mod 8388608): B = 6681098962 (mod 9663676416), clock 30, endpoint 29760869 + 43046721 z. -/
def route741 : Chain :=
  ⟨⟨6681098962, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6681098962 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 5800307 (mod 8388608): B = 6681953746 (mod 9663676416), clock 30, endpoint 267882086 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨6681953746, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6681953746 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 5800385 (mod 8388608): B = 6682043602 (mod 9663676416), clock 30, endpoint 803657063 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨6682043602, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6682043602 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 5801067 (mod 8388608): B = 6682829266 (mod 9663676416), clock 30, endpoint 267917186 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨6682829266, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6682829266 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 5801143 (mod 8388608): B = 6682916818 (mod 9663676416), clock 30, endpoint 2411286257 + 3486784401 z. -/
def route745 : Chain :=
  ⟨⟨6682916818, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6682916818 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 5801782 (mod 8388608): B = 6683652946 (mod 9663676416), clock 30, endpoint 2411551865 + 3486784401 z. -/
def route746 : Chain :=
  ⟨⟨6683652946, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6683652946 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 5801927 (mod 8388608): B = 6683819986 (mod 9663676416), clock 30, endpoint 803870711 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨6683819986, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6683819986 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 5802055 (mod 8388608): B = 6683967442 (mod 9663676416), clock 30, endpoint 267962816 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨6683967442, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6683967442 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 5802318 (mod 8388608): B = 6684270418 (mod 9663676416), clock 30, endpoint 803924885 + 1162261467 z. -/
def route749 : Chain :=
  ⟨⟨6684270418, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6684270418 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 5802366 (mod 8388608): B = 6684325714 (mod 9663676416), clock 30, endpoint 267977180 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨6684325714, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6684325714 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 5802519 (mod 8388608): B = 6684501970 (mod 9663676416), clock 30, endpoint 267984245 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨6684501970, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6684501970 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 5802570 (mod 8388608): B = 6684560722 (mod 9663676416), clock 30, endpoint 2411879399 + 3486784401 z. -/
def route752 : Chain :=
  ⟨⟨6684560722, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6684560722 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 5802595 (mod 8388608): B = 6684589522 (mod 9663676416), clock 30, endpoint 267987755 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨6684589522, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6684589522 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 5802822 (mod 8388608): B = 6684851026 (mod 9663676416), clock 30, endpoint 267998240 + 387420489 z. -/
def route754 : Chain :=
  ⟨⟨6684851026, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6684851026 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 5803007 (mod 8388608): B = 6685064146 (mod 9663676416), clock 30, endpoint 89335595 + 129140163 z. -/
def route755 : Chain :=
  ⟨⟨6685064146, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6685064146 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 5803040 (mod 8388608): B = 6685102162 (mod 9663676416), clock 30, endpoint 804024920 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨6685102162, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6685102162 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 5803191 (mod 8388608): B = 6685276114 (mod 9663676416), clock 30, endpoint 21709237700 + 31381059609 z. -/
def route757 : Chain :=
  ⟨⟨6685276114, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6685276114 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 5803306 (mod 8388608): B = 6685408594 (mod 9663676416), clock 30, endpoint 804061775 + 1162261467 z. -/
def route758 : Chain :=
  ⟨⟨6685408594, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6685408594 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 5803431 (mod 8388608): B = 6685552594 (mod 9663676416), clock 30, endpoint 268026365 + 387420489 z. -/
def route759 : Chain :=
  ⟨⟨6685552594, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6685552594 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 5803720 (mod 8388608): B = 6685885522 (mod 9663676416), clock 30, endpoint 268039712 + 387420489 z. -/
def route760 : Chain :=
  ⟨⟨6685885522, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6685885522 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 5803762 (mod 8388608): B = 6685933906 (mod 9663676416), clock 30, endpoint 804124955 + 1162261467 z. -/
def route761 : Chain :=
  ⟨⟨6685933906, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6685933906 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 5804267 (mod 8388608): B = 6686515666 (mod 9663676416), clock 30, endpoint 268064975 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨6686515666, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6686515666 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 5804375 (mod 8388608): B = 6686640082 (mod 9663676416), clock 30, endpoint 89356655 + 129140163 z. -/
def route763 : Chain :=
  ⟨⟨6686640082, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6686640082 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 5804863 (mod 8388608): B = 6687202258 (mod 9663676416), clock 30, endpoint 2412832502 + 3486784401 z. -/
def route764 : Chain :=
  ⟨⟨6687202258, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6687202258 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 5805653 (mod 8388608): B = 6688112338 (mod 9663676416), clock 30, endpoint 89376329 + 129140163 z. -/
def route765 : Chain :=
  ⟨⟨6688112338, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6688112338 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 5805741 (mod 8388608): B = 6688213714 (mod 9663676416), clock 30, endpoint 268133051 + 387420489 z. -/
def route766 : Chain :=
  ⟨⟨6688213714, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6688213714 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 5806149 (mod 8388608): B = 6688683730 (mod 9663676416), clock 30, endpoint 268151897 + 387420489 z. -/
def route767 : Chain :=
  ⟨⟨6688683730, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6688683730 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 5806235 (mod 8388608): B = 6688782802 (mod 9663676416), clock 30, endpoint 268155866 + 387420489 z. -/
def route768 : Chain :=
  ⟨⟨6688782802, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6688782802 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 5806403 (mod 8388608): B = 6688976338 (mod 9663676416), clock 30, endpoint 268163624 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨6688976338, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6688976338 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 5806427 (mod 8388608): B = 6689003986 (mod 9663676416), clock 30, endpoint 89388245 + 129140163 z. -/
def route770 : Chain :=
  ⟨⟨6689003986, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6689003986 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 5807459 (mod 8388608): B = 6690192850 (mod 9663676416), clock 30, endpoint 29801378 + 43046721 z. -/
def route771 : Chain :=
  ⟨⟨6690192850, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6690192850 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 5807551 (mod 8388608): B = 6690298834 (mod 9663676416), clock 30, endpoint 2413949789 + 3486784401 z. -/
def route772 : Chain :=
  ⟨⟨6690298834, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6690298834 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 5807895 (mod 8388608): B = 6690695122 (mod 9663676416), clock 30, endpoint 89410844 + 129140163 z. -/
def route773 : Chain :=
  ⟨⟨6690695122, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6690695122 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 5808161 (mod 8388608): B = 6691001554 (mod 9663676416), clock 30, endpoint 89414939 + 129140163 z. -/
def route774 : Chain :=
  ⟨⟨6691001554, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6691001554 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 5808389 (mod 8388608): B = 6691264210 (mod 9663676416), clock 30, endpoint 89418449 + 129140163 z. -/
def route775 : Chain :=
  ⟨⟨6691264210, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6691264210 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 5808455 (mod 8388608): B = 6691340242 (mod 9663676416), clock 30, endpoint 268258394 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨6691340242, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6691340242 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 5808731 (mod 8388608): B = 6691658194 (mod 9663676416), clock 30, endpoint 89423714 + 129140163 z. -/
def route777 : Chain :=
  ⟨⟨6691658194, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6691658194 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 5809299 (mod 8388608): B = 6692312530 (mod 9663676416), clock 30, endpoint 2414676359 + 3486784401 z. -/
def route778 : Chain :=
  ⟨⟨6692312530, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6692312530 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 5809306 (mod 8388608): B = 6692320594 (mod 9663676416), clock 30, endpoint 268297697 + 387420489 z. -/
def route779 : Chain :=
  ⟨⟨6692320594, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6692320594 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 5809427 (mod 8388608): B = 6692459986 (mod 9663676416), clock 30, endpoint 268303286 + 387420489 z. -/
def route780 : Chain :=
  ⟨⟨6692459986, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6692459986 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 5809496 (mod 8388608): B = 6692539474 (mod 9663676416), clock 30, endpoint 268306472 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨6692539474, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6692539474 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 5809769 (mod 8388608): B = 6692853970 (mod 9663676416), clock 30, endpoint 268319081 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨6692853970, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6692853970 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 5809808 (mod 8388608): B = 6692898898 (mod 9663676416), clock 30, endpoint 268320881 + 387420489 z. -/
def route783 : Chain :=
  ⟨⟨6692898898, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6692898898 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 5810058 (mod 8388608): B = 6693186898 (mod 9663676416), clock 30, endpoint 804997280 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨6693186898, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6693186898 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 5810192 (mod 8388608): B = 6693341266 (mod 9663676416), clock 30, endpoint 805015847 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨6693341266, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6693341266 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 5810264 (mod 8388608): B = 6693424210 (mod 9663676416), clock 30, endpoint 268341941 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨6693424210, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6693424210 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 5810327 (mod 8388608): B = 6693496786 (mod 9663676416), clock 30, endpoint 2415103652 + 3486784401 z. -/
def route787 : Chain :=
  ⟨⟨6693496786, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6693496786 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 5810458 (mod 8388608): B = 6693647698 (mod 9663676416), clock 30, endpoint 2415158102 + 3486784401 z. -/
def route788 : Chain :=
  ⟨⟨6693647698, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6693647698 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 5811142 (mod 8388608): B = 6694435666 (mod 9663676416), clock 30, endpoint 805147472 + 1162261467 z. -/
def route789 : Chain :=
  ⟨⟨6694435666, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6694435666 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 5811294 (mod 8388608): B = 6694610770 (mod 9663676416), clock 30, endpoint 805168532 + 1162261467 z. -/
def route790 : Chain :=
  ⟨⟨6694610770, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6694610770 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 5811378 (mod 8388608): B = 6694707538 (mod 9663676416), clock 30, endpoint 805180169 + 1162261467 z. -/
def route791 : Chain :=
  ⟨⟨6694707538, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6694707538 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 5811815 (mod 8388608): B = 6695210962 (mod 9663676416), clock 30, endpoint 2415722150 + 3486784401 z. -/
def route792 : Chain :=
  ⟨⟨6695210962, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6695210962 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 5812339 (mod 8388608): B = 6695814610 (mod 9663676416), clock 30, endpoint 268437773 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨6695814610, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6695814610 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 5813610 (mod 8388608): B = 6697278802 (mod 9663676416), clock 30, endpoint 805489418 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨6697278802, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6697278802 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 5814030 (mod 8388608): B = 6697762642 (mod 9663676416), clock 30, endpoint 805547612 + 1162261467 z. -/
def route795 : Chain :=
  ⟨⟨6697762642, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6697762642 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 5814066 (mod 8388608): B = 6697804114 (mod 9663676416), clock 30, endpoint 805552598 + 1162261467 z. -/
def route796 : Chain :=
  ⟨⟨6697804114, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6697804114 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 5814104 (mod 8388608): B = 6697847890 (mod 9663676416), clock 30, endpoint 805557863 + 1162261467 z. -/
def route797 : Chain :=
  ⟨⟨6697847890, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6697847890 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 5814314 (mod 8388608): B = 6698089810 (mod 9663676416), clock 30, endpoint 2416760876 + 3486784401 z. -/
def route798 : Chain :=
  ⟨⟨6698089810, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6698089810 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 5814840 (mod 8388608): B = 6698695762 (mod 9663676416), clock 30, endpoint 2416979513 + 3486784401 z. -/
def route799 : Chain :=
  ⟨⟨6698695762, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6698695762 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 5815075 (mod 8388608): B = 6698966482 (mod 9663676416), clock 30, endpoint 268564133 + 387420489 z. -/
def route800 : Chain :=
  ⟨⟨6698966482, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6698966482 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 5815701 (mod 8388608): B = 6699687634 (mod 9663676416), clock 30, endpoint 9947891 + 14348907 z. -/
def route801 : Chain :=
  ⟨⟨6699687634, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6699687634 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 5816134 (mod 8388608): B = 6700186450 (mod 9663676416), clock 30, endpoint 89537681 + 129140163 z. -/
def route802 : Chain :=
  ⟨⟨6700186450, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6700186450 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 5816280 (mod 8388608): B = 6700354642 (mod 9663676416), clock 30, endpoint 2417578058 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨6700354642, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6700354642 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 5816327 (mod 8388608): B = 6700408786 (mod 9663676416), clock 30, endpoint 2417597594 + 3486784401 z. -/
def route804 : Chain :=
  ⟨⟨6700408786, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6700408786 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 5816899 (mod 8388608): B = 6701067730 (mod 9663676416), clock 30, endpoint 268648373 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨6701067730, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6701067730 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 5817127 (mod 8388608): B = 6701330386 (mod 9663676416), clock 30, endpoint 2417930120 + 3486784401 z. -/
def route806 : Chain :=
  ⟨⟨6701330386, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6701330386 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 5817286 (mod 8388608): B = 6701513554 (mod 9663676416), clock 30, endpoint 268666247 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨6701513554, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6701513554 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 5817355 (mod 8388608): B = 6701593042 (mod 9663676416), clock 30, endpoint 268669433 + 387420489 z. -/
def route808 : Chain :=
  ⟨⟨6701593042, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6701593042 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 5817599 (mod 8388608): B = 6701874130 (mod 9663676416), clock 30, endpoint 2418126311 + 3486784401 z. -/
def route809 : Chain :=
  ⟨⟨6701874130, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6701874130 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 5817667 (mod 8388608): B = 6701952466 (mod 9663676416), clock 30, endpoint 268683842 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨6701952466, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6701952466 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 5817958 (mod 8388608): B = 6702287698 (mod 9663676416), clock 30, endpoint 89565761 + 129140163 z. -/
def route811 : Chain :=
  ⟨⟨6702287698, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6702287698 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 5818475 (mod 8388608): B = 6702883282 (mod 9663676416), clock 30, endpoint 29857907 + 43046721 z. -/
def route812 : Chain :=
  ⟨⟨6702883282, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6702883282 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 5818495 (mod 8388608): B = 6702906322 (mod 9663676416), clock 30, endpoint 268722083 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨6702906322, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6702906322 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 5818606 (mod 8388608): B = 6703034194 (mod 9663676416), clock 30, endpoint 806181626 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨6703034194, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6703034194 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 5818609 (mod 8388608): B = 6703037650 (mod 9663676416), clock 30, endpoint 268727348 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨6703037650, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6703037650 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 5818735 (mod 8388608): B = 6703182802 (mod 9663676416), clock 30, endpoint 806199500 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨6703182802, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6703182802 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 5818807 (mod 8388608): B = 6703265746 (mod 9663676416), clock 30, endpoint 268736492 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨6703265746, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6703265746 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 5819159 (mod 8388608): B = 6703671250 (mod 9663676416), clock 30, endpoint 29861417 + 43046721 z. -/
def route818 : Chain :=
  ⟨⟨6703671250, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6703671250 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 5819225 (mod 8388608): B = 6703747282 (mod 9663676416), clock 30, endpoint 268755797 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨6703747282, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6703747282 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 5819429 (mod 8388608): B = 6703982290 (mod 9663676416), clock 30, endpoint 29862803 + 43046721 z. -/
def route820 : Chain :=
  ⟨⟨6703982290, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6703982290 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 5819642 (mod 8388608): B = 6704227666 (mod 9663676416), clock 30, endpoint 2418975497 + 3486784401 z. -/
def route821 : Chain :=
  ⟨⟨6704227666, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6704227666 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 5819771 (mod 8388608): B = 6704376274 (mod 9663676416), clock 30, endpoint 29864558 + 43046721 z. -/
def route822 : Chain :=
  ⟨⟨6704376274, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6704376274 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 5820207 (mod 8388608): B = 6704878546 (mod 9663676416), clock 30, endpoint 89600384 + 129140163 z. -/
def route823 : Chain :=
  ⟨⟨6704878546, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6704878546 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 5820251 (mod 8388608): B = 6704929234 (mod 9663676416), clock 30, endpoint 268803182 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨6704929234, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6704929234 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 5821599 (mod 8388608): B = 6706482130 (mod 9663676416), clock 30, endpoint 89621813 + 129140163 z. -/
def route825 : Chain :=
  ⟨⟨6706482130, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6706482130 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 5821775 (mod 8388608): B = 6706684882 (mod 9663676416), clock 30, endpoint 806620700 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨6706684882, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6706684882 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 5822289 (mod 8388608): B = 6707277010 (mod 9663676416), clock 30, endpoint 806691914 + 1162261467 z. -/
def route827 : Chain :=
  ⟨⟨6707277010, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6707277010 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 5822808 (mod 8388608): B = 6707874898 (mod 9663676416), clock 30, endpoint 2420291468 + 3486784401 z. -/
def route828 : Chain :=
  ⟨⟨6707874898, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6707874898 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 5822883 (mod 8388608): B = 6707961298 (mod 9663676416), clock 30, endpoint 9960176 + 14348907 z. -/
def route829 : Chain :=
  ⟨⟨6707961298, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6707961298 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 5823471 (mod 8388608): B = 6708638674 (mod 9663676416), clock 30, endpoint 268951895 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨6708638674, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6708638674 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 5824295 (mod 8388608): B = 6709587922 (mod 9663676416), clock 30, endpoint 2420909552 + 3486784401 z. -/
def route831 : Chain :=
  ⟨⟨6709587922, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6709587922 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 5824519 (mod 8388608): B = 6709845970 (mod 9663676416), clock 30, endpoint 2421002657 + 3486784401 z. -/
def route832 : Chain :=
  ⟨⟨6709845970, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6709845970 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 5824575 (mod 8388608): B = 6709910482 (mod 9663676416), clock 30, endpoint 269002883 + 387420489 z. -/
def route833 : Chain :=
  ⟨⟨6709910482, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6709910482 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 5824644 (mod 8388608): B = 6709989970 (mod 9663676416), clock 30, endpoint 269006069 + 387420489 z. -/
def route834 : Chain :=
  ⟨⟨6709989970, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6709989970 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 5824859 (mod 8388608): B = 6710237650 (mod 9663676416), clock 30, endpoint 29890667 + 43046721 z. -/
def route835 : Chain :=
  ⟨⟨6710237650, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6710237650 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 5824995 (mod 8388608): B = 6710394322 (mod 9663676416), clock 30, endpoint 89674094 + 129140163 z. -/
def route836 : Chain :=
  ⟨⟨6710394322, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6710394322 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 5825112 (mod 8388608): B = 6710529106 (mod 9663676416), clock 30, endpoint 807083048 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨6710529106, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6710529106 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 5825337 (mod 8388608): B = 6710788306 (mod 9663676416), clock 30, endpoint 89679359 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨6710788306, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6710788306 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 5825602 (mod 8388608): B = 6711093586 (mod 9663676416), clock 30, endpoint 269050313 + 387420489 z. -/
def route839 : Chain :=
  ⟨⟨6711093586, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6711093586 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 5825849 (mod 8388608): B = 6711378130 (mod 9663676416), clock 30, endpoint 807185162 + 1162261467 z. -/
def route840 : Chain :=
  ⟨⟨6711378130, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6711378130 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 5826007 (mod 8388608): B = 6711560146 (mod 9663676416), clock 30, endpoint 2421621155 + 3486784401 z. -/
def route841 : Chain :=
  ⟨⟨6711560146, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6711560146 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 5826058 (mod 8388608): B = 6711618898 (mod 9663676416), clock 30, endpoint 269071373 + 387420489 z. -/
def route842 : Chain :=
  ⟨⟨6711618898, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6711618898 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 5826096 (mod 8388608): B = 6711662674 (mod 9663676416), clock 30, endpoint 269073128 + 387420489 z. -/
def route843 : Chain :=
  ⟨⟨6711662674, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6711662674 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 5826171 (mod 8388608): B = 6711749074 (mod 9663676416), clock 30, endpoint 269076593 + 387420489 z. -/
def route844 : Chain :=
  ⟨⟨6711749074, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6711749074 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 5826552 (mod 8388608): B = 6712187986 (mod 9663676416), clock 30, endpoint 269094188 + 387420489 z. -/
def route845 : Chain :=
  ⟨⟨6712187986, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6712187986 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 5827187 (mod 8388608): B = 6712919506 (mod 9663676416), clock 30, endpoint 807370544 + 1162261467 z. -/
def route846 : Chain :=
  ⟨⟨6712919506, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6712919506 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 5827799 (mod 8388608): B = 6713624530 (mod 9663676416), clock 30, endpoint 2422366013 + 3486784401 z. -/
def route847 : Chain :=
  ⟨⟨6713624530, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6713624530 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 5828421 (mod 8388608): B = 6714341074 (mod 9663676416), clock 30, endpoint 29908946 + 43046721 z. -/
def route848 : Chain :=
  ⟨⟨6714341074, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6714341074 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 5828740 (mod 8388608): B = 6714708562 (mod 9663676416), clock 30, endpoint 807585716 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨6714708562, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6714708562 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 5829686 (mod 8388608): B = 6715798354 (mod 9663676416), clock 30, endpoint 89746310 + 129140163 z. -/
def route850 : Chain :=
  ⟨⟨6715798354, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6715798354 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 5830132 (mod 8388608): B = 6716312146 (mod 9663676416), clock 30, endpoint 269259527 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨6716312146, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6716312146 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 5830392 (mod 8388608): B = 6716611666 (mod 9663676416), clock 30, endpoint 807814604 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨6716611666, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6716611666 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 5830598 (mod 8388608): B = 6716848978 (mod 9663676416), clock 30, endpoint 89760350 + 129140163 z. -/
def route853 : Chain :=
  ⟨⟨6716848978, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6716848978 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 5831229 (mod 8388608): B = 6717575890 (mod 9663676416), clock 30, endpoint 29923355 + 43046721 z. -/
def route854 : Chain :=
  ⟨⟨6717575890, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6717575890 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 5831698 (mod 8388608): B = 6718116178 (mod 9663676416), clock 30, endpoint 2423986661 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨6718116178, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6718116178 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 5832159 (mod 8388608): B = 6718647250 (mod 9663676416), clock 30, endpoint 2424178277 + 3486784401 z. -/
def route856 : Chain :=
  ⟨⟨6718647250, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6718647250 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 5832427 (mod 8388608): B = 6718955986 (mod 9663676416), clock 30, endpoint 269365520 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨6718955986, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6718955986 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 5833073 (mod 8388608): B = 6719700178 (mod 9663676416), clock 30, endpoint 269395355 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨6719700178, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6719700178 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 5833509 (mod 8388608): B = 6720202450 (mod 9663676416), clock 30, endpoint 29935055 + 43046721 z. -/
def route859 : Chain :=
  ⟨⟨6720202450, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6720202450 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 5833567 (mod 8388608): B = 6720269266 (mod 9663676416), clock 30, endpoint 269418170 + 387420489 z. -/
def route860 : Chain :=
  ⟨⟨6720269266, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6720269266 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 5833583 (mod 8388608): B = 6720287698 (mod 9663676416), clock 30, endpoint 2424770174 + 3486784401 z. -/
def route861 : Chain :=
  ⟨⟨6720287698, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6720287698 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 5834023 (mod 8388608): B = 6720794578 (mod 9663676416), clock 30, endpoint 269439230 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨6720794578, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6720794578 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 5834183 (mod 8388608): B = 6720978898 (mod 9663676416), clock 30, endpoint 269446619 + 387420489 z. -/
def route863 : Chain :=
  ⟨⟨6720978898, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6720978898 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 5834360 (mod 8388608): B = 6721182802 (mod 9663676416), clock 30, endpoint 89818265 + 129140163 z. -/
def route864 : Chain :=
  ⟨⟨6721182802, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721182802 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 5834552 (mod 8388608): B = 6721403986 (mod 9663676416), clock 30, endpoint 808390982 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨6721403986, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721403986 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 5834707 (mod 8388608): B = 6721582546 (mod 9663676416), clock 30, endpoint 269470820 + 387420489 z. -/
def route866 : Chain :=
  ⟨⟨6721582546, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721582546 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 5834775 (mod 8388608): B = 6721660882 (mod 9663676416), clock 30, endpoint 808421879 + 1162261467 z. -/
def route867 : Chain :=
  ⟨⟨6721660882, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721660882 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 5834803 (mod 8388608): B = 6721693138 (mod 9663676416), clock 30, endpoint 7275831824 + 10460353203 z. -/
def route868 : Chain :=
  ⟨⟨6721693138, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721693138 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 5834835 (mod 8388608): B = 6721730002 (mod 9663676416), clock 30, endpoint 269476733 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨6721730002, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721730002 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 5834894 (mod 8388608): B = 6721797970 (mod 9663676416), clock 30, endpoint 808438367 + 1162261467 z. -/
def route870 : Chain :=
  ⟨⟨6721797970, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721797970 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 5834991 (mod 8388608): B = 6721909714 (mod 9663676416), clock 30, endpoint 29942660 + 43046721 z. -/
def route871 : Chain :=
  ⟨⟨6721909714, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721909714 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 5835013 (mod 8388608): B = 6721935058 (mod 9663676416), clock 30, endpoint 89828318 + 129140163 z. -/
def route872 : Chain :=
  ⟨⟨6721935058, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721935058 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 5835046 (mod 8388608): B = 6721973074 (mod 9663676416), clock 30, endpoint 808459427 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨6721973074, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721973074 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 5835054 (mod 8388608): B = 6721982290 (mod 9663676416), clock 30, endpoint 2425381604 + 3486784401 z. -/
def route874 : Chain :=
  ⟨⟨6721982290, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721982290 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 5835198 (mod 8388608): B = 6722148178 (mod 9663676416), clock 30, endpoint 808480487 + 1162261467 z. -/
def route875 : Chain :=
  ⟨⟨6722148178, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6722148178 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 5835353 (mod 8388608): B = 6722326738 (mod 9663676416), clock 30, endpoint 269500655 + 387420489 z. -/
def route876 : Chain :=
  ⟨⟨6722326738, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6722326738 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 5835427 (mod 8388608): B = 6722411986 (mod 9663676416), clock 30, endpoint 269504072 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨6722411986, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6722411986 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 5835695 (mod 8388608): B = 6722720722 (mod 9663676416), clock 30, endpoint 269516450 + 387420489 z. -/
def route878 : Chain :=
  ⟨⟨6722720722, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6722720722 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 5836218 (mod 8388608): B = 6723323218 (mod 9663676416), clock 30, endpoint 2425865429 + 3486784401 z. -/
def route879 : Chain :=
  ⟨⟨6723323218, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6723323218 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 5837448 (mod 8388608): B = 6724740178 (mod 9663676416), clock 30, endpoint 7279130063 + 10460353203 z. -/
def route880 : Chain :=
  ⟨⟨6724740178, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6724740178 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 5837749 (mod 8388608): B = 6725086930 (mod 9663676416), clock 30, endpoint 89870438 + 129140163 z. -/
def route881 : Chain :=
  ⟨⟨6725086930, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6725086930 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 5838291 (mod 8388608): B = 6725711314 (mod 9663676416), clock 30, endpoint 808909031 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨6725711314, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6725711314 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 5838897 (mod 8388608): B = 6726409426 (mod 9663676416), clock 30, endpoint 808992992 + 1162261467 z. -/
def route883 : Chain :=
  ⟨⟨6726409426, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6726409426 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 5838968 (mod 8388608): B = 6726491218 (mod 9663676416), clock 30, endpoint 7281025463 + 10460353203 z. -/
def route884 : Chain :=
  ⟨⟨6726491218, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6726491218 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 5838975 (mod 8388608): B = 6726499282 (mod 9663676416), clock 30, endpoint 809003801 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨6726499282, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6726499282 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 5839946 (mod 8388608): B = 6727617874 (mod 9663676416), clock 30, endpoint 809138333 + 1162261467 z. -/
def route886 : Chain :=
  ⟨⟨6727617874, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6727617874 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 5840136 (mod 8388608): B = 6727836754 (mod 9663676416), clock 30, endpoint 809164658 + 1162261467 z. -/
def route887 : Chain :=
  ⟨⟨6727836754, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6727836754 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 5840782 (mod 8388608): B = 6728580946 (mod 9663676416), clock 30, endpoint 809254163 + 1162261467 z. -/
def route888 : Chain :=
  ⟨⟨6728580946, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6728580946 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 5840851 (mod 8388608): B = 6728660434 (mod 9663676416), clock 30, endpoint 89918192 + 129140163 z. -/
def route889 : Chain :=
  ⟨⟨6728660434, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6728660434 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 5840994 (mod 8388608): B = 6728825170 (mod 9663676416), clock 30, endpoint 809283536 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨6728825170, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6728825170 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 5841147 (mod 8388608): B = 6729001426 (mod 9663676416), clock 30, endpoint 29974250 + 43046721 z. -/
def route891 : Chain :=
  ⟨⟨6729001426, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6729001426 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 5842270 (mod 8388608): B = 6730295122 (mod 9663676416), clock 30, endpoint 269820110 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨6730295122, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6730295122 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 5842308 (mod 8388608): B = 6730338898 (mod 9663676416), clock 30, endpoint 269821865 + 387420489 z. -/
def route893 : Chain :=
  ⟨⟨6730338898, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6730338898 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 5842333 (mod 8388608): B = 6730367698 (mod 9663676416), clock 30, endpoint 89941007 + 129140163 z. -/
def route894 : Chain :=
  ⟨⟨6730367698, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6730367698 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 5842335 (mod 8388608): B = 6730370002 (mod 9663676416), clock 30, endpoint 809469335 + 1162261467 z. -/
def route895 : Chain :=
  ⟨⟨6730370002, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6730370002 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 5842867 (mod 8388608): B = 6730982866 (mod 9663676416), clock 30, endpoint 809543045 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨6730982866, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6730982866 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 5842976 (mod 8388608): B = 6731108434 (mod 9663676416), clock 30, endpoint 809558147 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨6731108434, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6731108434 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 5843057 (mod 8388608): B = 6731201746 (mod 9663676416), clock 30, endpoint 809569370 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨6731201746, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6731201746 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 5843110 (mod 8388608): B = 6731262802 (mod 9663676416), clock 30, endpoint 809576714 + 1162261467 z. -/
def route899 : Chain :=
  ⟨⟨6731262802, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6731262802 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 5843221 (mod 8388608): B = 6731390674 (mod 9663676416), clock 30, endpoint 89954678 + 129140163 z. -/
def route900 : Chain :=
  ⟨⟨6731390674, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6731390674 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 5843399 (mod 8388608): B = 6731595730 (mod 9663676416), clock 30, endpoint 809616755 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨6731595730, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6731595730 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 5843786 (mod 8388608): B = 6732041554 (mod 9663676416), clock 30, endpoint 809670374 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨6732041554, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6732041554 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 5844007 (mod 8388608): B = 6732296146 (mod 9663676416), clock 30, endpoint 809700995 + 1162261467 z. -/
def route903 : Chain :=
  ⟨⟨6732296146, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6732296146 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 5844126 (mod 8388608): B = 6732433234 (mod 9663676416), clock 30, endpoint 89968610 + 129140163 z. -/
def route904 : Chain :=
  ⟨⟨6732433234, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6732433234 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 5844263 (mod 8388608): B = 6732591058 (mod 9663676416), clock 30, endpoint 809736464 + 1162261467 z. -/
def route905 : Chain :=
  ⟨⟨6732591058, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6732591058 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 5844311 (mod 8388608): B = 6732646354 (mod 9663676416), clock 30, endpoint 809743115 + 1162261467 z. -/
def route906 : Chain :=
  ⟨⟨6732646354, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6732646354 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 5844446 (mod 8388608): B = 6732801874 (mod 9663676416), clock 30, endpoint 29991179 + 43046721 z. -/
def route907 : Chain :=
  ⟨⟨6732801874, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6732801874 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 5844603 (mod 8388608): B = 6732982738 (mod 9663676416), clock 30, endpoint 89975954 + 129140163 z. -/
def route908 : Chain :=
  ⟨⟨6732982738, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6732982738 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 5845143 (mod 8388608): B = 6733604818 (mod 9663676416), clock 30, endpoint 269952797 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨6733604818, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6733604818 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 5845464 (mod 8388608): B = 6733974610 (mod 9663676416), clock 30, endpoint 809902865 + 1162261467 z. -/
def route910 : Chain :=
  ⟨⟨6733974610, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6733974610 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 5845599 (mod 8388608): B = 6734130130 (mod 9663676416), clock 30, endpoint 269973857 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨6734130130, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6734130130 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 5845768 (mod 8388608): B = 6734324818 (mod 9663676416), clock 30, endpoint 809944985 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨6734324818, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6734324818 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 5845822 (mod 8388608): B = 6734387026 (mod 9663676416), clock 30, endpoint 89994719 + 129140163 z. -/
def route913 : Chain :=
  ⟨⟨6734387026, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6734387026 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 5846005 (mod 8388608): B = 6734597842 (mod 9663676416), clock 30, endpoint 29999180 + 43046721 z. -/
def route914 : Chain :=
  ⟨⟨6734597842, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6734597842 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 5846072 (mod 8388608): B = 6734675026 (mod 9663676416), clock 30, endpoint 809987105 + 1162261467 z. -/
def route915 : Chain :=
  ⟨⟨6734675026, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6734675026 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 5847444 (mod 8388608): B = 6736255570 (mod 9663676416), clock 30, endpoint 2430531596 + 3486784401 z. -/
def route916 : Chain :=
  ⟨⟨6736255570, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6736255570 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 5847517 (mod 8388608): B = 6736339666 (mod 9663676416), clock 30, endpoint 30006938 + 43046721 z. -/
def route917 : Chain :=
  ⟨⟨6736339666, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6736339666 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 5847589 (mod 8388608): B = 6736422610 (mod 9663676416), clock 30, endpoint 270065765 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨6736422610, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6736422610 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 5847982 (mod 8388608): B = 6736875346 (mod 9663676416), clock 30, endpoint 2430755219 + 3486784401 z. -/
def route919 : Chain :=
  ⟨⟨6736875346, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6736875346 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 5848024 (mod 8388608): B = 6736923730 (mod 9663676416), clock 30, endpoint 2430772679 + 3486784401 z. -/
def route920 : Chain :=
  ⟨⟨6736923730, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6736923730 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 5848907 (mod 8388608): B = 6737940946 (mod 9663676416), clock 30, endpoint 90042212 + 129140163 z. -/
def route921 : Chain :=
  ⟨⟨6737940946, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6737940946 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 5848943 (mod 8388608): B = 6737982418 (mod 9663676416), clock 30, endpoint 270128297 + 387420489 z. -/
def route922 : Chain :=
  ⟨⟨6737982418, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6737982418 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 5849073 (mod 8388608): B = 6738132178 (mod 9663676416), clock 30, endpoint 2431208702 + 3486784401 z. -/
def route923 : Chain :=
  ⟨⟨6738132178, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6738132178 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 5849975 (mod 8388608): B = 6739171282 (mod 9663676416), clock 30, endpoint 90058655 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨6739171282, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6739171282 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 5849983 (mod 8388608): B = 6739180498 (mod 9663676416), clock 30, endpoint 270176330 + 387420489 z. -/
def route925 : Chain :=
  ⟨⟨6739180498, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6739180498 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 5850194 (mod 8388608): B = 6739423570 (mod 9663676416), clock 30, endpoint 810558218 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨6739423570, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6739423570 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 5850247 (mod 8388608): B = 6739484626 (mod 9663676416), clock 30, endpoint 810565562 + 1162261467 z. -/
def route927 : Chain :=
  ⟨⟨6739484626, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6739484626 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 5850615 (mod 8388608): B = 6739908562 (mod 9663676416), clock 30, endpoint 270205517 + 387420489 z. -/
def route928 : Chain :=
  ⟨⟨6739908562, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6739908562 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 5850889 (mod 8388608): B = 6740224210 (mod 9663676416), clock 30, endpoint 270218171 + 387420489 z. -/
def route929 : Chain :=
  ⟨⟨6740224210, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6740224210 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 5851155 (mod 8388608): B = 6740530642 (mod 9663676416), clock 30, endpoint 270230456 + 387420489 z. -/
def route930 : Chain :=
  ⟨⟨6740530642, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6740530642 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 5851186 (mod 8388608): B = 6740566354 (mod 9663676416), clock 30, endpoint 2432086985 + 3486784401 z. -/
def route931 : Chain :=
  ⟨⟨6740566354, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6740566354 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 5851486 (mod 8388608): B = 6740911954 (mod 9663676416), clock 30, endpoint 810737228 + 1162261467 z. -/
def route932 : Chain :=
  ⟨⟨6740911954, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6740911954 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 5851558 (mod 8388608): B = 6740994898 (mod 9663676416), clock 30, endpoint 270249068 + 387420489 z. -/
def route933 : Chain :=
  ⟨⟨6740994898, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6740994898 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 5851801 (mod 8388608): B = 6741274834 (mod 9663676416), clock 30, endpoint 270260291 + 387420489 z. -/
def route934 : Chain :=
  ⟨⟨6741274834, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6741274834 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 5851915 (mod 8388608): B = 6741406162 (mod 9663676416), clock 30, endpoint 270265556 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨6741406162, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6741406162 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 5852027 (mod 8388608): B = 6741535186 (mod 9663676416), clock 30, endpoint 90090245 + 129140163 z. -/
def route936 : Chain :=
  ⟨⟨6741535186, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6741535186 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 5852333 (mod 8388608): B = 6741887698 (mod 9663676416), clock 30, endpoint 270284861 + 387420489 z. -/
def route937 : Chain :=
  ⟨⟨6741887698, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6741887698 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 5852883 (mod 8388608): B = 6742521298 (mod 9663676416), clock 30, endpoint 90103421 + 129140163 z. -/
def route938 : Chain :=
  ⟨⟨6742521298, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6742521298 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 5853061 (mod 8388608): B = 6742726354 (mod 9663676416), clock 30, endpoint 270318485 + 387420489 z. -/
def route939 : Chain :=
  ⟨⟨6742726354, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6742726354 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 5853359 (mod 8388608): B = 6743069650 (mod 9663676416), clock 30, endpoint 270332246 + 387420489 z. -/
def route940 : Chain :=
  ⟨⟨6743069650, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6743069650 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 5853909 (mod 8388608): B = 6743703250 (mod 9663676416), clock 30, endpoint 90119216 + 129140163 z. -/
def route941 : Chain :=
  ⟨⟨6743703250, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6743703250 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 5855902 (mod 8388608): B = 6745999186 (mod 9663676416), clock 30, endpoint 811349075 + 1162261467 z. -/
def route942 : Chain :=
  ⟨⟨6745999186, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6745999186 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 5856035 (mod 8388608): B = 6746152402 (mod 9663676416), clock 30, endpoint 2434102508 + 3486784401 z. -/
def route943 : Chain :=
  ⟨⟨6746152402, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6746152402 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 5856210 (mod 8388608): B = 6746354002 (mod 9663676416), clock 30, endpoint 2434175246 + 3486784401 z. -/
def route944 : Chain :=
  ⟨⟨6746354002, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6746354002 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 5856256 (mod 8388608): B = 6746406994 (mod 9663676416), clock 30, endpoint 811398122 + 1162261467 z. -/
def route945 : Chain :=
  ⟨⟨6746406994, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6746406994 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 5856510 (mod 8388608): B = 6746699602 (mod 9663676416), clock 30, endpoint 7302899837 + 10460353203 z. -/
def route946 : Chain :=
  ⟨⟨6746699602, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6746699602 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 5857094 (mod 8388608): B = 6747372370 (mod 9663676416), clock 30, endpoint 811514234 + 1162261467 z. -/
def route947 : Chain :=
  ⟨⟨6747372370, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6747372370 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 5857189 (mod 8388608): B = 6747481810 (mod 9663676416), clock 30, endpoint 811527392 + 1162261467 z. -/
def route948 : Chain :=
  ⟨⟨6747481810, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6747481810 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 5857334 (mod 8388608): B = 6747648850 (mod 9663676416), clock 30, endpoint 270515828 + 387420489 z. -/
def route949 : Chain :=
  ⟨⟨6747648850, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6747648850 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 5857396 (mod 8388608): B = 6747720274 (mod 9663676416), clock 30, endpoint 811556072 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨6747720274, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6747720274 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 5857542 (mod 8388608): B = 6747888466 (mod 9663676416), clock 30, endpoint 30058382 + 43046721 z. -/
def route951 : Chain :=
  ⟨⟨6747888466, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6747888466 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 5857986 (mod 8388608): B = 6748399954 (mod 9663676416), clock 30, endpoint 2434913453 + 3486784401 z. -/
def route952 : Chain :=
  ⟨⟨6748399954, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6748399954 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 5858102 (mod 8388608): B = 6748533586 (mod 9663676416), clock 30, endpoint 270551297 + 387420489 z. -/
def route953 : Chain :=
  ⟨⟨6748533586, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6748533586 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 5858246 (mod 8388608): B = 6748699474 (mod 9663676416), clock 30, endpoint 270557948 + 387420489 z. -/
def route954 : Chain :=
  ⟨⟨6748699474, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6748699474 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 5858258 (mod 8388608): B = 6748713298 (mod 9663676416), clock 30, endpoint 811675505 + 1162261467 z. -/
def route955 : Chain :=
  ⟨⟨6748713298, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6748713298 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 5858336 (mod 8388608): B = 6748803154 (mod 9663676416), clock 30, endpoint 811686311 + 1162261467 z. -/
def route956 : Chain :=
  ⟨⟨6748803154, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6748803154 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 5858471 (mod 8388608): B = 6748958674 (mod 9663676416), clock 30, endpoint 811705016 + 1162261467 z. -/
def route957 : Chain :=
  ⟨⟨6748958674, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6748958674 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 5858904 (mod 8388608): B = 6749457490 (mod 9663676416), clock 30, endpoint 811765010 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨6749457490, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6749457490 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 5858942 (mod 8388608): B = 6749501266 (mod 9663676416), clock 30, endpoint 811770275 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨6749501266, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6749501266 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 5859077 (mod 8388608): B = 6749656786 (mod 9663676416), clock 30, endpoint 90198776 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨6749656786, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6749656786 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 5859307 (mod 8388608): B = 6749921746 (mod 9663676416), clock 30, endpoint 811820846 + 1162261467 z. -/
def route961 : Chain :=
  ⟨⟨6749921746, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6749921746 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 5859687 (mod 8388608): B = 6750359506 (mod 9663676416), clock 30, endpoint 811873496 + 1162261467 z. -/
def route962 : Chain :=
  ⟨⟨6750359506, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6750359506 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 5859732 (mod 8388608): B = 6750411346 (mod 9663676416), clock 30, endpoint 811879730 + 1162261467 z. -/
def route963 : Chain :=
  ⟨⟨6750411346, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6750411346 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 5860179 (mod 8388608): B = 6750926290 (mod 9663676416), clock 30, endpoint 90215741 + 129140163 z. -/
def route964 : Chain :=
  ⟨⟨6750926290, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6750926290 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 5861008 (mod 8388608): B = 6751881298 (mod 9663676416), clock 30, endpoint 90228503 + 129140163 z. -/
def route965 : Chain :=
  ⟨⟨6751881298, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6751881298 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 5861193 (mod 8388608): B = 6752094418 (mod 9663676416), clock 30, endpoint 270694052 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨6752094418, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6752094418 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 5861236 (mod 8388608): B = 6752143954 (mod 9663676416), clock 30, endpoint 90232013 + 129140163 z. -/
def route967 : Chain :=
  ⟨⟨6752143954, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6752143954 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 5861431 (mod 8388608): B = 6752368594 (mod 9663676416), clock 30, endpoint 270705044 + 387420489 z. -/
def route968 : Chain :=
  ⟨⟨6752368594, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6752368594 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 5861446 (mod 8388608): B = 6752385874 (mod 9663676416), clock 30, endpoint 270705737 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨6752385874, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6752385874 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 5861496 (mod 8388608): B = 6752443474 (mod 9663676416), clock 30, endpoint 812124137 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨6752443474, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6752443474 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 5861714 (mod 8388608): B = 6752694610 (mod 9663676416), clock 30, endpoint 812154341 + 1162261467 z. -/
def route971 : Chain :=
  ⟨⟨6752694610, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6752694610 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 5861795 (mod 8388608): B = 6752787922 (mod 9663676416), clock 30, endpoint 30080207 + 43046721 z. -/
def route972 : Chain :=
  ⟨⟨6752787922, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6752787922 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 5861942 (mod 8388608): B = 6752957266 (mod 9663676416), clock 30, endpoint 812185931 + 1162261467 z. -/
def route973 : Chain :=
  ⟨⟨6752957266, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6752957266 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 5862450 (mod 8388608): B = 6753542482 (mod 9663676416), clock 30, endpoint 2436768947 + 3486784401 z. -/
def route974 : Chain :=
  ⟨⟨6753542482, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6753542482 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 5862659 (mod 8388608): B = 6753783250 (mod 9663676416), clock 30, endpoint 7310567459 + 10460353203 z. -/
def route975 : Chain :=
  ⟨⟨6753783250, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6753783250 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 5863477 (mod 8388608): B = 6754725586 (mod 9663676416), clock 30, endpoint 30088838 + 43046721 z. -/
def route976 : Chain :=
  ⟨⟨6754725586, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6754725586 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 5863478 (mod 8388608): B = 6754726738 (mod 9663676416), clock 30, endpoint 90266528 + 129140163 z. -/
def route977 : Chain :=
  ⟨⟨6754726738, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6754726738 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 5864433 (mod 8388608): B = 6755826898 (mod 9663676416), clock 30, endpoint 270843689 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨6755826898, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6755826898 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 5864447 (mod 8388608): B = 6755843026 (mod 9663676416), clock 30, endpoint 270844337 + 387420489 z. -/
def route979 : Chain :=
  ⟨⟨6755843026, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6755843026 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 5864775 (mod 8388608): B = 6756220882 (mod 9663676416), clock 30, endpoint 270859484 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨6756220882, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6756220882 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 5864998 (mod 8388608): B = 6756477778 (mod 9663676416), clock 30, endpoint 90289928 + 129140163 z. -/
def route981 : Chain :=
  ⟨⟨6756477778, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6756477778 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 5865055 (mod 8388608): B = 6756543442 (mod 9663676416), clock 30, endpoint 7313555198 + 10460353203 z. -/
def route982 : Chain :=
  ⟨⟨6756543442, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6756543442 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 5865421 (mod 8388608): B = 6756965074 (mod 9663676416), clock 30, endpoint 270889319 + 387420489 z. -/
def route983 : Chain :=
  ⟨⟨6756965074, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6756965074 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 5865687 (mod 8388608): B = 6757271506 (mod 9663676416), clock 30, endpoint 270901604 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨6757271506, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6757271506 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 5865809 (mod 8388608): B = 6757412050 (mod 9663676416), clock 30, endpoint 270907238 + 387420489 z. -/
def route985 : Chain :=
  ⟨⟨6757412050, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6757412050 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 5865879 (mod 8388608): B = 6757492690 (mod 9663676416), clock 30, endpoint 812731412 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨6757492690, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6757492690 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 5866026 (mod 8388608): B = 6757662034 (mod 9663676416), clock 30, endpoint 812751779 + 1162261467 z. -/
def route987 : Chain :=
  ⟨⟨6757662034, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6757662034 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 5866199 (mod 8388608): B = 6757861330 (mod 9663676416), clock 30, endpoint 30102806 + 43046721 z. -/
def route988 : Chain :=
  ⟨⟨6757861330, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6757861330 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 5866282 (mod 8388608): B = 6757956946 (mod 9663676416), clock 30, endpoint 812787248 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨6757956946, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6757956946 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 5866482 (mod 8388608): B = 6758187346 (mod 9663676416), clock 30, endpoint 812814959 + 1162261467 z. -/
def route990 : Chain :=
  ⟨⟨6758187346, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6758187346 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 5866835 (mod 8388608): B = 6758594002 (mod 9663676416), clock 30, endpoint 270954623 + 387420489 z. -/
def route991 : Chain :=
  ⟨⟨6758594002, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6758594002 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 5866949 (mod 8388608): B = 6758725330 (mod 9663676416), clock 30, endpoint 270959888 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨6758725330, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6758725330 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 5867118 (mod 8388608): B = 6758920018 (mod 9663676416), clock 30, endpoint 812903078 + 1162261467 z. -/
def route993 : Chain :=
  ⟨⟨6758920018, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6758920018 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 5867367 (mod 8388608): B = 6759206866 (mod 9663676416), clock 30, endpoint 270979193 + 387420489 z. -/
def route994 : Chain :=
  ⟨⟨6759206866, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6759206866 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 5867671 (mod 8388608): B = 6759557074 (mod 9663676416), clock 30, endpoint 270993233 + 387420489 z. -/
def route995 : Chain :=
  ⟨⟨6759557074, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6759557074 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 5868051 (mod 8388608): B = 6759994834 (mod 9663676416), clock 30, endpoint 271010783 + 387420489 z. -/
def route996 : Chain :=
  ⟨⟨6759994834, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6759994834 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 5868981 (mod 8388608): B = 6761066194 (mod 9663676416), clock 30, endpoint 90351245 + 129140163 z. -/
def route997 : Chain :=
  ⟨⟨6761066194, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6761066194 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 5869214 (mod 8388608): B = 6761334610 (mod 9663676416), clock 30, endpoint 271064495 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨6761334610, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6761334610 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 5869454 (mod 8388608): B = 6761611090 (mod 9663676416), clock 30, endpoint 7319040626 + 10460353203 z. -/
def route999 : Chain :=
  ⟨⟨6761611090, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6761611090 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 5869991 (mod 8388608): B = 6762229714 (mod 9663676416), clock 30, endpoint 813301139 + 1162261467 z. -/
def route1000 : Chain :=
  ⟨⟨6762229714, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6762229714 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 5870179 (mod 8388608): B = 6762446290 (mod 9663676416), clock 30, endpoint 271109063 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨6762446290, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6762446290 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 5870235 (mod 8388608): B = 6762510802 (mod 9663676416), clock 30, endpoint 90370550 + 129140163 z. -/
def route1002 : Chain :=
  ⟨⟨6762510802, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6762510802 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 5870447 (mod 8388608): B = 6762755026 (mod 9663676416), clock 30, endpoint 813364319 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨6762755026, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6762755026 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 5870658 (mod 8388608): B = 6762998098 (mod 9663676416), clock 30, endpoint 271131185 + 387420489 z. -/
def route1004 : Chain :=
  ⟨⟨6762998098, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6762998098 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 5871506 (mod 8388608): B = 6763974994 (mod 9663676416), clock 30, endpoint 813511046 + 1162261467 z. -/
def route1005 : Chain :=
  ⟨⟨6763974994, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6763974994 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 5871550 (mod 8388608): B = 6764025682 (mod 9663676416), clock 30, endpoint 30130265 + 43046721 z. -/
def route1006 : Chain :=
  ⟨⟨6764025682, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6764025682 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 5871685 (mod 8388608): B = 6764181202 (mod 9663676416), clock 30, endpoint 30130958 + 43046721 z. -/
def route1007 : Chain :=
  ⟨⟨6764181202, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6764181202 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 5871813 (mod 8388608): B = 6764328658 (mod 9663676416), clock 30, endpoint 30131615 + 43046721 z. -/
def route1008 : Chain :=
  ⟨⟨6764328658, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6764328658 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 5871843 (mod 8388608): B = 6764363218 (mod 9663676416), clock 30, endpoint 271185914 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨6764363218, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6764363218 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 5872023 (mod 8388608): B = 6764570578 (mod 9663676416), clock 30, endpoint 7322244095 + 10460353203 z. -/
def route1010 : Chain :=
  ⟨⟨6764570578, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6764570578 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 5872059 (mod 8388608): B = 6764612050 (mod 9663676416), clock 30, endpoint 90398630 + 129140163 z. -/
def route1011 : Chain :=
  ⟨⟨6764612050, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6764612050 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 5872218 (mod 8388608): B = 6764795218 (mod 9663676416), clock 30, endpoint 813609695 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨6764795218, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6764795218 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 5872591 (mod 8388608): B = 6765224914 (mod 9663676416), clock 30, endpoint 90406820 + 129140163 z. -/
def route1013 : Chain :=
  ⟨⟨6765224914, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6765224914 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 5872650 (mod 8388608): B = 6765292882 (mod 9663676416), clock 30, endpoint 2441008649 + 3486784401 z. -/
def route1014 : Chain :=
  ⟨⟨6765292882, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6765292882 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 5872743 (mod 8388608): B = 6765400018 (mod 9663676416), clock 30, endpoint 90409160 + 129140163 z. -/
def route1015 : Chain :=
  ⟨⟨6765400018, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6765400018 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 5872946 (mod 8388608): B = 6765633874 (mod 9663676416), clock 30, endpoint 271236854 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨6765633874, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6765633874 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 5873000 (mod 8388608): B = 6765696082 (mod 9663676416), clock 30, endpoint 813718043 + 1162261467 z. -/
def route1017 : Chain :=
  ⟨⟨6765696082, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6765696082 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 5873166 (mod 8388608): B = 6765887314 (mod 9663676416), clock 30, endpoint 271247015 + 387420489 z. -/
def route1018 : Chain :=
  ⟨⟨6765887314, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6765887314 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 5873406 (mod 8388608): B = 6766163794 (mod 9663676416), clock 30, endpoint 813774296 + 1162261467 z. -/
def route1019 : Chain :=
  ⟨⟨6766163794, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6766163794 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 5873728 (mod 8388608): B = 6766534738 (mod 9663676416), clock 30, endpoint 813818909 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨6766534738, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6766534738 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 5873769 (mod 8388608): B = 6766581970 (mod 9663676416), clock 30, endpoint 90424955 + 129140163 z. -/
def route1021 : Chain :=
  ⟨⟨6766581970, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6766581970 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 5873934 (mod 8388608): B = 6766772050 (mod 9663676416), clock 30, endpoint 271282484 + 387420489 z. -/
def route1022 : Chain :=
  ⟨⟨6766772050, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6766772050 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 5873976 (mod 8388608): B = 6766820434 (mod 9663676416), clock 30, endpoint 813853271 + 1162261467 z. -/
def route1023 : Chain :=
  ⟨⟨6766820434, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6766820434 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 5874078 (mod 8388608): B = 6766937938 (mod 9663676416), clock 30, endpoint 271289135 + 387420489 z. -/
def route1024 : Chain :=
  ⟨⟨6766937938, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6766937938 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 5874314 (mod 8388608): B = 6767209810 (mod 9663676416), clock 30, endpoint 271300034 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨6767209810, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6767209810 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 5874407 (mod 8388608): B = 6767316946 (mod 9663676416), clock 30, endpoint 30144926 + 43046721 z. -/
def route1026 : Chain :=
  ⟨⟨6767316946, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6767316946 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 5874470 (mod 8388608): B = 6767389522 (mod 9663676416), clock 30, endpoint 813921716 + 1162261467 z. -/
def route1027 : Chain :=
  ⟨⟨6767389522, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6767389522 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 5875270 (mod 8388608): B = 6768311122 (mod 9663676416), clock 30, endpoint 271344188 + 387420489 z. -/
def route1028 : Chain :=
  ⟨⟨6768311122, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6768311122 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 5875479 (mod 8388608): B = 6768551890 (mod 9663676416), clock 30, endpoint 90451280 + 129140163 z. -/
def route1029 : Chain :=
  ⟨⟨6768551890, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6768551890 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 5875519 (mod 8388608): B = 6768597970 (mod 9663676416), clock 30, endpoint 814067057 + 1162261467 z. -/
def route1030 : Chain :=
  ⟨⟨6768597970, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6768597970 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 5875671 (mod 8388608): B = 6768773074 (mod 9663676416), clock 30, endpoint 814088117 + 1162261467 z. -/
def route1031 : Chain :=
  ⟨⟨6768773074, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6768773074 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 5876231 (mod 8388608): B = 6769418194 (mod 9663676416), clock 30, endpoint 814165706 + 1162261467 z. -/
def route1032 : Chain :=
  ⟨⟨6769418194, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6769418194 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 5877039 (mod 8388608): B = 6770349010 (mod 9663676416), clock 30, endpoint 814277657 + 1162261467 z. -/
def route1033 : Chain :=
  ⟨⟨6770349010, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6770349010 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 5877219 (mod 8388608): B = 6770556370 (mod 9663676416), clock 30, endpoint 10053119 + 14348907 z. -/
def route1034 : Chain :=
  ⟨⟨6770556370, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6770556370 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 5877514 (mod 8388608): B = 6770896210 (mod 9663676416), clock 30, endpoint 90482609 + 129140163 z. -/
def route1035 : Chain :=
  ⟨⟨6770896210, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6770896210 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 5877546 (mod 8388608): B = 6770933074 (mod 9663676416), clock 30, endpoint 814347902 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨6770933074, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6770933074 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 5877774 (mod 8388608): B = 6771195730 (mod 9663676416), clock 30, endpoint 814379492 + 1162261467 z. -/
def route1037 : Chain :=
  ⟨⟨6771195730, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6771195730 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 5877986 (mod 8388608): B = 6771439954 (mod 9663676416), clock 30, endpoint 814408865 + 1162261467 z. -/
def route1038 : Chain :=
  ⟨⟨6771439954, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6771439954 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 5878510 (mod 8388608): B = 6772043602 (mod 9663676416), clock 30, endpoint 2443444400 + 3486784401 z. -/
def route1039 : Chain :=
  ⟨⟨6772043602, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6772043602 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 5878512 (mod 8388608): B = 6772045906 (mod 9663676416), clock 30, endpoint 90497972 + 129140163 z. -/
def route1040 : Chain :=
  ⟨⟨6772045906, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6772045906 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 5878738 (mod 8388608): B = 6772306258 (mod 9663676416), clock 30, endpoint 2443539170 + 3486784401 z. -/
def route1041 : Chain :=
  ⟨⟨6772306258, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6772306258 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 5878904 (mod 8388608): B = 6772497490 (mod 9663676416), clock 30, endpoint 271512020 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨6772497490, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6772497490 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 5879011 (mod 8388608): B = 6772620754 (mod 9663676416), clock 30, endpoint 2443652651 + 3486784401 z. -/
def route1043 : Chain :=
  ⟨⟨6772620754, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6772620754 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 5879029 (mod 8388608): B = 6772641490 (mod 9663676416), clock 30, endpoint 10056215 + 14348907 z. -/
def route1044 : Chain :=
  ⟨⟨6772641490, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6772641490 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 5879310 (mod 8388608): B = 6772965202 (mod 9663676416), clock 30, endpoint 90510257 + 129140163 z. -/
def route1045 : Chain :=
  ⟨⟨6772965202, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6772965202 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 5879412 (mod 8388608): B = 6773082706 (mod 9663676416), clock 30, endpoint 2443819322 + 3486784401 z. -/
def route1046 : Chain :=
  ⟨⟨6773082706, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773082706 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 5879414 (mod 8388608): B = 6773085010 (mod 9663676416), clock 30, endpoint 271535573 + 387420489 z. -/
def route1047 : Chain :=
  ⟨⟨6773085010, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773085010 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 5879422 (mod 8388608): B = 6773094226 (mod 9663676416), clock 30, endpoint 2443823480 + 3486784401 z. -/
def route1048 : Chain :=
  ⟨⟨6773094226, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773094226 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 5879429 (mod 8388608): B = 6773102290 (mod 9663676416), clock 30, endpoint 271536266 + 387420489 z. -/
def route1049 : Chain :=
  ⟨⟨6773102290, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773102290 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 5879462 (mod 8388608): B = 6773140306 (mod 9663676416), clock 30, endpoint 90512597 + 129140163 z. -/
def route1050 : Chain :=
  ⟨⟨6773140306, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773140306 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 5879640 (mod 8388608): B = 6773345362 (mod 9663676416), clock 30, endpoint 2443914092 + 3486784401 z. -/
def route1051 : Chain :=
  ⟨⟨6773345362, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773345362 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 5879999 (mod 8388608): B = 6773758930 (mod 9663676416), clock 30, endpoint 271562591 + 387420489 z. -/
def route1052 : Chain :=
  ⟨⟨6773758930, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773758930 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 5880030 (mod 8388608): B = 6773794642 (mod 9663676416), clock 30, endpoint 2444076200 + 3486784401 z. -/
def route1053 : Chain :=
  ⟨⟨6773794642, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773794642 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 5880070 (mod 8388608): B = 6773840722 (mod 9663676416), clock 30, endpoint 90521957 + 129140163 z. -/
def route1054 : Chain :=
  ⟨⟨6773840722, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773840722 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 5880115 (mod 8388608): B = 6773892562 (mod 9663676416), clock 30, endpoint 814703843 + 1162261467 z. -/
def route1055 : Chain :=
  ⟨⟨6773892562, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773892562 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 5880614 (mod 8388608): B = 6774467410 (mod 9663676416), clock 30, endpoint 271590995 + 387420489 z. -/
def route1056 : Chain :=
  ⟨⟨6774467410, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6774467410 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 5880771 (mod 8388608): B = 6774648274 (mod 9663676416), clock 30, endpoint 7333152608 + 10460353203 z. -/
def route1057 : Chain :=
  ⟨⟨6774648274, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6774648274 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 5881151 (mod 8388608): B = 6775086034 (mod 9663676416), clock 30, endpoint 814847384 + 1162261467 z. -/
def route1058 : Chain :=
  ⟨⟨6775086034, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6775086034 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 5881177 (mod 8388608): B = 6775115986 (mod 9663676416), clock 30, endpoint 271616996 + 387420489 z. -/
def route1059 : Chain :=
  ⟨⟨6775115986, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6775115986 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 5881253 (mod 8388608): B = 6775203538 (mod 9663676416), clock 30, endpoint 271620506 + 387420489 z. -/
def route1060 : Chain :=
  ⟨⟨6775203538, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6775203538 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 5881907 (mod 8388608): B = 6775956946 (mod 9663676416), clock 30, endpoint 271650710 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨6775956946, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6775956946 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 5881983 (mod 8388608): B = 6776044498 (mod 9663676416), clock 30, endpoint 271654220 + 387420489 z. -/
def route1062 : Chain :=
  ⟨⟨6776044498, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6776044498 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 5882021 (mod 8388608): B = 6776088274 (mod 9663676416), clock 30, endpoint 271655975 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨6776088274, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6776088274 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 5882314 (mod 8388608): B = 6776425810 (mod 9663676416), clock 30, endpoint 815008520 + 1162261467 z. -/
def route1064 : Chain :=
  ⟨⟨6776425810, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6776425810 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 5882462 (mod 8388608): B = 6776596306 (mod 9663676416), clock 30, endpoint 7335261227 + 10460353203 z. -/
def route1065 : Chain :=
  ⟨⟨6776596306, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6776596306 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 5882608 (mod 8388608): B = 6776764498 (mod 9663676416), clock 30, endpoint 30187010 + 43046721 z. -/
def route1066 : Chain :=
  ⟨⟨6776764498, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6776764498 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 5883647 (mod 8388608): B = 6777961426 (mod 9663676416), clock 30, endpoint 271731071 + 387420489 z. -/
def route1067 : Chain :=
  ⟨⟨6777961426, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6777961426 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 5883891 (mod 8388608): B = 6778242514 (mod 9663676416), clock 30, endpoint 90580781 + 129140163 z. -/
def route1068 : Chain :=
  ⟨⟨6778242514, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6778242514 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 5883959 (mod 8388608): B = 6778320850 (mod 9663676416), clock 30, endpoint 271745480 + 387420489 z. -/
def route1069 : Chain :=
  ⟨⟨6778320850, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6778320850 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 5884308 (mod 8388608): B = 6778722898 (mod 9663676416), clock 30, endpoint 815284793 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨6778722898, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6778722898 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 5884318 (mod 8388608): B = 6778734418 (mod 9663676416), clock 30, endpoint 815286179 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨6778734418, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6778734418 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 5884761 (mod 8388608): B = 6779244754 (mod 9663676416), clock 30, endpoint 815347559 + 1162261467 z. -/
def route1072 : Chain :=
  ⟨⟨6779244754, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6779244754 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 5885787 (mod 8388608): B = 6780426706 (mod 9663676416), clock 30, endpoint 815489714 + 1162261467 z. -/
def route1073 : Chain :=
  ⟨⟨6780426706, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6780426706 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 5885806 (mod 8388608): B = 6780448594 (mod 9663676416), clock 30, endpoint 271830782 + 387420489 z. -/
def route1074 : Chain :=
  ⟨⟨6780448594, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6780448594 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 5885905 (mod 8388608): B = 6780562642 (mod 9663676416), clock 30, endpoint 271835354 + 387420489 z. -/
def route1075 : Chain :=
  ⟨⟨6780562642, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6780562642 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 5885937 (mod 8388608): B = 6780599506 (mod 9663676416), clock 30, endpoint 815510495 + 1162261467 z. -/
def route1076 : Chain :=
  ⟨⟨6780599506, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6780599506 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 5885973 (mod 8388608): B = 6780640978 (mod 9663676416), clock 30, endpoint 271838495 + 387420489 z. -/
def route1077 : Chain :=
  ⟨⟨6780640978, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6780640978 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 5886099 (mod 8388608): B = 6780786130 (mod 9663676416), clock 30, endpoint 815532941 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨6780786130, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6780786130 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 5886865 (mod 8388608): B = 6781668562 (mod 9663676416), clock 30, endpoint 90626564 + 129140163 z. -/
def route1079 : Chain :=
  ⟨⟨6781668562, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6781668562 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 5887169 (mod 8388608): B = 6782018770 (mod 9663676416), clock 30, endpoint 90631244 + 129140163 z. -/
def route1080 : Chain :=
  ⟨⟨6782018770, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6782018770 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 5887858 (mod 8388608): B = 6782812498 (mod 9663676416), clock 30, endpoint 271925552 + 387420489 z. -/
def route1081 : Chain :=
  ⟨⟨6782812498, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6782812498 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 5888233 (mod 8388608): B = 6783244498 (mod 9663676416), clock 30, endpoint 90647624 + 129140163 z. -/
def route1082 : Chain :=
  ⟨⟨6783244498, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6783244498 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 5888338 (mod 8388608): B = 6783365458 (mod 9663676416), clock 30, endpoint 815843159 + 1162261467 z. -/
def route1083 : Chain :=
  ⟨⟨6783365458, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6783365458 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 5888347 (mod 8388608): B = 6783375826 (mod 9663676416), clock 30, endpoint 90649379 + 129140163 z. -/
def route1084 : Chain :=
  ⟨⟨6783375826, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6783375826 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 5888402 (mod 8388608): B = 6783439186 (mod 9663676416), clock 30, endpoint 815852027 + 1162261467 z. -/
def route1085 : Chain :=
  ⟨⟨6783439186, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6783439186 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 5888511 (mod 8388608): B = 6783564754 (mod 9663676416), clock 30, endpoint 815867129 + 1162261467 z. -/
def route1086 : Chain :=
  ⟨⟨6783564754, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6783564754 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 5888542 (mod 8388608): B = 6783600466 (mod 9663676416), clock 30, endpoint 271957142 + 387420489 z. -/
def route1087 : Chain :=
  ⟨⟨6783600466, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6783600466 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 5888832 (mod 8388608): B = 6783934546 (mod 9663676416), clock 30, endpoint 815911604 + 1162261467 z. -/
def route1088 : Chain :=
  ⟨⟨6783934546, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6783934546 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 5889000 (mod 8388608): B = 6784128082 (mod 9663676416), clock 30, endpoint 90659432 + 129140163 z. -/
def route1089 : Chain :=
  ⟨⟨6784128082, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6784128082 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 5889177 (mod 8388608): B = 6784331986 (mod 9663676416), clock 30, endpoint 815959406 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨6784331986, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6784331986 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 5889349 (mod 8388608): B = 6784530130 (mod 9663676416), clock 30, endpoint 90664805 + 129140163 z. -/
def route1091 : Chain :=
  ⟨⟨6784530130, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6784530130 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 5889690 (mod 8388608): B = 6784922962 (mod 9663676416), clock 30, endpoint 272010161 + 387420489 z. -/
def route1092 : Chain :=
  ⟨⟨6784922962, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6784922962 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 5889715 (mod 8388608): B = 6784951762 (mod 9663676416), clock 30, endpoint 90670439 + 129140163 z. -/
def route1093 : Chain :=
  ⟨⟨6784951762, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6784951762 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 5889766 (mod 8388608): B = 6785010514 (mod 9663676416), clock 30, endpoint 272013671 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨6785010514, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6785010514 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 5889791 (mod 8388608): B = 6785039314 (mod 9663676416), clock 30, endpoint 90671609 + 129140163 z. -/
def route1095 : Chain :=
  ⟨⟨6785039314, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6785039314 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 5889808 (mod 8388608): B = 6785058898 (mod 9663676416), clock 30, endpoint 816046832 + 1162261467 z. -/
def route1096 : Chain :=
  ⟨⟨6785058898, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6785058898 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 5889960 (mod 8388608): B = 6785234002 (mod 9663676416), clock 30, endpoint 816067892 + 1162261467 z. -/
def route1097 : Chain :=
  ⟨⟨6785234002, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6785234002 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 5890158 (mod 8388608): B = 6785462098 (mod 9663676416), clock 30, endpoint 7344857918 + 10460353203 z. -/
def route1098 : Chain :=
  ⟨⟨6785462098, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6785462098 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 5890264 (mod 8388608): B = 6785584210 (mod 9663676416), clock 30, endpoint 2448330032 + 3486784401 z. -/
def route1099 : Chain :=
  ⟨⟨6785584210, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6785584210 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 5890386 (mod 8388608): B = 6785724754 (mod 9663676416), clock 30, endpoint 7345142228 + 10460353203 z. -/
def route1100 : Chain :=
  ⟨⟨6785724754, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6785724754 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 5890515 (mod 8388608): B = 6785873362 (mod 9663676416), clock 30, endpoint 816144788 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨6785873362, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6785873362 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 5891434 (mod 8388608): B = 6786932050 (mod 9663676416), clock 30, endpoint 816272117 + 1162261467 z. -/
def route1102 : Chain :=
  ⟨⟨6786932050, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6786932050 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 5891460 (mod 8388608): B = 6786962002 (mod 9663676416), clock 30, endpoint 816275720 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨6786962002, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6786962002 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 5891704 (mod 8388608): B = 6787243090 (mod 9663676416), clock 30, endpoint 272103176 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨6787243090, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6787243090 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 5891757 (mod 8388608): B = 6787304146 (mod 9663676416), clock 30, endpoint 90701876 + 129140163 z. -/
def route1105 : Chain :=
  ⟨⟨6787304146, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6787304146 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 5892063 (mod 8388608): B = 6787656658 (mod 9663676416), clock 30, endpoint 816359267 + 1162261467 z. -/
def route1106 : Chain :=
  ⟨⟨6787656658, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6787656658 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 5892399 (mod 8388608): B = 6788043730 (mod 9663676416), clock 30, endpoint 816405824 + 1162261467 z. -/
def route1107 : Chain :=
  ⟨⟨6788043730, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6788043730 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 5892990 (mod 8388608): B = 6788724562 (mod 9663676416), clock 30, endpoint 90720857 + 129140163 z. -/
def route1108 : Chain :=
  ⟨⟨6788724562, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6788724562 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 5893074 (mod 8388608): B = 6788821330 (mod 9663676416), clock 30, endpoint 816499343 + 1162261467 z. -/
def route1109 : Chain :=
  ⟨⟨6788821330, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6788821330 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 5893568 (mod 8388608): B = 6789390418 (mod 9663676416), clock 30, endpoint 816567788 + 1162261467 z. -/
def route1110 : Chain :=
  ⟨⟨6789390418, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6789390418 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 5893590 (mod 8388608): B = 6789415762 (mod 9663676416), clock 30, endpoint 816570836 + 1162261467 z. -/
def route1111 : Chain :=
  ⟨⟨6789415762, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6789415762 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 5893682 (mod 8388608): B = 6789521746 (mod 9663676416), clock 30, endpoint 816583583 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨6789521746, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6789521746 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 5893720 (mod 8388608): B = 6789565522 (mod 9663676416), clock 30, endpoint 816588848 + 1162261467 z. -/
def route1113 : Chain :=
  ⟨⟨6789565522, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6789565522 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 5893774 (mod 8388608): B = 6789627730 (mod 9663676416), clock 30, endpoint 90732926 + 129140163 z. -/
def route1114 : Chain :=
  ⟨⟨6789627730, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6789627730 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 5893779 (mod 8388608): B = 6789633490 (mod 9663676416), clock 30, endpoint 272199008 + 387420489 z. -/
def route1115 : Chain :=
  ⟨⟨6789633490, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6789633490 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 5893930 (mod 8388608): B = 6789807442 (mod 9663676416), clock 30, endpoint 2449853831 + 3486784401 z. -/
def route1116 : Chain :=
  ⟨⟨6789807442, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6789807442 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 5894674 (mod 8388608): B = 6790664530 (mod 9663676416), clock 30, endpoint 2450163080 + 3486784401 z. -/
def route1117 : Chain :=
  ⟨⟨6790664530, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6790664530 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 5894798 (mod 8388608): B = 6790807378 (mod 9663676416), clock 30, endpoint 2450214623 + 3486784401 z. -/
def route1118 : Chain :=
  ⟨⟨6790807378, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6790807378 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 5894964 (mod 8388608): B = 6790998610 (mod 9663676416), clock 30, endpoint 272253737 + 387420489 z. -/
def route1119 : Chain :=
  ⟨⟨6790998610, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6790998610 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 5895188 (mod 8388608): B = 6791256658 (mod 9663676416), clock 30, endpoint 2450376728 + 3486784401 z. -/
def route1120 : Chain :=
  ⟨⟨6791256658, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6791256658 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 5895294 (mod 8388608): B = 6791378770 (mod 9663676416), clock 30, endpoint 90756326 + 129140163 z. -/
def route1121 : Chain :=
  ⟨⟨6791378770, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6791378770 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 5895469 (mod 8388608): B = 6791580370 (mod 9663676416), clock 30, endpoint 30253007 + 43046721 z. -/
def route1122 : Chain :=
  ⟨⟨6791580370, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6791580370 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 5896837 (mod 8388608): B = 6793156306 (mod 9663676416), clock 30, endpoint 30260027 + 43046721 z. -/
def route1123 : Chain :=
  ⟨⟨6793156306, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6793156306 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 5897214 (mod 8388608): B = 6793590610 (mod 9663676416), clock 30, endpoint 2451218849 + 3486784401 z. -/
def route1124 : Chain :=
  ⟨⟨6793590610, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6793590610 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 5897635 (mod 8388608): B = 6794075602 (mod 9663676416), clock 30, endpoint 30264122 + 43046721 z. -/
def route1125 : Chain :=
  ⟨⟨6794075602, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6794075602 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 5898142 (mod 8388608): B = 6794659666 (mod 9663676416), clock 30, endpoint 2451604583 + 3486784401 z. -/
def route1126 : Chain :=
  ⟨⟨6794659666, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6794659666 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 5898195 (mod 8388608): B = 6794720722 (mod 9663676416), clock 30, endpoint 272402957 + 387420489 z. -/
def route1127 : Chain :=
  ⟨⟨6794720722, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6794720722 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 5898222 (mod 8388608): B = 6794751826 (mod 9663676416), clock 30, endpoint 817212611 + 1162261467 z. -/
def route1128 : Chain :=
  ⟨⟨6794751826, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6794751826 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 5898488 (mod 8388608): B = 6795058258 (mod 9663676416), clock 30, endpoint 817249466 + 1162261467 z. -/
def route1129 : Chain :=
  ⟨⟨6795058258, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6795058258 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 5898803 (mod 8388608): B = 6795421138 (mod 9663676416), clock 30, endpoint 272431037 + 387420489 z. -/
def route1130 : Chain :=
  ⟨⟨6795421138, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6795421138 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 5898841 (mod 8388608): B = 6795464914 (mod 9663676416), clock 30, endpoint 272432792 + 387420489 z. -/
def route1131 : Chain :=
  ⟨⟨6795464914, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6795464914 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 5898910 (mod 8388608): B = 6795544402 (mod 9663676416), clock 30, endpoint 2451923804 + 3486784401 z. -/
def route1132 : Chain :=
  ⟨⟨6795544402, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6795544402 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 5899694 (mod 8388608): B = 6796447570 (mod 9663676416), clock 30, endpoint 817416560 + 1162261467 z. -/
def route1133 : Chain :=
  ⟨⟨6796447570, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6796447570 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 5900088 (mod 8388608): B = 6796901458 (mod 9663676416), clock 30, endpoint 2452413449 + 3486784401 z. -/
def route1134 : Chain :=
  ⟨⟨6796901458, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6796901458 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 5900352 (mod 8388608): B = 6797205586 (mod 9663676416), clock 30, endpoint 817507727 + 1162261467 z. -/
def route1135 : Chain :=
  ⟨⟨6797205586, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6797205586 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 5900371 (mod 8388608): B = 6797227474 (mod 9663676416), clock 30, endpoint 30278162 + 43046721 z. -/
def route1136 : Chain :=
  ⟨⟨6797227474, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6797227474 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 5900855 (mod 8388608): B = 6797785042 (mod 9663676416), clock 30, endpoint 272525807 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨6797785042, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6797785042 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 5901075 (mod 8388608): B = 6798038482 (mod 9663676416), clock 30, endpoint 272535968 + 387420489 z. -/
def route1138 : Chain :=
  ⟨⟨6798038482, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6798038482 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 5901726 (mod 8388608): B = 6798788434 (mod 9663676416), clock 30, endpoint 7359282884 + 10460353203 z. -/
def route1139 : Chain :=
  ⟨⟨6798788434, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6798788434 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 5901851 (mod 8388608): B = 6798932434 (mod 9663676416), clock 30, endpoint 272571806 + 387420489 z. -/
def route1140 : Chain :=
  ⟨⟨6798932434, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6798932434 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 5902445 (mod 8388608): B = 6799616722 (mod 9663676416), clock 30, endpoint 90866414 + 129140163 z. -/
def route1141 : Chain :=
  ⟨⟨6799616722, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6799616722 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 5903153 (mod 8388608): B = 6800432338 (mod 9663676416), clock 30, endpoint 90877313 + 129140163 z. -/
def route1142 : Chain :=
  ⟨⟨6800432338, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6800432338 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 5903381 (mod 8388608): B = 6800694994 (mod 9663676416), clock 30, endpoint 90880823 + 129140163 z. -/
def route1143 : Chain :=
  ⟨⟨6800694994, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6800694994 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 5903896 (mod 8388608): B = 6801288274 (mod 9663676416), clock 30, endpoint 2453996270 + 3486784401 z. -/
def route1144 : Chain :=
  ⟨⟨6801288274, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6801288274 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 5904488 (mod 8388608): B = 6801970258 (mod 9663676416), clock 30, endpoint 272693594 + 387420489 z. -/
def route1145 : Chain :=
  ⟨⟨6801970258, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6801970258 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 5904618 (mod 8388608): B = 6802120018 (mod 9663676416), clock 30, endpoint 2454296375 + 3486784401 z. -/
def route1146 : Chain :=
  ⟨⟨6802120018, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802120018 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 5904728 (mod 8388608): B = 6802246738 (mod 9663676416), clock 30, endpoint 818114033 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨6802246738, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802246738 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 5904830 (mod 8388608): B = 6802364242 (mod 9663676416), clock 30, endpoint 272709389 + 387420489 z. -/
def route1148 : Chain :=
  ⟨⟨6802364242, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802364242 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 5904924 (mod 8388608): B = 6802472530 (mod 9663676416), clock 30, endpoint 30301526 + 43046721 z. -/
def route1149 : Chain :=
  ⟨⟨6802472530, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802472530 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 5904944 (mod 8388608): B = 6802495570 (mod 9663676416), clock 30, endpoint 272714654 + 387420489 z. -/
def route1150 : Chain :=
  ⟨⟨6802495570, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802495570 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 5904952 (mod 8388608): B = 6802504786 (mod 9663676416), clock 30, endpoint 272715023 + 387420489 z. -/
def route1151 : Chain :=
  ⟨⟨6802504786, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802504786 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 5905032 (mod 8388608): B = 6802596946 (mod 9663676416), clock 30, endpoint 818156153 + 1162261467 z. -/
def route1152 : Chain :=
  ⟨⟨6802596946, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802596946 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 5905218 (mod 8388608): B = 6802811218 (mod 9663676416), clock 30, endpoint 272727308 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨6802811218, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802811218 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 5905234 (mod 8388608): B = 6802829650 (mod 9663676416), clock 30, endpoint 818184140 + 1162261467 z. -/
def route1154 : Chain :=
  ⟨⟨6802829650, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802829650 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 5905406 (mod 8388608): B = 6803027794 (mod 9663676416), clock 30, endpoint 2454623912 + 3486784401 z. -/
def route1155 : Chain :=
  ⟨⟨6803027794, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6803027794 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 5905526 (mod 8388608): B = 6803166034 (mod 9663676416), clock 30, endpoint 818224598 + 1162261467 z. -/
def route1156 : Chain :=
  ⟨⟨6803166034, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6803166034 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 5905544 (mod 8388608): B = 6803186770 (mod 9663676416), clock 30, endpoint 818227091 + 1162261467 z. -/
def route1157 : Chain :=
  ⟨⟨6803186770, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6803186770 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 5905640 (mod 8388608): B = 6803297362 (mod 9663676416), clock 30, endpoint 818240393 + 1162261467 z. -/
def route1158 : Chain :=
  ⟨⟨6803297362, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6803297362 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 5905744 (mod 8388608): B = 6803417170 (mod 9663676416), clock 30, endpoint 90917201 + 129140163 z. -/
def route1159 : Chain :=
  ⟨⟨6803417170, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6803417170 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 5906066 (mod 8388608): B = 6803788114 (mod 9663676416), clock 30, endpoint 7364694737 + 10460353203 z. -/
def route1160 : Chain :=
  ⟨⟨6803788114, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6803788114 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 5906168 (mod 8388608): B = 6803905618 (mod 9663676416), clock 30, endpoint 272771183 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨6803905618, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6803905618 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 5906271 (mod 8388608): B = 6804024274 (mod 9663676416), clock 30, endpoint 818327819 + 1162261467 z. -/
def route1162 : Chain :=
  ⟨⟨6804024274, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6804024274 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 5906320 (mod 8388608): B = 6804080722 (mod 9663676416), clock 30, endpoint 272778203 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨6804080722, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6804080722 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 5906548 (mod 8388608): B = 6804343378 (mod 9663676416), clock 30, endpoint 272788733 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨6804343378, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6804343378 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 5906803 (mod 8388608): B = 6804637138 (mod 9663676416), clock 30, endpoint 818401529 + 1162261467 z. -/
def route1165 : Chain :=
  ⟨⟨6804637138, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6804637138 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 5907111 (mod 8388608): B = 6804991954 (mod 9663676416), clock 30, endpoint 2455332608 + 3486784401 z. -/
def route1166 : Chain :=
  ⟨⟨6804991954, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6804991954 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 5907205 (mod 8388608): B = 6805100242 (mod 9663676416), clock 30, endpoint 818457230 + 1162261467 z. -/
def route1167 : Chain :=
  ⟨⟨6805100242, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6805100242 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 5907270 (mod 8388608): B = 6805175122 (mod 9663676416), clock 30, endpoint 272822078 + 387420489 z. -/
def route1168 : Chain :=
  ⟨⟨6805175122, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6805175122 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 5907711 (mod 8388608): B = 6805683154 (mod 9663676416), clock 30, endpoint 272842445 + 387420489 z. -/
def route1169 : Chain :=
  ⟨⟨6805683154, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6805683154 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 5907986 (mod 8388608): B = 6805999954 (mod 9663676416), clock 30, endpoint 2455696307 + 3486784401 z. -/
def route1170 : Chain :=
  ⟨⟨6805999954, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6805999954 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 5908056 (mod 8388608): B = 6806080594 (mod 9663676416), clock 30, endpoint 2455725404 + 3486784401 z. -/
def route1171 : Chain :=
  ⟨⟨6806080594, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6806080594 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 5908726 (mod 8388608): B = 6806852434 (mod 9663676416), clock 30, endpoint 818667965 + 1162261467 z. -/
def route1172 : Chain :=
  ⟨⟨6806852434, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6806852434 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 5908906 (mod 8388608): B = 6807059794 (mod 9663676416), clock 30, endpoint 818692904 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨6807059794, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6807059794 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 5909022 (mod 8388608): B = 6807193426 (mod 9663676416), clock 30, endpoint 818708978 + 1162261467 z. -/
def route1174 : Chain :=
  ⟨⟨6807193426, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6807193426 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 5909758 (mod 8388608): B = 6808041298 (mod 9663676416), clock 30, endpoint 90978995 + 129140163 z. -/
def route1175 : Chain :=
  ⟨⟨6808041298, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6808041298 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 5909763 (mod 8388608): B = 6808047058 (mod 9663676416), clock 30, endpoint 272937215 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨6808047058, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6808047058 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 5909770 (mod 8388608): B = 6808055122 (mod 9663676416), clock 30, endpoint 272937539 + 387420489 z. -/
def route1177 : Chain :=
  ⟨⟨6808055122, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6808055122 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 5909927 (mod 8388608): B = 6808235986 (mod 9663676416), clock 30, endpoint 7369509296 + 10460353203 z. -/
def route1178 : Chain :=
  ⟨⟨6808235986, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6808235986 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 5910067 (mod 8388608): B = 6808397266 (mod 9663676416), clock 30, endpoint 272951255 + 387420489 z. -/
def route1179 : Chain :=
  ⟨⟨6808397266, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6808397266 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 5910250 (mod 8388608): B = 6808608082 (mod 9663676416), clock 30, endpoint 2456637356 + 3486784401 z. -/
def route1180 : Chain :=
  ⟨⟨6808608082, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6808608082 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 5911000 (mod 8388608): B = 6809472082 (mod 9663676416), clock 30, endpoint 2456949098 + 3486784401 z. -/
def route1181 : Chain :=
  ⟨⟨6809472082, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6809472082 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 5911086 (mod 8388608): B = 6809571154 (mod 9663676416), clock 30, endpoint 2456984846 + 3486784401 z. -/
def route1182 : Chain :=
  ⟨⟨6809571154, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6809571154 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 5911304 (mod 8388608): B = 6809822290 (mod 9663676416), clock 30, endpoint 2457075458 + 3486784401 z. -/
def route1183 : Chain :=
  ⟨⟨6809822290, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6809822290 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 5911473 (mod 8388608): B = 6810016978 (mod 9663676416), clock 30, endpoint 273016190 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨6810016978, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6810016978 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 5911694 (mod 8388608): B = 6810271570 (mod 9663676416), clock 30, endpoint 2457237566 + 3486784401 z. -/
def route1185 : Chain :=
  ⟨⟨6810271570, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6810271570 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 5913046 (mod 8388608): B = 6811829074 (mod 9663676416), clock 30, endpoint 2457799532 + 3486784401 z. -/
def route1186 : Chain :=
  ⟨⟨6811829074, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6811829074 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 5913115 (mod 8388608): B = 6811908562 (mod 9663676416), clock 30, endpoint 273092024 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨6811908562, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6811908562 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 5913125 (mod 8388608): B = 6811920082 (mod 9663676416), clock 30, endpoint 30343610 + 43046721 z. -/
def route1188 : Chain :=
  ⟨⟨6811920082, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6811920082 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 5913223 (mod 8388608): B = 6812032978 (mod 9663676416), clock 30, endpoint 819291035 + 1162261467 z. -/
def route1189 : Chain :=
  ⟨⟨6812032978, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6812032978 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 5913831 (mod 8388608): B = 6812733394 (mod 9663676416), clock 30, endpoint 819375275 + 1162261467 z. -/
def route1190 : Chain :=
  ⟨⟨6812733394, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6812733394 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 5913943 (mod 8388608): B = 6812862418 (mod 9663676416), clock 30, endpoint 273130265 + 387420489 z. -/
def route1191 : Chain :=
  ⟨⟨6812862418, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6812862418 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 5914033 (mod 8388608): B = 6812966098 (mod 9663676416), clock 30, endpoint 819403262 + 1162261467 z. -/
def route1192 : Chain :=
  ⟨⟨6812966098, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6812966098 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 5914179 (mod 8388608): B = 6813134290 (mod 9663676416), clock 30, endpoint 273141164 + 387420489 z. -/
def route1193 : Chain :=
  ⟨⟨6813134290, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6813134290 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 5914434 (mod 8388608): B = 6813428050 (mod 9663676416), clock 30, endpoint 819458822 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨6813428050, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6813428050 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 5914560 (mod 8388608): B = 6813573202 (mod 9663676416), clock 30, endpoint 819476279 + 1162261467 z. -/
def route1195 : Chain :=
  ⟨⟨6813573202, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6813573202 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 5914563 (mod 8388608): B = 6813576658 (mod 9663676416), clock 30, endpoint 819476696 + 1162261467 z. -/
def route1196 : Chain :=
  ⟨⟨6813576658, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6813576658 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 5914647 (mod 8388608): B = 6813673426 (mod 9663676416), clock 30, endpoint 7375394999 + 10460353203 z. -/
def route1197 : Chain :=
  ⟨⟨6813673426, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6813673426 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 5914662 (mod 8388608): B = 6813690706 (mod 9663676416), clock 30, endpoint 819490412 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨6813690706, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6813690706 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 5914867 (mod 8388608): B = 6813926866 (mod 9663676416), clock 30, endpoint 819518816 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨6813926866, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6813926866 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 5914981 (mod 8388608): B = 6814058194 (mod 9663676416), clock 30, endpoint 819534611 + 1162261467 z. -/
def route1200 : Chain :=
  ⟨⟨6814058194, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6814058194 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 5915519 (mod 8388608): B = 6814677970 (mod 9663676416), clock 30, endpoint 30355895 + 43046721 z. -/
def route1201 : Chain :=
  ⟨⟨6814677970, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6814677970 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 5916425 (mod 8388608): B = 6815721682 (mod 9663676416), clock 30, endpoint 819734681 + 1162261467 z. -/
def route1202 : Chain :=
  ⟨⟨6815721682, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6815721682 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 5916705 (mod 8388608): B = 6816044242 (mod 9663676416), clock 30, endpoint 91085942 + 129140163 z. -/
def route1203 : Chain :=
  ⟨⟨6816044242, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6816044242 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 5917330 (mod 8388608): B = 6816764242 (mod 9663676416), clock 30, endpoint 7378740623 + 10460353203 z. -/
def route1204 : Chain :=
  ⟨⟨6816764242, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6816764242 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 5917337 (mod 8388608): B = 6816772306 (mod 9663676416), clock 30, endpoint 819861041 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨6816772306, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6816772306 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 5918078 (mod 8388608): B = 6817625938 (mod 9663676416), clock 30, endpoint 2459891126 + 3486784401 z. -/
def route1206 : Chain :=
  ⟨⟨6817625938, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6817625938 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 5918291 (mod 8388608): B = 6817871314 (mod 9663676416), clock 30, endpoint 91110359 + 129140163 z. -/
def route1207 : Chain :=
  ⟨⟨6817871314, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6817871314 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 5918597 (mod 8388608): B = 6818223826 (mod 9663676416), clock 30, endpoint 30371690 + 43046721 z. -/
def route1208 : Chain :=
  ⟨⟨6818223826, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6818223826 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 5919339 (mod 8388608): B = 6819078610 (mod 9663676416), clock 30, endpoint 273379475 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨6819078610, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6819078610 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 5919560 (mod 8388608): B = 6819333202 (mod 9663676416), clock 30, endpoint 273389681 + 387420489 z. -/
def route1210 : Chain :=
  ⟨⟨6819333202, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6819333202 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 5919562 (mod 8388608): B = 6819335506 (mod 9663676416), clock 30, endpoint 820169318 + 1162261467 z. -/
def route1211 : Chain :=
  ⟨⟨6819335506, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6819335506 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 5919669 (mod 8388608): B = 6819458770 (mod 9663676416), clock 30, endpoint 91131572 + 129140163 z. -/
def route1212 : Chain :=
  ⟨⟨6819458770, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6819458770 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 5919838 (mod 8388608): B = 6819653458 (mod 9663676416), clock 30, endpoint 7381868033 + 10460353203 z. -/
def route1213 : Chain :=
  ⟨⟨6819653458, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6819653458 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 5920429 (mod 8388608): B = 6820334290 (mod 9663676416), clock 30, endpoint 91143272 + 129140163 z. -/
def route1214 : Chain :=
  ⟨⟨6820334290, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6820334290 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 5920678 (mod 8388608): B = 6820621138 (mod 9663676416), clock 30, endpoint 2460971828 + 3486784401 z. -/
def route1215 : Chain :=
  ⟨⟨6820621138, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6820621138 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 5920707 (mod 8388608): B = 6820654546 (mod 9663676416), clock 30, endpoint 273442655 + 387420489 z. -/
def route1216 : Chain :=
  ⟨⟨6820654546, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6820654546 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 5920724 (mod 8388608): B = 6820674130 (mod 9663676416), clock 30, endpoint 820330316 + 1162261467 z. -/
def route1217 : Chain :=
  ⟨⟨6820674130, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6820674130 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 5921113 (mod 8388608): B = 6821122258 (mod 9663676416), clock 30, endpoint 91153802 + 129140163 z. -/
def route1218 : Chain :=
  ⟨⟨6821122258, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6821122258 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 5921531 (mod 8388608): B = 6821603794 (mod 9663676416), clock 30, endpoint 91160237 + 129140163 z. -/
def route1219 : Chain :=
  ⟨⟨6821603794, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6821603794 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 5921574 (mod 8388608): B = 6821653330 (mod 9663676416), clock 30, endpoint 273482696 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨6821653330, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6821653330 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 5921951 (mod 8388608): B = 6822087634 (mod 9663676416), clock 30, endpoint 820500320 + 1162261467 z. -/
def route1221 : Chain :=
  ⟨⟨6822087634, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6822087634 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 5922042 (mod 8388608): B = 6822192466 (mod 9663676416), clock 30, endpoint 2461538783 + 3486784401 z. -/
def route1222 : Chain :=
  ⟨⟨6822192466, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6822192466 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 5922050 (mod 8388608): B = 6822201682 (mod 9663676416), clock 30, endpoint 7384626326 + 10460353203 z. -/
def route1223 : Chain :=
  ⟨⟨6822201682, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6822201682 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 5922136 (mod 8388608): B = 6822300754 (mod 9663676416), clock 30, endpoint 820525952 + 1162261467 z. -/
def route1224 : Chain :=
  ⟨⟨6822300754, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6822300754 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 5922374 (mod 8388608): B = 6822574930 (mod 9663676416), clock 30, endpoint 91173215 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨6822574930, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6822574930 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 5922673 (mod 8388608): B = 6822919378 (mod 9663676416), clock 30, endpoint 820600355 + 1162261467 z. -/
def route1226 : Chain :=
  ⟨⟨6822919378, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6822919378 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 5922954 (mod 8388608): B = 6823243090 (mod 9663676416), clock 30, endpoint 820639289 + 1162261467 z. -/
def route1227 : Chain :=
  ⟨⟨6823243090, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6823243090 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 5923026 (mod 8388608): B = 6823326034 (mod 9663676416), clock 30, endpoint 273549755 + 387420489 z. -/
def route1228 : Chain :=
  ⟨⟨6823326034, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6823326034 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 5923064 (mod 8388608): B = 6823369810 (mod 9663676416), clock 30, endpoint 273551510 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨6823369810, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6823369810 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 5923124 (mod 8388608): B = 6823438930 (mod 9663676416), clock 30, endpoint 820662842 + 1162261467 z. -/
def route1230 : Chain :=
  ⟨⟨6823438930, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6823438930 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 5923433 (mod 8388608): B = 6823794898 (mod 9663676416), clock 30, endpoint 820705655 + 1162261467 z. -/
def route1231 : Chain :=
  ⟨⟨6823794898, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6823794898 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 5923629 (mod 8388608): B = 6824020690 (mod 9663676416), clock 30, endpoint 91192535 + 129140163 z. -/
def route1232 : Chain :=
  ⟨⟨6824020690, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6824020690 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 5923847 (mod 8388608): B = 6824271826 (mod 9663676416), clock 30, endpoint 273587672 + 387420489 z. -/
def route1233 : Chain :=
  ⟨⟨6824271826, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6824271826 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 5924007 (mod 8388608): B = 6824456146 (mod 9663676416), clock 30, endpoint 2462355551 + 3486784401 z. -/
def route1234 : Chain :=
  ⟨⟨6824456146, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6824456146 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 5924115 (mod 8388608): B = 6824580562 (mod 9663676416), clock 30, endpoint 91200017 + 129140163 z. -/
def route1235 : Chain :=
  ⟨⟨6824580562, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6824580562 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 5924487 (mod 8388608): B = 6825009106 (mod 9663676416), clock 30, endpoint 820851689 + 1162261467 z. -/
def route1236 : Chain :=
  ⟨⟨6825009106, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6825009106 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 5924562 (mod 8388608): B = 6825095506 (mod 9663676416), clock 30, endpoint 22163276153 + 31381059609 z. -/
def route1237 : Chain :=
  ⟨⟨6825095506, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6825095506 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 5924982 (mod 8388608): B = 6825579346 (mod 9663676416), clock 30, endpoint 91213364 + 129140163 z. -/
def route1238 : Chain :=
  ⟨⟨6825579346, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6825579346 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 5925129 (mod 8388608): B = 6825748690 (mod 9663676416), clock 30, endpoint 273646880 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨6825748690, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6825748690 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 5925141 (mod 8388608): B = 6825762514 (mod 9663676416), clock 30, endpoint 91215812 + 129140163 z. -/
def route1240 : Chain :=
  ⟨⟨6825762514, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6825762514 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 5925215 (mod 8388608): B = 6825847762 (mod 9663676416), clock 30, endpoint 273650852 + 387420489 z. -/
def route1241 : Chain :=
  ⟨⟨6825847762, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6825847762 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 5925270 (mod 8388608): B = 6825911122 (mod 9663676416), clock 30, endpoint 820960175 + 1162261467 z. -/
def route1242 : Chain :=
  ⟨⟨6825911122, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6825911122 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 5925688 (mod 8388608): B = 6826392658 (mod 9663676416), clock 30, endpoint 821018090 + 1162261467 z. -/
def route1243 : Chain :=
  ⟨⟨6826392658, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6826392658 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 5926008 (mod 8388608): B = 6826761298 (mod 9663676416), clock 30, endpoint 91229159 + 129140163 z. -/
def route1244 : Chain :=
  ⟨⟨6826761298, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6826761298 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 5926082 (mod 8388608): B = 6826846546 (mod 9663676416), clock 30, endpoint 2463218039 + 3486784401 z. -/
def route1245 : Chain :=
  ⟨⟨6826846546, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6826846546 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 5926649 (mod 8388608): B = 6827499730 (mod 9663676416), clock 30, endpoint 273717083 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨6827499730, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6827499730 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 5926905 (mod 8388608): B = 6827794642 (mod 9663676416), clock 30, endpoint 30414323 + 43046721 z. -/
def route1247 : Chain :=
  ⟨⟨6827794642, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6827794642 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 5927039 (mod 8388608): B = 6827949010 (mod 9663676416), clock 30, endpoint 273735092 + 387420489 z. -/
def route1248 : Chain :=
  ⟨⟨6827949010, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6827949010 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 5927247 (mod 8388608): B = 6828188626 (mod 9663676416), clock 30, endpoint 30416078 + 43046721 z. -/
def route1249 : Chain :=
  ⟨⟨6828188626, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6828188626 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 5927300 (mod 8388608): B = 6828249682 (mod 9663676416), clock 30, endpoint 91249049 + 129140163 z. -/
def route1250 : Chain :=
  ⟨⟨6828249682, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6828249682 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 5927478 (mod 8388608): B = 6828454738 (mod 9663676416), clock 30, endpoint 2463798296 + 3486784401 z. -/
def route1251 : Chain :=
  ⟨⟨6828454738, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6828454738 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 5927825 (mod 8388608): B = 6828854482 (mod 9663676416), clock 30, endpoint 821314181 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨6828854482, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6828854482 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 5927984 (mod 8388608): B = 6829037650 (mod 9663676416), clock 30, endpoint 91259579 + 129140163 z. -/
def route1253 : Chain :=
  ⟨⟨6829037650, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6829037650 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 5928787 (mod 8388608): B = 6829962706 (mod 9663676416), clock 30, endpoint 273815822 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨6829962706, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6829962706 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 5929015 (mod 8388608): B = 6830225362 (mod 9663676416), clock 30, endpoint 273826352 + 387420489 z. -/
def route1255 : Chain :=
  ⟨⟨6830225362, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6830225362 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 5929027 (mod 8388608): B = 6830239186 (mod 9663676416), clock 30, endpoint 821480717 + 1162261467 z. -/
def route1256 : Chain :=
  ⟨⟨6830239186, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6830239186 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 5929414 (mod 8388608): B = 6830685010 (mod 9663676416), clock 30, endpoint 821534339 + 1162261467 z. -/
def route1257 : Chain :=
  ⟨⟨6830685010, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6830685010 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 5929495 (mod 8388608): B = 6830778322 (mod 9663676416), clock 30, endpoint 821545559 + 1162261467 z. -/
def route1258 : Chain :=
  ⟨⟨6830778322, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6830778322 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 5929775 (mod 8388608): B = 6831100882 (mod 9663676416), clock 30, endpoint 273861452 + 387420489 z. -/
def route1259 : Chain :=
  ⟨⟨6831100882, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6831100882 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 5929983 (mod 8388608): B = 6831340498 (mod 9663676416), clock 30, endpoint 30430118 + 43046721 z. -/
def route1260 : Chain :=
  ⟨⟨6831340498, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6831340498 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 5930114 (mod 8388608): B = 6831491410 (mod 9663676416), clock 30, endpoint 821631323 + 1162261467 z. -/
def route1261 : Chain :=
  ⟨⟨6831491410, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6831491410 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 5930239 (mod 8388608): B = 6831635410 (mod 9663676416), clock 30, endpoint 273882881 + 387420489 z. -/
def route1262 : Chain :=
  ⟨⟨6831635410, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6831635410 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 5930543 (mod 8388608): B = 6831985618 (mod 9663676416), clock 30, endpoint 273896921 + 387420489 z. -/
def route1263 : Chain :=
  ⟨⟨6831985618, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6831985618 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 5930836 (mod 8388608): B = 6832323154 (mod 9663676416), clock 30, endpoint 821731358 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨6832323154, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6832323154 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 5930923 (mod 8388608): B = 6832423378 (mod 9663676416), clock 30, endpoint 273914471 + 387420489 z. -/
def route1265 : Chain :=
  ⟨⟨6832423378, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6832423378 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 5931026 (mod 8388608): B = 6832542034 (mod 9663676416), clock 30, endpoint 821757683 + 1162261467 z. -/
def route1266 : Chain :=
  ⟨⟨6832542034, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6832542034 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 5931029 (mod 8388608): B = 6832545490 (mod 9663676416), clock 30, endpoint 273919367 + 387420489 z. -/
def route1267 : Chain :=
  ⟨⟨6832545490, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6832545490 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 5931493 (mod 8388608): B = 6833080018 (mod 9663676416), clock 30, endpoint 273940796 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨6833080018, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6833080018 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 5931818 (mod 8388608): B = 6833454418 (mod 9663676416), clock 30, endpoint 2465602247 + 3486784401 z. -/
def route1269 : Chain :=
  ⟨⟨6833454418, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6833454418 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 5931853 (mod 8388608): B = 6833494738 (mod 9663676416), clock 30, endpoint 91319141 + 129140163 z. -/
def route1270 : Chain :=
  ⟨⟨6833494738, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6833494738 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 5932823 (mod 8388608): B = 6834612178 (mod 9663676416), clock 30, endpoint 274002221 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨6834612178, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6834612178 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 5932846 (mod 8388608): B = 6834638674 (mod 9663676416), clock 30, endpoint 274003283 + 387420489 z. -/
def route1272 : Chain :=
  ⟨⟨6834638674, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6834638674 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 5933074 (mod 8388608): B = 6834901330 (mod 9663676416), clock 30, endpoint 274013813 + 387420489 z. -/
def route1273 : Chain :=
  ⟨⟨6834901330, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6834901330 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 5933329 (mod 8388608): B = 6835195090 (mod 9663676416), clock 30, endpoint 822076769 + 1162261467 z. -/
def route1274 : Chain :=
  ⟨⟨6835195090, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6835195090 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 5933411 (mod 8388608): B = 6835289554 (mod 9663676416), clock 30, endpoint 91343126 + 129140163 z. -/
def route1275 : Chain :=
  ⟨⟨6835289554, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6835289554 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 5934019 (mod 8388608): B = 6835989970 (mod 9663676416), clock 30, endpoint 91352486 + 129140163 z. -/
def route1276 : Chain :=
  ⟨⟨6835989970, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6835989970 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 5934533 (mod 8388608): B = 6836582098 (mod 9663676416), clock 30, endpoint 274081196 + 387420489 z. -/
def route1277 : Chain :=
  ⟨⟨6836582098, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6836582098 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 5935335 (mod 8388608): B = 6837506002 (mod 9663676416), clock 30, endpoint 822354707 + 1162261467 z. -/
def route1278 : Chain :=
  ⟨⟨6837506002, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6837506002 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 5935551 (mod 8388608): B = 6837754834 (mod 9663676416), clock 30, endpoint 822384632 + 1162261467 z. -/
def route1279 : Chain :=
  ⟨⟨6837754834, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6837754834 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 5935959 (mod 8388608): B = 6838224850 (mod 9663676416), clock 30, endpoint 7401970451 + 10460353203 z. -/
def route1280 : Chain :=
  ⟨⟨6838224850, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6838224850 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 5936578 (mod 8388608): B = 6838937938 (mod 9663676416), clock 30, endpoint 274175642 + 387420489 z. -/
def route1281 : Chain :=
  ⟨⟨6838937938, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6838937938 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 5936709 (mod 8388608): B = 6839088850 (mod 9663676416), clock 30, endpoint 30464633 + 43046721 z. -/
def route1282 : Chain :=
  ⟨⟨6839088850, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6839088850 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 5936760 (mod 8388608): B = 6839147602 (mod 9663676416), clock 30, endpoint 274184048 + 387420489 z. -/
def route1283 : Chain :=
  ⟨⟨6839147602, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6839147602 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 5936869 (mod 8388608): B = 6839273170 (mod 9663676416), clock 30, endpoint 91396361 + 129140163 z. -/
def route1284 : Chain :=
  ⟨⟨6839273170, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6839273170 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 5936881 (mod 8388608): B = 6839286994 (mod 9663676416), clock 30, endpoint 274189637 + 387420489 z. -/
def route1285 : Chain :=
  ⟨⟨6839286994, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6839286994 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 5937012 (mod 8388608): B = 6839437906 (mod 9663676416), clock 30, endpoint 822587057 + 1162261467 z. -/
def route1286 : Chain :=
  ⟨⟨6839437906, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6839437906 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 5937038 (mod 8388608): B = 6839467858 (mod 9663676416), clock 30, endpoint 822590660 + 1162261467 z. -/
def route1287 : Chain :=
  ⟨⟨6839467858, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6839467858 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 5937287 (mod 8388608): B = 6839754706 (mod 9663676416), clock 30, endpoint 91402796 + 129140163 z. -/
def route1288 : Chain :=
  ⟨⟨6839754706, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6839754706 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 5937336 (mod 8388608): B = 6839811154 (mod 9663676416), clock 30, endpoint 2467895843 + 3486784401 z. -/
def route1289 : Chain :=
  ⟨⟨6839811154, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6839811154 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 5937490 (mod 8388608): B = 6839988562 (mod 9663676416), clock 30, endpoint 274217762 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨6839988562, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6839988562 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 5937583 (mod 8388608): B = 6840095698 (mod 9663676416), clock 30, endpoint 7403995532 + 10460353203 z. -/
def route1291 : Chain :=
  ⟨⟨6840095698, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6840095698 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 5937895 (mod 8388608): B = 6840455122 (mod 9663676416), clock 30, endpoint 91412156 + 129140163 z. -/
def route1292 : Chain :=
  ⟨⟨6840455122, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6840455122 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 5938196 (mod 8388608): B = 6840801874 (mod 9663676416), clock 30, endpoint 822751103 + 1162261467 z. -/
def route1293 : Chain :=
  ⟨⟨6840801874, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6840801874 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 5938527 (mod 8388608): B = 6841183186 (mod 9663676416), clock 30, endpoint 822796967 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨6841183186, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6841183186 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 5938695 (mod 8388608): B = 6841376722 (mod 9663676416), clock 30, endpoint 822820241 + 1162261467 z. -/
def route1295 : Chain :=
  ⟨⟨6841376722, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6841376722 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 5939238 (mod 8388608): B = 6842002258 (mod 9663676416), clock 30, endpoint 274298492 + 387420489 z. -/
def route1296 : Chain :=
  ⟨⟨6842002258, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6842002258 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 5940464 (mod 8388608): B = 6843414610 (mod 9663676416), clock 30, endpoint 30483902 + 43046721 z. -/
def route1297 : Chain :=
  ⟨⟨6843414610, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6843414610 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 5940624 (mod 8388608): B = 6843598930 (mod 9663676416), clock 30, endpoint 91454168 + 129140163 z. -/
def route1298 : Chain :=
  ⟨⟨6843598930, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6843598930 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 5940709 (mod 8388608): B = 6843696850 (mod 9663676416), clock 30, endpoint 823099286 + 1162261467 z. -/
def route1299 : Chain :=
  ⟨⟨6843696850, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6843696850 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 5940806 (mod 8388608): B = 6843808594 (mod 9663676416), clock 30, endpoint 30485657 + 43046721 z. -/
def route1300 : Chain :=
  ⟨⟨6843808594, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6843808594 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 5941558 (mod 8388608): B = 6844674898 (mod 9663676416), clock 30, endpoint 823216916 + 1162261467 z. -/
def route1301 : Chain :=
  ⟨⟨6844674898, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6844674898 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 5941573 (mod 8388608): B = 6844692178 (mod 9663676416), clock 30, endpoint 10163198 + 14348907 z. -/
def route1302 : Chain :=
  ⟨⟨6844692178, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6844692178 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 5941716 (mod 8388608): B = 6844856914 (mod 9663676416), clock 30, endpoint 274412936 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨6844856914, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6844856914 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 5941770 (mod 8388608): B = 6844919122 (mod 9663676416), clock 30, endpoint 823246289 + 1162261467 z. -/
def route1304 : Chain :=
  ⟨⟨6844919122, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6844919122 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 5941952 (mod 8388608): B = 6845128786 (mod 9663676416), clock 30, endpoint 2469814517 + 3486784401 z. -/
def route1305 : Chain :=
  ⟨⟨6845128786, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6845128786 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 5942334 (mod 8388608): B = 6845568850 (mod 9663676416), clock 30, endpoint 91480493 + 129140163 z. -/
def route1306 : Chain :=
  ⟨⟨6845568850, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6845568850 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 5942923 (mod 8388608): B = 6846247378 (mod 9663676416), clock 30, endpoint 274468682 + 387420489 z. -/
def route1307 : Chain :=
  ⟨⟨6846247378, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6846247378 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 5943106 (mod 8388608): B = 6846458194 (mod 9663676416), clock 30, endpoint 823431395 + 1162261467 z. -/
def route1308 : Chain :=
  ⟨⟨6846458194, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6846458194 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 5943310 (mod 8388608): B = 6846693202 (mod 9663676416), clock 30, endpoint 2470378979 + 3486784401 z. -/
def route1309 : Chain :=
  ⟨⟨6846693202, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6846693202 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 5943921 (mod 8388608): B = 6847397074 (mod 9663676416), clock 30, endpoint 823544315 + 1162261467 z. -/
def route1310 : Chain :=
  ⟨⟨6847397074, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6847397074 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 5944158 (mod 8388608): B = 6847670098 (mod 9663676416), clock 30, endpoint 91508573 + 129140163 z. -/
def route1311 : Chain :=
  ⟨⟨6847670098, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6847670098 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 5944312 (mod 8388608): B = 6847847506 (mod 9663676416), clock 30, endpoint 823598489 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨6847847506, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6847847506 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 5945391 (mod 8388608): B = 6849090514 (mod 9663676416), clock 30, endpoint 823747988 + 1162261467 z. -/
def route1313 : Chain :=
  ⟨⟨6849090514, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6849090514 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 5945495 (mod 8388608): B = 6849210322 (mod 9663676416), clock 30, endpoint 823762397 + 1162261467 z. -/
def route1314 : Chain :=
  ⟨⟨6849210322, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6849210322 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 5945607 (mod 8388608): B = 6849339346 (mod 9663676416), clock 30, endpoint 274592639 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨6849339346, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6849339346 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 5945695 (mod 8388608): B = 6849440722 (mod 9663676416), clock 30, endpoint 823790108 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨6849440722, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6849440722 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 5945961 (mod 8388608): B = 6849747154 (mod 9663676416), clock 30, endpoint 823826963 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨6849747154, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6849747154 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 5946215 (mod 8388608): B = 6850039762 (mod 9663676416), clock 30, endpoint 274620719 + 387420489 z. -/
def route1318 : Chain :=
  ⟨⟨6850039762, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6850039762 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 5946326 (mod 8388608): B = 6850167634 (mod 9663676416), clock 30, endpoint 823877534 + 1162261467 z. -/
def route1319 : Chain :=
  ⟨⟨6850167634, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6850167634 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 5946354 (mod 8388608): B = 6850199890 (mod 9663676416), clock 30, endpoint 823881413 + 1162261467 z. -/
def route1320 : Chain :=
  ⟨⟨6850199890, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6850199890 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 5946438 (mod 8388608): B = 6850296658 (mod 9663676416), clock 30, endpoint 2471679155 + 3486784401 z. -/
def route1321 : Chain :=
  ⟨⟨6850296658, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6850296658 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 5946595 (mod 8388608): B = 6850477522 (mod 9663676416), clock 30, endpoint 274638269 + 387420489 z. -/
def route1322 : Chain :=
  ⟨⟨6850477522, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6850477522 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 5947272 (mod 8388608): B = 6851257426 (mod 9663676416), clock 30, endpoint 274669535 + 387420489 z. -/
def route1323 : Chain :=
  ⟨⟨6851257426, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6851257426 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 5947781 (mod 8388608): B = 6851843794 (mod 9663676416), clock 30, endpoint 274693043 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨6851843794, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6851843794 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 5947895 (mod 8388608): B = 6851975122 (mod 9663676416), clock 30, endpoint 274698308 + 387420489 z. -/
def route1325 : Chain :=
  ⟨⟨6851975122, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6851975122 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 5947993 (mod 8388608): B = 6852088018 (mod 9663676416), clock 30, endpoint 824108501 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨6852088018, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6852088018 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 5948203 (mod 8388608): B = 6852329938 (mod 9663676416), clock 30, endpoint 824137598 + 1162261467 z. -/
def route1327 : Chain :=
  ⟨⟨6852329938, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6852329938 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 5948773 (mod 8388608): B = 6852986578 (mod 9663676416), clock 30, endpoint 824216573 + 1162261467 z. -/
def route1328 : Chain :=
  ⟨⟨6852986578, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6852986578 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 5950193 (mod 8388608): B = 6854622418 (mod 9663676416), clock 30, endpoint 91601480 + 129140163 z. -/
def route1329 : Chain :=
  ⟨⟨6854622418, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6854622418 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 5950383 (mod 8388608): B = 6854841298 (mod 9663676416), clock 30, endpoint 91604405 + 129140163 z. -/
def route1330 : Chain :=
  ⟨⟨6854841298, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6854841298 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 5950723 (mod 8388608): B = 6855232978 (mod 9663676416), clock 30, endpoint 2473460246 + 3486784401 z. -/
def route1331 : Chain :=
  ⟨⟨6855232978, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6855232978 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 5950996 (mod 8388608): B = 6855547474 (mod 9663676416), clock 30, endpoint 274841525 + 387420489 z. -/
def route1332 : Chain :=
  ⟨⟨6855547474, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6855547474 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 5951219 (mod 8388608): B = 6855804370 (mod 9663676416), clock 30, endpoint 91617275 + 129140163 z. -/
def route1333 : Chain :=
  ⟨⟨6855804370, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6855804370 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 5951231 (mod 8388608): B = 6855818194 (mod 9663676416), clock 30, endpoint 274852379 + 387420489 z. -/
def route1334 : Chain :=
  ⟨⟨6855818194, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6855818194 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 5951509 (mod 8388608): B = 6856138450 (mod 9663676416), clock 30, endpoint 824595653 + 1162261467 z. -/
def route1335 : Chain :=
  ⟨⟨6856138450, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6856138450 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 5951765 (mod 8388608): B = 6856433362 (mod 9663676416), clock 30, endpoint 91625681 + 129140163 z. -/
def route1336 : Chain :=
  ⟨⟨6856433362, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6856433362 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 5951894 (mod 8388608): B = 6856581970 (mod 9663676416), clock 30, endpoint 824648993 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨6856581970, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6856581970 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 5951930 (mod 8388608): B = 6856623442 (mod 9663676416), clock 30, endpoint 2473961942 + 3486784401 z. -/
def route1338 : Chain :=
  ⟨⟨6856623442, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6856623442 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 5951971 (mod 8388608): B = 6856670674 (mod 9663676416), clock 30, endpoint 30542951 + 43046721 z. -/
def route1339 : Chain :=
  ⟨⟨6856670674, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6856670674 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 5952302 (mod 8388608): B = 6857051986 (mod 9663676416), clock 30, endpoint 7422349700 + 10460353203 z. -/
def route1340 : Chain :=
  ⟨⟨6857051986, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6857051986 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 5952326 (mod 8388608): B = 6857079634 (mod 9663676416), clock 30, endpoint 274902950 + 387420489 z. -/
def route1341 : Chain :=
  ⟨⟨6857079634, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6857079634 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 5952471 (mod 8388608): B = 6857246674 (mod 9663676416), clock 30, endpoint 2474186816 + 3486784401 z. -/
def route1342 : Chain :=
  ⟨⟨6857246674, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6857246674 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 5952984 (mod 8388608): B = 6857837650 (mod 9663676416), clock 30, endpoint 824800016 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨6857837650, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6857837650 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 5953271 (mod 8388608): B = 6858168274 (mod 9663676416), clock 30, endpoint 91648865 + 129140163 z. -/
def route1344 : Chain :=
  ⟨⟨6858168274, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6858168274 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 5953458 (mod 8388608): B = 6858383698 (mod 9663676416), clock 30, endpoint 824865689 + 1162261467 z. -/
def route1345 : Chain :=
  ⟨⟨6858383698, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6858383698 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 5953588 (mod 8388608): B = 6858533458 (mod 9663676416), clock 30, endpoint 274961234 + 387420489 z. -/
def route1346 : Chain :=
  ⟨⟨6858533458, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6858533458 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 5953778 (mod 8388608): B = 6858752338 (mod 9663676416), clock 30, endpoint 274970009 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨6858752338, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6858752338 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 5953854 (mod 8388608): B = 6858839890 (mod 9663676416), clock 30, endpoint 274973519 + 387420489 z. -/
def route1348 : Chain :=
  ⟨⟨6858839890, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6858839890 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 5953924 (mod 8388608): B = 6858920530 (mod 9663676416), clock 30, endpoint 91658918 + 129140163 z. -/
def route1349 : Chain :=
  ⟨⟨6858920530, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6858920530 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 5953934 (mod 8388608): B = 6858932050 (mod 9663676416), clock 30, endpoint 824931641 + 1162261467 z. -/
def route1350 : Chain :=
  ⟨⟨6858932050, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6858932050 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 5954033 (mod 8388608): B = 6859046098 (mod 9663676416), clock 30, endpoint 824945357 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨6859046098, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6859046098 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 5954386 (mod 8388608): B = 6859452754 (mod 9663676416), clock 30, endpoint 274998089 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨6859452754, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6859452754 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 5954527 (mod 8388608): B = 6859615186 (mod 9663676416), clock 30, endpoint 825013802 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨6859615186, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6859615186 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 5954639 (mod 8388608): B = 6859744210 (mod 9663676416), clock 30, endpoint 91669925 + 129140163 z. -/
def route1354 : Chain :=
  ⟨⟨6859744210, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6859744210 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 5954964 (mod 8388608): B = 6860118610 (mod 9663676416), clock 30, endpoint 2475223046 + 3486784401 z. -/
def route1355 : Chain :=
  ⟨⟨6860118610, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6860118610 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 5956422 (mod 8388608): B = 6861798226 (mod 9663676416), clock 30, endpoint 825276359 + 1162261467 z. -/
def route1356 : Chain :=
  ⟨⟨6861798226, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6861798226 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 5956568 (mod 8388608): B = 6861966418 (mod 9663676416), clock 30, endpoint 22283007842 + 31381059609 z. -/
def route1357 : Chain :=
  ⟨⟨6861966418, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6861966418 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 5956691 (mod 8388608): B = 6862108114 (mod 9663676416), clock 30, endpoint 91701515 + 129140163 z. -/
def route1358 : Chain :=
  ⟨⟨6862108114, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6862108114 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 5956858 (mod 8388608): B = 6862300498 (mod 9663676416), clock 30, endpoint 825336767 + 1162261467 z. -/
def route1359 : Chain :=
  ⟨⟨6862300498, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6862300498 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 5957371 (mod 8388608): B = 6862891474 (mod 9663676416), clock 30, endpoint 30570662 + 43046721 z. -/
def route1360 : Chain :=
  ⟨⟨6862891474, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6862891474 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 5957562 (mod 8388608): B = 6863111506 (mod 9663676416), clock 30, endpoint 2476302923 + 3486784401 z. -/
def route1361 : Chain :=
  ⟨⟨6863111506, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6863111506 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 5957784 (mod 8388608): B = 6863367250 (mod 9663676416), clock 30, endpoint 2476395200 + 3486784401 z. -/
def route1362 : Chain :=
  ⟨⟨6863367250, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6863367250 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 5958384 (mod 8388608): B = 6864058450 (mod 9663676416), clock 30, endpoint 91727579 + 129140163 z. -/
def route1363 : Chain :=
  ⟨⟨6864058450, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6864058450 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 5958610 (mod 8388608): B = 6864318802 (mod 9663676416), clock 30, endpoint 2476738532 + 3486784401 z. -/
def route1364 : Chain :=
  ⟨⟨6864318802, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6864318802 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 5958748 (mod 8388608): B = 6864477778 (mod 9663676416), clock 30, endpoint 275199545 + 387420489 z. -/
def route1365 : Chain :=
  ⟨⟨6864477778, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6864477778 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 5959247 (mod 8388608): B = 6865052626 (mod 9663676416), clock 30, endpoint 7431009923 + 10460353203 z. -/
def route1366 : Chain :=
  ⟨⟨6865052626, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6865052626 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 5959615 (mod 8388608): B = 6865476562 (mod 9663676416), clock 30, endpoint 275239586 + 387420489 z. -/
def route1367 : Chain :=
  ⟨⟨6865476562, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6865476562 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 5959774 (mod 8388608): B = 6865659730 (mod 9663676416), clock 30, endpoint 275246930 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨6865659730, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6865659730 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 5959988 (mod 8388608): B = 6865906258 (mod 9663676416), clock 30, endpoint 2477311310 + 3486784401 z. -/
def route1369 : Chain :=
  ⟨⟨6865906258, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6865906258 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 5960116 (mod 8388608): B = 6866053714 (mod 9663676416), clock 30, endpoint 275262725 + 387420489 z. -/
def route1370 : Chain :=
  ⟨⟨6866053714, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6866053714 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 5960365 (mod 8388608): B = 6866340562 (mod 9663676416), clock 30, endpoint 275274227 + 387420489 z. -/
def route1371 : Chain :=
  ⟨⟨6866340562, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6866340562 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 5960869 (mod 8388608): B = 6866921170 (mod 9663676416), clock 30, endpoint 275297501 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨6866921170, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6866921170 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 5960995 (mod 8388608): B = 6867066322 (mod 9663676416), clock 30, endpoint 825909959 + 1162261467 z. -/
def route1373 : Chain :=
  ⟨⟨6867066322, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6867066322 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 5961159 (mod 8388608): B = 6867255250 (mod 9663676416), clock 30, endpoint 825932681 + 1162261467 z. -/
def route1374 : Chain :=
  ⟨⟨6867255250, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6867255250 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 5961358 (mod 8388608): B = 6867484498 (mod 9663676416), clock 30, endpoint 91773362 + 129140163 z. -/
def route1375 : Chain :=
  ⟨⟨6867484498, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6867484498 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 5961667 (mod 8388608): B = 6867840466 (mod 9663676416), clock 30, endpoint 275334356 + 387420489 z. -/
def route1376 : Chain :=
  ⟨⟨6867840466, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6867840466 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 5961751 (mod 8388608): B = 6867937234 (mod 9663676416), clock 30, endpoint 275338235 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨6867937234, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6867937234 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 5961778 (mod 8388608): B = 6867968338 (mod 9663676416), clock 30, endpoint 826018445 + 1162261467 z. -/
def route1378 : Chain :=
  ⟨⟨6867968338, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6867968338 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 5961941 (mod 8388608): B = 6868156114 (mod 9663676416), clock 30, endpoint 275347010 + 387420489 z. -/
def route1379 : Chain :=
  ⟨⟨6868156114, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6868156114 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 5961989 (mod 8388608): B = 6868211410 (mod 9663676416), clock 30, endpoint 30594359 + 43046721 z. -/
def route1380 : Chain :=
  ⟨⟨6868211410, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6868211410 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 5962104 (mod 8388608): B = 6868343890 (mod 9663676416), clock 30, endpoint 826063616 + 1162261467 z. -/
def route1381 : Chain :=
  ⟨⟨6868343890, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6868343890 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 5962186 (mod 8388608): B = 6868438354 (mod 9663676416), clock 30, endpoint 826074974 + 1162261467 z. -/
def route1382 : Chain :=
  ⟨⟨6868438354, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6868438354 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 5962351 (mod 8388608): B = 6868628434 (mod 9663676416), clock 30, endpoint 275365946 + 387420489 z. -/
def route1383 : Chain :=
  ⟨⟨6868628434, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6868628434 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 5962808 (mod 8388608): B = 6869154898 (mod 9663676416), clock 30, endpoint 2478483461 + 3486784401 z. -/
def route1384 : Chain :=
  ⟨⟨6869154898, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6869154898 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 5962815 (mod 8388608): B = 6869162962 (mod 9663676416), clock 30, endpoint 275387375 + 387420489 z. -/
def route1385 : Chain :=
  ⟨⟨6869162962, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6869162962 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 5963256 (mod 8388608): B = 6869670994 (mod 9663676416), clock 30, endpoint 275407742 + 387420489 z. -/
def route1386 : Chain :=
  ⟨⟨6869670994, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6869670994 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 5963374 (mod 8388608): B = 6869806930 (mod 9663676416), clock 30, endpoint 826239575 + 1162261467 z. -/
def route1387 : Chain :=
  ⟨⟨6869806930, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6869806930 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 5963717 (mod 8388608): B = 6870202066 (mod 9663676416), clock 30, endpoint 275429033 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨6870202066, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6870202066 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 5963902 (mod 8388608): B = 6870415186 (mod 9663676416), clock 30, endpoint 275437577 + 387420489 z. -/
def route1389 : Chain :=
  ⟨⟨6870415186, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6870415186 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 5964031 (mod 8388608): B = 6870563794 (mod 9663676416), clock 30, endpoint 275443535 + 387420489 z. -/
def route1390 : Chain :=
  ⟨⟨6870563794, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6870563794 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 5964035 (mod 8388608): B = 6870568402 (mod 9663676416), clock 30, endpoint 826331159 + 1162261467 z. -/
def route1391 : Chain :=
  ⟨⟨6870568402, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6870568402 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 5964358 (mod 8388608): B = 6870940498 (mod 9663676416), clock 30, endpoint 275458637 + 387420489 z. -/
def route1392 : Chain :=
  ⟨⟨6870940498, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6870940498 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 5964434 (mod 8388608): B = 6871028050 (mod 9663676416), clock 30, endpoint 275462147 + 387420489 z. -/
def route1393 : Chain :=
  ⟨⟨6871028050, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6871028050 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 5964519 (mod 8388608): B = 6871125970 (mod 9663676416), clock 30, endpoint 91822025 + 129140163 z. -/
def route1394 : Chain :=
  ⟨⟨6871125970, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6871125970 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 5964999 (mod 8388608): B = 6871678930 (mod 9663676416), clock 30, endpoint 91829414 + 129140163 z. -/
def route1395 : Chain :=
  ⟨⟨6871678930, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6871678930 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 5965113 (mod 8388608): B = 6871810258 (mod 9663676416), clock 30, endpoint 91831169 + 129140163 z. -/
def route1396 : Chain :=
  ⟨⟨6871810258, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6871810258 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 5965295 (mod 8388608): B = 6872019922 (mod 9663676416), clock 30, endpoint 30611324 + 43046721 z. -/
def route1397 : Chain :=
  ⟨⟨6872019922, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6872019922 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 5965797 (mod 8388608): B = 6872598226 (mod 9663676416), clock 30, endpoint 91841699 + 129140163 z. -/
def route1398 : Chain :=
  ⟨⟨6872598226, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6872598226 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 5967483 (mod 8388608): B = 6874540498 (mod 9663676416), clock 30, endpoint 91867655 + 129140163 z. -/
def route1399 : Chain :=
  ⟨⟨6874540498, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6874540498 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 5968622 (mod 8388608): B = 6875852626 (mod 9663676416), clock 30, endpoint 275655566 + 387420489 z. -/
def route1400 : Chain :=
  ⟨⟨6875852626, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6875852626 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 5968626 (mod 8388608): B = 6875857234 (mod 9663676416), clock 30, endpoint 826967252 + 1162261467 z. -/
def route1401 : Chain :=
  ⟨⟨6875857234, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6875857234 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 5968851 (mod 8388608): B = 6876116434 (mod 9663676416), clock 30, endpoint 91888715 + 129140163 z. -/
def route1402 : Chain :=
  ⟨⟨6876116434, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6876116434 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 5969154 (mod 8388608): B = 6876465490 (mod 9663676416), clock 30, endpoint 275680136 + 387420489 z. -/
def route1403 : Chain :=
  ⟨⟨6876465490, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6876465490 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 5969535 (mod 8388608): B = 6876904402 (mod 9663676416), clock 30, endpoint 91899245 + 129140163 z. -/
def route1404 : Chain :=
  ⟨⟨6876904402, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6876904402 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 5969766 (mod 8388608): B = 6877170514 (mod 9663676416), clock 30, endpoint 827125202 + 1162261467 z. -/
def route1405 : Chain :=
  ⟨⟨6877170514, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6877170514 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 5970230 (mod 8388608): B = 6877705042 (mod 9663676416), clock 30, endpoint 7444705403 + 10460353203 z. -/
def route1406 : Chain :=
  ⟨⟨6877705042, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6877705042 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 5970501 (mod 8388608): B = 6878017234 (mod 9663676416), clock 30, endpoint 10212680 + 14348907 z. -/
def route1407 : Chain :=
  ⟨⟨6878017234, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6878017234 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 5970533 (mod 8388608): B = 6878054098 (mod 9663676416), clock 30, endpoint 827231474 + 1162261467 z. -/
def route1408 : Chain :=
  ⟨⟨6878054098, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6878054098 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 5970552 (mod 8388608): B = 6878075986 (mod 9663676416), clock 30, endpoint 275744702 + 387420489 z. -/
def route1409 : Chain :=
  ⟨⟨6878075986, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6878075986 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 5970583 (mod 8388608): B = 6878111698 (mod 9663676416), clock 30, endpoint 2481715199 + 3486784401 z. -/
def route1410 : Chain :=
  ⟨⟨6878111698, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6878111698 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 5970853 (mod 8388608): B = 6878422738 (mod 9663676416), clock 30, endpoint 827275808 + 1162261467 z. -/
def route1411 : Chain :=
  ⟨⟨6878422738, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6878422738 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 5970927 (mod 8388608): B = 6878507986 (mod 9663676416), clock 30, endpoint 91920674 + 129140163 z. -/
def route1412 : Chain :=
  ⟨⟨6878507986, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6878507986 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 5971117 (mod 8388608): B = 6878726866 (mod 9663676416), clock 30, endpoint 91923599 + 129140163 z. -/
def route1413 : Chain :=
  ⟨⟨6878726866, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6878726866 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 5971123 (mod 8388608): B = 6878733778 (mod 9663676416), clock 30, endpoint 2481939650 + 3486784401 z. -/
def route1414 : Chain :=
  ⟨⟨6878733778, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6878733778 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 5971271 (mod 8388608): B = 6878904274 (mod 9663676416), clock 30, endpoint 827333723 + 1162261467 z. -/
def route1415 : Chain :=
  ⟨⟨6878904274, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6878904274 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 5971839 (mod 8388608): B = 6879558610 (mod 9663676416), clock 30, endpoint 91934714 + 129140163 z. -/
def route1416 : Chain :=
  ⟨⟨6879558610, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6879558610 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 5972011 (mod 8388608): B = 6879756754 (mod 9663676416), clock 30, endpoint 827436251 + 1162261467 z. -/
def route1417 : Chain :=
  ⟨⟨6879756754, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6879756754 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 5972031 (mod 8388608): B = 6879779794 (mod 9663676416), clock 30, endpoint 827439023 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨6879779794, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6879779794 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 5972103 (mod 8388608): B = 6879862738 (mod 9663676416), clock 30, endpoint 275816333 + 387420489 z. -/
def route1419 : Chain :=
  ⟨⟨6879862738, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6879862738 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 5972625 (mod 8388608): B = 6880464082 (mod 9663676416), clock 30, endpoint 275840441 + 387420489 z. -/
def route1420 : Chain :=
  ⟨⟨6880464082, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6880464082 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 5972934 (mod 8388608): B = 6880820050 (mod 9663676416), clock 30, endpoint 91951571 + 129140163 z. -/
def route1421 : Chain :=
  ⟨⟨6880820050, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6880820050 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 5973219 (mod 8388608): B = 6881148370 (mod 9663676416), clock 30, endpoint 275867876 + 387420489 z. -/
def route1422 : Chain :=
  ⟨⟨6881148370, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6881148370 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 5973494 (mod 8388608): B = 6881465170 (mod 9663676416), clock 30, endpoint 275880575 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨6881465170, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6881465170 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 5974414 (mod 8388608): B = 6882525010 (mod 9663676416), clock 30, endpoint 2483307578 + 3486784401 z. -/
def route1424 : Chain :=
  ⟨⟨6882525010, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6882525010 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 5974442 (mod 8388608): B = 6882557266 (mod 9663676416), clock 30, endpoint 2483319215 + 3486784401 z. -/
def route1425 : Chain :=
  ⟨⟨6882557266, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6882557266 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 5975074 (mod 8388608): B = 6883285330 (mod 9663676416), clock 30, endpoint 827860637 + 1162261467 z. -/
def route1426 : Chain :=
  ⟨⟨6883285330, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6883285330 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 5975903 (mod 8388608): B = 6884240338 (mod 9663676416), clock 30, endpoint 275991833 + 387420489 z. -/
def route1427 : Chain :=
  ⟨⟨6884240338, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6884240338 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 5976169 (mod 8388608): B = 6884546770 (mod 9663676416), clock 30, endpoint 276004118 + 387420489 z. -/
def route1428 : Chain :=
  ⟨⟨6884546770, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6884546770 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 5976390 (mod 8388608): B = 6884801362 (mod 9663676416), clock 30, endpoint 2484128918 + 3486784401 z. -/
def route1429 : Chain :=
  ⟨⟨6884801362, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6884801362 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 5976589 (mod 8388608): B = 6885030610 (mod 9663676416), clock 30, endpoint 92007839 + 129140163 z. -/
def route1430 : Chain :=
  ⟨⟨6885030610, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6885030610 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 5976747 (mod 8388608): B = 6885212626 (mod 9663676416), clock 30, endpoint 276030812 + 387420489 z. -/
def route1431 : Chain :=
  ⟨⟨6885212626, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6885212626 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 5977055 (mod 8388608): B = 6885567442 (mod 9663676416), clock 30, endpoint 828135110 + 1162261467 z. -/
def route1432 : Chain :=
  ⟨⟨6885567442, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6885567442 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 5977409 (mod 8388608): B = 6885975250 (mod 9663676416), clock 30, endpoint 828184157 + 1162261467 z. -/
def route1433 : Chain :=
  ⟨⟨6885975250, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6885975250 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 5977967 (mod 8388608): B = 6886618066 (mod 9663676416), clock 30, endpoint 828261470 + 1162261467 z. -/
def route1434 : Chain :=
  ⟨⟨6886618066, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6886618066 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 5978104 (mod 8388608): B = 6886775890 (mod 9663676416), clock 30, endpoint 828280451 + 1162261467 z. -/
def route1435 : Chain :=
  ⟨⟨6886775890, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6886775890 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 5978289 (mod 8388608): B = 6886989010 (mod 9663676416), clock 30, endpoint 828306083 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨6886989010, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6886989010 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 5978457 (mod 8388608): B = 6887182546 (mod 9663676416), clock 30, endpoint 276109787 + 387420489 z. -/
def route1437 : Chain :=
  ⟨⟨6887182546, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6887182546 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 5978647 (mod 8388608): B = 6887401426 (mod 9663676416), clock 30, endpoint 276118562 + 387420489 z. -/
def route1438 : Chain :=
  ⟨⟨6887401426, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6887401426 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 5978727 (mod 8388608): B = 6887493586 (mod 9663676416), clock 30, endpoint 828366770 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨6887493586, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6887493586 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 5978879 (mod 8388608): B = 6887668690 (mod 9663676416), clock 30, endpoint 828387830 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨6887668690, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6887668690 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 5979375 (mod 8388608): B = 6888240082 (mod 9663676416), clock 30, endpoint 276152186 + 387420489 z. -/
def route1441 : Chain :=
  ⟨⟨6888240082, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6888240082 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 5979742 (mod 8388608): B = 6888662866 (mod 9663676416), clock 30, endpoint 2485522199 + 3486784401 z. -/
def route1442 : Chain :=
  ⟨⟨6888662866, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6888662866 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 5979753 (mod 8388608): B = 6888675538 (mod 9663676416), clock 30, endpoint 828508925 + 1162261467 z. -/
def route1443 : Chain :=
  ⟨⟨6888675538, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6888675538 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 5980109 (mod 8388608): B = 6889085650 (mod 9663676416), clock 30, endpoint 92062028 + 129140163 z. -/
def route1444 : Chain :=
  ⟨⟨6889085650, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6889085650 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 5980579 (mod 8388608): B = 6889627090 (mod 9663676416), clock 30, endpoint 92069264 + 129140163 z. -/
def route1445 : Chain :=
  ⟨⟨6889627090, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6889627090 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 5980831 (mod 8388608): B = 6889917394 (mod 9663676416), clock 30, endpoint 92073143 + 129140163 z. -/
def route1446 : Chain :=
  ⟨⟨6889917394, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6889917394 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 5981140 (mod 8388608): B = 6890273362 (mod 9663676416), clock 30, endpoint 276233699 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨6890273362, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6890273362 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 5981521 (mod 8388608): B = 6890712274 (mod 9663676416), clock 30, endpoint 828753884 + 1162261467 z. -/
def route1448 : Chain :=
  ⟨⟨6890712274, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6890712274 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 5981573 (mod 8388608): B = 6890772178 (mod 9663676416), clock 30, endpoint 276253697 + 387420489 z. -/
def route1449 : Chain :=
  ⟨⟨6890772178, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6890772178 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 5981626 (mod 8388608): B = 6890833234 (mod 9663676416), clock 30, endpoint 2486305295 + 3486784401 z. -/
def route1450 : Chain :=
  ⟨⟨6890833234, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6890833234 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 5981775 (mod 8388608): B = 6891004882 (mod 9663676416), clock 30, endpoint 828789077 + 1162261467 z. -/
def route1451 : Chain :=
  ⟨⟨6891004882, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6891004882 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 5983000 (mod 8388608): B = 6892416082 (mod 9663676416), clock 30, endpoint 2486876408 + 3486784401 z. -/
def route1452 : Chain :=
  ⟨⟨6892416082, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6892416082 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 5983527 (mod 8388608): B = 6893023186 (mod 9663676416), clock 30, endpoint 2487095462 + 3486784401 z. -/
def route1453 : Chain :=
  ⟨⟨6893023186, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6893023186 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 5983534 (mod 8388608): B = 6893031250 (mod 9663676416), clock 30, endpoint 276344264 + 387420489 z. -/
def route1454 : Chain :=
  ⟨⟨6893031250, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6893031250 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 5983626 (mod 8388608): B = 6893137234 (mod 9663676416), clock 30, endpoint 2487136610 + 3486784401 z. -/
def route1455 : Chain :=
  ⟨⟨6893137234, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6893137234 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 5983909 (mod 8388608): B = 6893463250 (mod 9663676416), clock 30, endpoint 92120528 + 129140163 z. -/
def route1456 : Chain :=
  ⟨⟨6893463250, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6893463250 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 5984169 (mod 8388608): B = 6893762770 (mod 9663676416), clock 30, endpoint 829120772 + 1162261467 z. -/
def route1457 : Chain :=
  ⟨⟨6893762770, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6893762770 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 5984264 (mod 8388608): B = 6893872210 (mod 9663676416), clock 30, endpoint 276377978 + 387420489 z. -/
def route1458 : Chain :=
  ⟨⟨6893872210, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6893872210 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 5984659 (mod 8388608): B = 6894327250 (mod 9663676416), clock 30, endpoint 276396221 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨6894327250, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6894327250 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 5984905 (mod 8388608): B = 6894610642 (mod 9663676416), clock 30, endpoint 92135861 + 129140163 z. -/
def route1460 : Chain :=
  ⟨⟨6894610642, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6894610642 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 5984997 (mod 8388608): B = 6894716626 (mod 9663676416), clock 30, endpoint 829235495 + 1162261467 z. -/
def route1461 : Chain :=
  ⟨⟨6894716626, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6894716626 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 5985282 (mod 8388608): B = 6895044946 (mod 9663676416), clock 30, endpoint 276424994 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨6895044946, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6895044946 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 5985480 (mod 8388608): B = 6895273042 (mod 9663676416), clock 30, endpoint 276434138 + 387420489 z. -/
def route1463 : Chain :=
  ⟨⟨6895273042, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6895273042 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 5985588 (mod 8388608): B = 6895397458 (mod 9663676416), clock 30, endpoint 92146376 + 129140163 z. -/
def route1464 : Chain :=
  ⟨⟨6895397458, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6895397458 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 5985619 (mod 8388608): B = 6895433170 (mod 9663676416), clock 30, endpoint 92146853 + 129140163 z. -/
def route1465 : Chain :=
  ⟨⟨6895433170, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6895433170 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 5985624 (mod 8388608): B = 6895438930 (mod 9663676416), clock 30, endpoint 276440789 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨6895438930, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6895438930 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 5985720 (mod 8388608): B = 6895549522 (mod 9663676416), clock 30, endpoint 7464020987 + 10460353203 z. -/
def route1467 : Chain :=
  ⟨⟨6895549522, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6895549522 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 5985930 (mod 8388608): B = 6895791442 (mod 9663676416), clock 30, endpoint 92151641 + 129140163 z. -/
def route1468 : Chain :=
  ⟨⟨6895791442, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6895791442 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 5985936 (mod 8388608): B = 6895798354 (mod 9663676416), clock 30, endpoint 276455198 + 387420489 z. -/
def route1469 : Chain :=
  ⟨⟨6895798354, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6895798354 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 5986419 (mod 8388608): B = 6896354770 (mod 9663676416), clock 30, endpoint 829432514 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨6896354770, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6896354770 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 5986533 (mod 8388608): B = 6896486098 (mod 9663676416), clock 30, endpoint 829448309 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨6896486098, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6896486098 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 5986612 (mod 8388608): B = 6896577106 (mod 9663676416), clock 30, endpoint 276486419 + 387420489 z. -/
def route1472 : Chain :=
  ⟨⟨6896577106, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6896577106 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 5986727 (mod 8388608): B = 6896709586 (mod 9663676416), clock 30, endpoint 2488425563 + 3486784401 z. -/
def route1473 : Chain :=
  ⟨⟨6896709586, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6896709586 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 5987312 (mod 8388608): B = 6897383506 (mod 9663676416), clock 30, endpoint 92172917 + 129140163 z. -/
def route1474 : Chain :=
  ⟨⟨6897383506, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6897383506 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 5987673 (mod 8388608): B = 6897799378 (mod 9663676416), clock 30, endpoint 829606259 + 1162261467 z. -/
def route1475 : Chain :=
  ⟨⟨6897799378, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6897799378 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 5987984 (mod 8388608): B = 6898157650 (mod 9663676416), clock 30, endpoint 829649348 + 1162261467 z. -/
def route1476 : Chain :=
  ⟨⟨6898157650, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6898157650 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 5988117 (mod 8388608): B = 6898310866 (mod 9663676416), clock 30, endpoint 92185310 + 129140163 z. -/
def route1477 : Chain :=
  ⟨⟨6898310866, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6898310866 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 5988766 (mod 8388608): B = 6899058514 (mod 9663676416), clock 30, endpoint 92195300 + 129140163 z. -/
def route1478 : Chain :=
  ⟨⟨6899058514, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6899058514 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 5988962 (mod 8388608): B = 6899284306 (mod 9663676416), clock 30, endpoint 829784852 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨6899284306, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6899284306 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 5989016 (mod 8388608): B = 6899346514 (mod 9663676416), clock 30, endpoint 829792334 + 1162261467 z. -/
def route1480 : Chain :=
  ⟨⟨6899346514, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6899346514 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 5989208 (mod 8388608): B = 6899567698 (mod 9663676416), clock 30, endpoint 829818938 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨6899567698, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6899567698 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 5989789 (mod 8388608): B = 6900237010 (mod 9663676416), clock 30, endpoint 276633146 + 387420489 z. -/
def route1482 : Chain :=
  ⟨⟨6900237010, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6900237010 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 5989814 (mod 8388608): B = 6900265810 (mod 9663676416), clock 30, endpoint 829902899 + 1162261467 z. -/
def route1483 : Chain :=
  ⟨⟨6900265810, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6900265810 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 5989830 (mod 8388608): B = 6900284242 (mod 9663676416), clock 30, endpoint 92211680 + 129140163 z. -/
def route1484 : Chain :=
  ⟨⟨6900284242, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6900284242 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 5990018 (mod 8388608): B = 6900500818 (mod 9663676416), clock 30, endpoint 2489793491 + 3486784401 z. -/
def route1485 : Chain :=
  ⟨⟨6900500818, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6900500818 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 5990455 (mod 8388608): B = 6901004242 (mod 9663676416), clock 30, endpoint 7469925401 + 10460353203 z. -/
def route1486 : Chain :=
  ⟨⟨6901004242, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6901004242 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 5990806 (mod 8388608): B = 6901408594 (mod 9663676416), clock 30, endpoint 2490121028 + 3486784401 z. -/
def route1487 : Chain :=
  ⟨⟨6901408594, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6901408594 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 5991203 (mod 8388608): B = 6901865938 (mod 9663676416), clock 30, endpoint 276698450 + 387420489 z. -/
def route1488 : Chain :=
  ⟨⟨6901865938, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6901865938 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 5991312 (mod 8388608): B = 6901991506 (mod 9663676416), clock 30, endpoint 92234495 + 129140163 z. -/
def route1489 : Chain :=
  ⟨⟨6901991506, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6901991506 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 5991476 (mod 8388608): B = 6902180434 (mod 9663676416), clock 30, endpoint 830133173 + 1162261467 z. -/
def route1490 : Chain :=
  ⟨⟨6902180434, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6902180434 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 5991538 (mod 8388608): B = 6902251858 (mod 9663676416), clock 30, endpoint 2490425291 + 3486784401 z. -/
def route1491 : Chain :=
  ⟨⟨6902251858, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6902251858 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 5991898 (mod 8388608): B = 6902666578 (mod 9663676416), clock 30, endpoint 2490574925 + 3486784401 z. -/
def route1492 : Chain :=
  ⟨⟨6902666578, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6902666578 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 5991903 (mod 8388608): B = 6902672338 (mod 9663676416), clock 30, endpoint 2490577004 + 3486784401 z. -/
def route1493 : Chain :=
  ⟨⟨6902672338, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6902672338 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 5992185 (mod 8388608): B = 6902997202 (mod 9663676416), clock 30, endpoint 30749312 + 43046721 z. -/
def route1494 : Chain :=
  ⟨⟨6902997202, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6902997202 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 5992351 (mod 8388608): B = 6903188434 (mod 9663676416), clock 30, endpoint 276751469 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨6903188434, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6903188434 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 5992761 (mod 8388608): B = 6903660754 (mod 9663676416), clock 30, endpoint 276770405 + 387420489 z. -/
def route1496 : Chain :=
  ⟨⟨6903660754, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6903660754 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 5992792 (mod 8388608): B = 6903696466 (mod 9663676416), clock 30, endpoint 2490946526 + 3486784401 z. -/
def route1497 : Chain :=
  ⟨⟨6903696466, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6903696466 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 5993143 (mod 8388608): B = 6904100818 (mod 9663676416), clock 30, endpoint 830364140 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨6904100818, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6904100818 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 5993366 (mod 8388608): B = 6904357714 (mod 9663676416), clock 30, endpoint 830395037 + 1162261467 z. -/
def route1499 : Chain :=
  ⟨⟨6904357714, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6904357714 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 5993415 (mod 8388608): B = 6904414162 (mod 9663676416), clock 30, endpoint 276800609 + 387420489 z. -/
def route1500 : Chain :=
  ⟨⟨6904414162, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6904414162 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 5993457 (mod 8388608): B = 6904462546 (mod 9663676416), clock 30, endpoint 830407646 + 1162261467 z. -/
def route1501 : Chain :=
  ⟨⟨6904462546, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6904462546 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 5993478 (mod 8388608): B = 6904486738 (mod 9663676416), clock 30, endpoint 92267840 + 129140163 z. -/
def route1502 : Chain :=
  ⟨⟨6904486738, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6904486738 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 5993647 (mod 8388608): B = 6904681426 (mod 9663676416), clock 30, endpoint 7473905741 + 10460353203 z. -/
def route1503 : Chain :=
  ⟨⟨6904681426, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6904681426 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 5993784 (mod 8388608): B = 6904839250 (mod 9663676416), clock 30, endpoint 830452952 + 1162261467 z. -/
def route1504 : Chain :=
  ⟨⟨6904839250, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6904839250 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 5993799 (mod 8388608): B = 6904856530 (mod 9663676416), clock 30, endpoint 830455031 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨6904856530, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6904856530 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 5994181 (mod 8388608): B = 6905296594 (mod 9663676416), clock 30, endpoint 276835988 + 387420489 z. -/
def route1506 : Chain :=
  ⟨⟨6905296594, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6905296594 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 5994286 (mod 8388608): B = 6905417554 (mod 9663676416), clock 30, endpoint 2491567514 + 3486784401 z. -/
def route1507 : Chain :=
  ⟨⟨6905417554, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6905417554 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 5994403 (mod 8388608): B = 6905552338 (mod 9663676416), clock 30, endpoint 276846239 + 387420489 z. -/
def route1508 : Chain :=
  ⟨⟨6905552338, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6905552338 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 5994730 (mod 8388608): B = 6905929042 (mod 9663676416), clock 30, endpoint 276861341 + 387420489 z. -/
def route1509 : Chain :=
  ⟨⟨6905929042, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6905929042 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 5995239 (mod 8388608): B = 6906515410 (mod 9663676416), clock 30, endpoint 276884849 + 387420489 z. -/
def route1510 : Chain :=
  ⟨⟨6906515410, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6906515410 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 5995713 (mod 8388608): B = 6907061458 (mod 9663676416), clock 30, endpoint 92302247 + 129140163 z. -/
def route1511 : Chain :=
  ⟨⟨6907061458, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6907061458 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 5996777 (mod 8388608): B = 6908287186 (mod 9663676416), clock 30, endpoint 92318627 + 129140163 z. -/
def route1512 : Chain :=
  ⟨⟨6908287186, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6908287186 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 5997765 (mod 8388608): B = 6909425362 (mod 9663676416), clock 30, endpoint 92333837 + 129140163 z. -/
def route1513 : Chain :=
  ⟨⟨6909425362, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6909425362 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 5998321 (mod 8388608): B = 6910065874 (mod 9663676416), clock 30, endpoint 831081566 + 1162261467 z. -/
def route1514 : Chain :=
  ⟨⟨6910065874, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6910065874 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 5998363 (mod 8388608): B = 6910114258 (mod 9663676416), clock 30, endpoint 277029128 + 387420489 z. -/
def route1515 : Chain :=
  ⟨⟨6910114258, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6910114258 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 5998487 (mod 8388608): B = 6910257106 (mod 9663676416), clock 30, endpoint 92344952 + 129140163 z. -/
def route1516 : Chain :=
  ⟨⟨6910257106, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6910257106 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 5998715 (mod 8388608): B = 6910519762 (mod 9663676416), clock 30, endpoint 92348462 + 129140163 z. -/
def route1517 : Chain :=
  ⟨⟨6910519762, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6910519762 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 5998727 (mod 8388608): B = 6910533586 (mod 9663676416), clock 30, endpoint 277045940 + 387420489 z. -/
def route1518 : Chain :=
  ⟨⟨6910533586, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6910533586 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 5998865 (mod 8388608): B = 6910692562 (mod 9663676416), clock 30, endpoint 2493470810 + 3486784401 z. -/
def route1519 : Chain :=
  ⟨⟨6910692562, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6910692562 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 5999525 (mod 8388608): B = 6911452882 (mod 9663676416), clock 30, endpoint 831248381 + 1162261467 z. -/
def route1520 : Chain :=
  ⟨⟨6911452882, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6911452882 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 5999822 (mod 8388608): B = 6911795026 (mod 9663676416), clock 30, endpoint 277096511 + 387420489 z. -/
def route1521 : Chain :=
  ⟨⟨6911795026, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6911795026 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 5999867 (mod 8388608): B = 6911846866 (mod 9663676416), clock 30, endpoint 277098590 + 387420489 z. -/
def route1522 : Chain :=
  ⟨⟨6911846866, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6911846866 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 6000014 (mod 8388608): B = 6912016210 (mod 9663676416), clock 30, endpoint 831316133 + 1162261467 z. -/
def route1523 : Chain :=
  ⟨⟨6912016210, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6912016210 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 6000037 (mod 8388608): B = 6912042706 (mod 9663676416), clock 30, endpoint 30789605 + 43046721 z. -/
def route1524 : Chain :=
  ⟨⟨6912042706, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6912042706 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 6000340 (mod 8388608): B = 6912391762 (mod 9663676416), clock 30, endpoint 831361301 + 1162261467 z. -/
def route1525 : Chain :=
  ⟨⟨6912391762, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6912391762 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 6001006 (mod 8388608): B = 6913158994 (mod 9663676416), clock 30, endpoint 2494360730 + 3486784401 z. -/
def route1526 : Chain :=
  ⟨⟨6913158994, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6913158994 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 6001076 (mod 8388608): B = 6913239634 (mod 9663676416), clock 30, endpoint 277154426 + 387420489 z. -/
def route1527 : Chain :=
  ⟨⟨6913239634, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6913239634 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 6001109 (mod 8388608): B = 6913277650 (mod 9663676416), clock 30, endpoint 92385317 + 129140163 z. -/
def route1528 : Chain :=
  ⟨⟨6913277650, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6913277650 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 6001190 (mod 8388608): B = 6913370962 (mod 9663676416), clock 30, endpoint 277159691 + 387420489 z. -/
def route1529 : Chain :=
  ⟨⟨6913370962, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6913370962 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 6001235 (mod 8388608): B = 6913422802 (mod 9663676416), clock 30, endpoint 277161770 + 387420489 z. -/
def route1530 : Chain :=
  ⟨⟨6913422802, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6913422802 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 6001541 (mod 8388608): B = 6913775314 (mod 9663676416), clock 30, endpoint 92391968 + 129140163 z. -/
def route1531 : Chain :=
  ⟨⟨6913775314, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6913775314 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 6001874 (mod 8388608): B = 6914158930 (mod 9663676416), clock 30, endpoint 277191281 + 387420489 z. -/
def route1532 : Chain :=
  ⟨⟨6914158930, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6914158930 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 6002147 (mod 8388608): B = 6914473426 (mod 9663676416), clock 30, endpoint 2494835012 + 3486784401 z. -/
def route1533 : Chain :=
  ⟨⟨6914473426, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6914473426 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 6003018 (mod 8388608): B = 6915476818 (mod 9663676416), clock 30, endpoint 831732344 + 1162261467 z. -/
def route1534 : Chain :=
  ⟨⟨6915476818, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6915476818 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 6003496 (mod 8388608): B = 6916027474 (mod 9663676416), clock 30, endpoint 92422064 + 129140163 z. -/
def route1535 : Chain :=
  ⟨⟨6916027474, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6916027474 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 6003782 (mod 8388608): B = 6916356946 (mod 9663676416), clock 30, endpoint 277279400 + 387420489 z. -/
def route1536 : Chain :=
  ⟨⟨6916356946, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6916356946 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 6003934 (mod 8388608): B = 6916532050 (mod 9663676416), clock 30, endpoint 277286420 + 387420489 z. -/
def route1537 : Chain :=
  ⟨⟨6916532050, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6916532050 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 6004696 (mod 8388608): B = 6917409874 (mod 9663676416), clock 30, endpoint 831964835 + 1162261467 z. -/
def route1538 : Chain :=
  ⟨⟨6917409874, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6917409874 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 6005038 (mod 8388608): B = 6917803858 (mod 9663676416), clock 30, endpoint 832012220 + 1162261467 z. -/
def route1539 : Chain :=
  ⟨⟨6917803858, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6917803858 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 6005210 (mod 8388608): B = 6918002002 (mod 9663676416), clock 30, endpoint 2496108152 + 3486784401 z. -/
def route1540 : Chain :=
  ⟨⟨6918002002, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6918002002 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 6005304 (mod 8388608): B = 6918110290 (mod 9663676416), clock 30, endpoint 832049075 + 1162261467 z. -/
def route1541 : Chain :=
  ⟨⟨6918110290, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6918110290 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 6005496 (mod 8388608): B = 6918331474 (mod 9663676416), clock 30, endpoint 832075679 + 1162261467 z. -/
def route1542 : Chain :=
  ⟨⟨6918331474, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6918331474 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 6005926 (mod 8388608): B = 6918826834 (mod 9663676416), clock 30, endpoint 2496405764 + 3486784401 z. -/
def route1543 : Chain :=
  ⟨⟨6918826834, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6918826834 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 6006800 (mod 8388608): B = 6919833682 (mod 9663676416), clock 30, endpoint 2496769049 + 3486784401 z. -/
def route1544 : Chain :=
  ⟨⟨6919833682, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6919833682 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 6007334 (mod 8388608): B = 6920448850 (mod 9663676416), clock 30, endpoint 92481149 + 129140163 z. -/
def route1545 : Chain :=
  ⟨⟨6920448850, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6920448850 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 6008063 (mod 8388608): B = 6921288658 (mod 9663676416), clock 30, endpoint 832431341 + 1162261467 z. -/
def route1546 : Chain :=
  ⟨⟨6921288658, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6921288658 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 6008453 (mod 8388608): B = 6921737938 (mod 9663676416), clock 30, endpoint 7492368395 + 10460353203 z. -/
def route1547 : Chain :=
  ⟨⟨6921737938, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6921737938 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 6008459 (mod 8388608): B = 6921744850 (mod 9663676416), clock 30, endpoint 30832823 + 43046721 z. -/
def route1548 : Chain :=
  ⟨⟨6921744850, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6921744850 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 6009201 (mod 8388608): B = 6922599634 (mod 9663676416), clock 30, endpoint 277529672 + 387420489 z. -/
def route1549 : Chain :=
  ⟨⟨6922599634, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6922599634 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 6009208 (mod 8388608): B = 6922607698 (mod 9663676416), clock 30, endpoint 277529996 + 387420489 z. -/
def route1550 : Chain :=
  ⟨⟨6922607698, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6922607698 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 6009247 (mod 8388608): B = 6922652626 (mod 9663676416), clock 30, endpoint 277531796 + 387420489 z. -/
def route1551 : Chain :=
  ⟨⟨6922652626, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6922652626 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 6009502 (mod 8388608): B = 6922946386 (mod 9663676416), clock 30, endpoint 832630718 + 1162261467 z. -/
def route1552 : Chain :=
  ⟨⟨6922946386, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6922946386 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 6009652 (mod 8388608): B = 6923119186 (mod 9663676416), clock 30, endpoint 92516834 + 129140163 z. -/
def route1553 : Chain :=
  ⟨⟨6923119186, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6923119186 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 6009806 (mod 8388608): B = 6923296594 (mod 9663676416), clock 30, endpoint 832672838 + 1162261467 z. -/
def route1554 : Chain :=
  ⟨⟨6923296594, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6923296594 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 6009920 (mod 8388608): B = 6923427922 (mod 9663676416), clock 30, endpoint 832688633 + 1162261467 z. -/
def route1555 : Chain :=
  ⟨⟨6923427922, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6923427922 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 6010201 (mod 8388608): B = 6923751634 (mod 9663676416), clock 30, endpoint 832727567 + 1162261467 z. -/
def route1556 : Chain :=
  ⟨⟨6923751634, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6923751634 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 6010311 (mod 8388608): B = 6923878354 (mod 9663676416), clock 30, endpoint 277580936 + 387420489 z. -/
def route1557 : Chain :=
  ⟨⟨6923878354, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6923878354 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 6010790 (mod 8388608): B = 6924430162 (mod 9663676416), clock 30, endpoint 277603058 + 387420489 z. -/
def route1558 : Chain :=
  ⟨⟨6924430162, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6924430162 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 6011469 (mod 8388608): B = 6925212370 (mod 9663676416), clock 30, endpoint 92544806 + 129140163 z. -/
def route1559 : Chain :=
  ⟨⟨6925212370, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6925212370 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 6011583 (mod 8388608): B = 6925343698 (mod 9663676416), clock 30, endpoint 92546561 + 129140163 z. -/
def route1560 : Chain :=
  ⟨⟨6925343698, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6925343698 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 6012702 (mod 8388608): B = 6926632786 (mod 9663676416), clock 30, endpoint 7497666767 + 10460353203 z. -/
def route1561 : Chain :=
  ⟨⟨6926632786, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6926632786 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 6013255 (mod 8388608): B = 6927269842 (mod 9663676416), clock 30, endpoint 92572301 + 129140163 z. -/
def route1562 : Chain :=
  ⟨⟨6927269842, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6927269842 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 6013863 (mod 8388608): B = 6927970258 (mod 9663676416), clock 30, endpoint 92581661 + 129140163 z. -/
def route1563 : Chain :=
  ⟨⟨6927970258, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6927970258 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 6013999 (mod 8388608): B = 6928126930 (mod 9663676416), clock 30, endpoint 833253788 + 1162261467 z. -/
def route1564 : Chain :=
  ⟨⟨6928126930, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6928126930 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 6014035 (mod 8388608): B = 6928168402 (mod 9663676416), clock 30, endpoint 277752926 + 387420489 z. -/
def route1565 : Chain :=
  ⟨⟨6928168402, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6928168402 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 6014499 (mod 8388608): B = 6928702930 (mod 9663676416), clock 30, endpoint 277774355 + 387420489 z. -/
def route1566 : Chain :=
  ⟨⟨6928702930, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6928702930 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 6014744 (mod 8388608): B = 6928985170 (mod 9663676416), clock 30, endpoint 833357009 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨6928985170, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6928985170 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 6015297 (mod 8388608): B = 6929622226 (mod 9663676416), clock 30, endpoint 277811210 + 387420489 z. -/
def route1568 : Chain :=
  ⟨⟨6929622226, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6929622226 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 6015345 (mod 8388608): B = 6929677522 (mod 9663676416), clock 30, endpoint 92604476 + 129140163 z. -/
def route1569 : Chain :=
  ⟨⟨6929677522, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6929677522 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 6015364 (mod 8388608): B = 6929699410 (mod 9663676416), clock 30, endpoint 277814306 + 387420489 z. -/
def route1570 : Chain :=
  ⟨⟨6929699410, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6929699410 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 6015442 (mod 8388608): B = 6929789266 (mod 9663676416), clock 30, endpoint 2500361156 + 3486784401 z. -/
def route1571 : Chain :=
  ⟨⟨6929789266, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6929789266 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 6015763 (mod 8388608): B = 6930159058 (mod 9663676416), clock 30, endpoint 92610911 + 129140163 z. -/
def route1572 : Chain :=
  ⟨⟨6930159058, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6930159058 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 6015960 (mod 8388608): B = 6930386002 (mod 9663676416), clock 30, endpoint 833525489 + 1162261467 z. -/
def route1573 : Chain :=
  ⟨⟨6930386002, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6930386002 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 6016020 (mod 8388608): B = 6930455122 (mod 9663676416), clock 30, endpoint 833533802 + 1162261467 z. -/
def route1574 : Chain :=
  ⟨⟨6930455122, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6930455122 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 6016325 (mod 8388608): B = 6930806482 (mod 9663676416), clock 30, endpoint 30873188 + 43046721 z. -/
def route1575 : Chain :=
  ⟨⟨6930806482, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6930806482 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 6016650 (mod 8388608): B = 6931180882 (mod 9663676416), clock 30, endpoint 277873697 + 387420489 z. -/
def route1576 : Chain :=
  ⟨⟨6931180882, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6931180882 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 6017334 (mod 8388608): B = 6931968850 (mod 9663676416), clock 30, endpoint 277905287 + 387420489 z. -/
def route1577 : Chain :=
  ⟨⟨6931968850, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6931968850 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 6017395 (mod 8388608): B = 6932039122 (mod 9663676416), clock 30, endpoint 2501172938 + 3486784401 z. -/
def route1578 : Chain :=
  ⟨⟨6932039122, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6932039122 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 6017490 (mod 8388608): B = 6932148562 (mod 9663676416), clock 30, endpoint 833737475 + 1162261467 z. -/
def route1579 : Chain :=
  ⟨⟨6932148562, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6932148562 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 6017969 (mod 8388608): B = 6932700370 (mod 9663676416), clock 30, endpoint 833803841 + 1162261467 z. -/
def route1580 : Chain :=
  ⟨⟨6932700370, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6932700370 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 6018621 (mod 8388608): B = 6933451474 (mod 9663676416), clock 30, endpoint 92654909 + 129140163 z. -/
def route1581 : Chain :=
  ⟨⟨6933451474, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6933451474 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 6018717 (mod 8388608): B = 6933562066 (mod 9663676416), clock 30, endpoint 277969160 + 387420489 z. -/
def route1582 : Chain :=
  ⟨⟨6933562066, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6933562066 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 6019221 (mod 8388608): B = 6934142674 (mod 9663676416), clock 30, endpoint 92664146 + 129140163 z. -/
def route1583 : Chain :=
  ⟨⟨6934142674, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6934142674 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 6019479 (mod 8388608): B = 6934439890 (mod 9663676416), clock 30, endpoint 834013055 + 1162261467 z. -/
def route1584 : Chain :=
  ⟨⟨6934439890, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6934439890 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 6019525 (mod 8388608): B = 6934492882 (mod 9663676416), clock 30, endpoint 92668826 + 129140163 z. -/
def route1585 : Chain :=
  ⟨⟨6934492882, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6934492882 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 6019632 (mod 8388608): B = 6934616146 (mod 9663676416), clock 30, endpoint 92670473 + 129140163 z. -/
def route1586 : Chain :=
  ⟨⟨6934616146, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6934616146 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 6020186 (mod 8388608): B = 6935254354 (mod 9663676416), clock 30, endpoint 834111011 + 1162261467 z. -/
def route1587 : Chain :=
  ⟨⟨6935254354, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6935254354 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 6020336 (mod 8388608): B = 6935427154 (mod 9663676416), clock 30, endpoint 30893771 + 43046721 z. -/
def route1588 : Chain :=
  ⟨⟨6935427154, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6935427154 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 6020930 (mod 8388608): B = 6936111442 (mod 9663676416), clock 30, endpoint 834214094 + 1162261467 z. -/
def route1589 : Chain :=
  ⟨⟨6936111442, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6936111442 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 6020946 (mod 8388608): B = 6936129874 (mod 9663676416), clock 30, endpoint 834216311 + 1162261467 z. -/
def route1590 : Chain :=
  ⟨⟨6936129874, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6936129874 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 6021422 (mod 8388608): B = 6936678226 (mod 9663676416), clock 30, endpoint 2502846785 + 3486784401 z. -/
def route1591 : Chain :=
  ⟨⟨6936678226, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6936678226 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 6021454 (mod 8388608): B = 6936715090 (mod 9663676416), clock 30, endpoint 2502860087 + 3486784401 z. -/
def route1592 : Chain :=
  ⟨⟨6936715090, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6936715090 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 6021556 (mod 8388608): B = 6936832594 (mod 9663676416), clock 30, endpoint 834300830 + 1162261467 z. -/
def route1593 : Chain :=
  ⟨⟨6936832594, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6936832594 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 6021682 (mod 8388608): B = 6936977746 (mod 9663676416), clock 30, endpoint 2502954857 + 3486784401 z. -/
def route1594 : Chain :=
  ⟨⟨6936977746, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6936977746 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 6021688 (mod 8388608): B = 6936984658 (mod 9663676416), clock 30, endpoint 2502957350 + 3486784401 z. -/
def route1595 : Chain :=
  ⟨⟨6936984658, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6936984658 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 6021950 (mod 8388608): B = 6937286482 (mod 9663676416), clock 30, endpoint 92706158 + 129140163 z. -/
def route1596 : Chain :=
  ⟨⟨6937286482, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6937286482 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 6022575 (mod 8388608): B = 6938006482 (mod 9663676416), clock 30, endpoint 7509978119 + 10460353203 z. -/
def route1597 : Chain :=
  ⟨⟨6938006482, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6938006482 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 6023019 (mod 8388608): B = 6938517970 (mod 9663676416), clock 30, endpoint 278167844 + 387420489 z. -/
def route1598 : Chain :=
  ⟨⟨6938517970, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6938517970 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 6023122 (mod 8388608): B = 6938636626 (mod 9663676416), clock 30, endpoint 2503553402 + 3486784401 z. -/
def route1599 : Chain :=
  ⟨⟨6938636626, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6938636626 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 6024197 (mod 8388608): B = 6939875026 (mod 9663676416), clock 30, endpoint 278222249 + 387420489 z. -/
def route1600 : Chain :=
  ⟨⟨6939875026, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6939875026 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 6024433 (mod 8388608): B = 6940146898 (mod 9663676416), clock 30, endpoint 278233148 + 387420489 z. -/
def route1601 : Chain :=
  ⟨⟨6940146898, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6940146898 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 6024633 (mod 8388608): B = 6940377298 (mod 9663676416), clock 30, endpoint 30915821 + 43046721 z. -/
def route1602 : Chain :=
  ⟨⟨6940377298, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6940377298 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 6024767 (mod 8388608): B = 6940531666 (mod 9663676416), clock 30, endpoint 278248574 + 387420489 z. -/
def route1603 : Chain :=
  ⟨⟨6940531666, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6940531666 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 6025106 (mod 8388608): B = 6940922194 (mod 9663676416), clock 30, endpoint 834792689 + 1162261467 z. -/
def route1604 : Chain :=
  ⟨⟨6940922194, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6940922194 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 6025140 (mod 8388608): B = 6940961362 (mod 9663676416), clock 30, endpoint 2504392202 + 3486784401 z. -/
def route1605 : Chain :=
  ⟨⟨6940961362, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6940961362 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 6025171 (mod 8388608): B = 6940997074 (mod 9663676416), clock 30, endpoint 834801695 + 1162261467 z. -/
def route1606 : Chain :=
  ⟨⟨6940997074, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6940997074 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 6025193 (mod 8388608): B = 6941022418 (mod 9663676416), clock 30, endpoint 278268248 + 387420489 z. -/
def route1607 : Chain :=
  ⟨⟨6941022418, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6941022418 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 6025267 (mod 8388608): B = 6941107666 (mod 9663676416), clock 30, endpoint 2504444987 + 3486784401 z. -/
def route1608 : Chain :=
  ⟨⟨6941107666, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6941107666 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 6025535 (mod 8388608): B = 6941416402 (mod 9663676416), clock 30, endpoint 278284043 + 387420489 z. -/
def route1609 : Chain :=
  ⟨⟨6941416402, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6941416402 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 6025901 (mod 8388608): B = 6941838034 (mod 9663676416), clock 30, endpoint 30922328 + 43046721 z. -/
def route1610 : Chain :=
  ⟨⟨6941838034, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6941838034 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 6025991 (mod 8388608): B = 6941941714 (mod 9663676416), clock 30, endpoint 278305103 + 387420489 z. -/
def route1611 : Chain :=
  ⟨⟨6941941714, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6941941714 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 6026375 (mod 8388608): B = 6942384082 (mod 9663676416), clock 30, endpoint 834968513 + 1162261467 z. -/
def route1612 : Chain :=
  ⟨⟨6942384082, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6942384082 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 6026702 (mod 8388608): B = 6942760786 (mod 9663676416), clock 30, endpoint 835013819 + 1162261467 z. -/
def route1613 : Chain :=
  ⟨⟨6942760786, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6942760786 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 6026743 (mod 8388608): B = 6942808018 (mod 9663676416), clock 30, endpoint 278339834 + 387420489 z. -/
def route1614 : Chain :=
  ⟨⟨6942808018, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6942808018 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 6026782 (mod 8388608): B = 6942852946 (mod 9663676416), clock 30, endpoint 2505074708 + 3486784401 z. -/
def route1615 : Chain :=
  ⟨⟨6942852946, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6942852946 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 6026888 (mod 8388608): B = 6942975058 (mod 9663676416), clock 30, endpoint 278346530 + 387420489 z. -/
def route1616 : Chain :=
  ⟨⟨6942975058, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6942975058 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 6027093 (mod 8388608): B = 6943211218 (mod 9663676416), clock 30, endpoint 278355998 + 387420489 z. -/
def route1617 : Chain :=
  ⟨⟨6943211218, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6943211218 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 6027994 (mod 8388608): B = 6944249170 (mod 9663676416), clock 30, endpoint 2505578483 + 3486784401 z. -/
def route1618 : Chain :=
  ⟨⟨6944249170, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6944249170 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 6028213 (mod 8388608): B = 6944501458 (mod 9663676416), clock 30, endpoint 92802575 + 129140163 z. -/
def route1619 : Chain :=
  ⟨⟨6944501458, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6944501458 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 6028293 (mod 8388608): B = 6944593618 (mod 9663676416), clock 30, endpoint 835234256 + 1162261467 z. -/
def route1620 : Chain :=
  ⟨⟨6944593618, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6944593618 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 6028441 (mod 8388608): B = 6944764114 (mod 9663676416), clock 30, endpoint 92806085 + 129140163 z. -/
def route1621 : Chain :=
  ⟨⟨6944764114, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6944764114 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 6028461 (mod 8388608): B = 6944787154 (mod 9663676416), clock 30, endpoint 278419178 + 387420489 z. -/
def route1622 : Chain :=
  ⟨⟨6944787154, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6944787154 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 6028959 (mod 8388608): B = 6945360850 (mod 9663676416), clock 30, endpoint 835326533 + 1162261467 z. -/
def route1623 : Chain :=
  ⟨⟨6945360850, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6945360850 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 6029525 (mod 8388608): B = 6946012882 (mod 9663676416), clock 30, endpoint 278468318 + 387420489 z. -/
def route1624 : Chain :=
  ⟨⟨6946012882, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6946012882 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 6029929 (mod 8388608): B = 6946478290 (mod 9663676416), clock 30, endpoint 835460927 + 1162261467 z. -/
def route1625 : Chain :=
  ⟨⟨6946478290, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6946478290 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 6030127 (mod 8388608): B = 6946706386 (mod 9663676416), clock 30, endpoint 92832041 + 129140163 z. -/
def route1626 : Chain :=
  ⟨⟨6946706386, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6946706386 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 6030327 (mod 8388608): B = 6946936786 (mod 9663676416), clock 30, endpoint 835516073 + 1162261467 z. -/
def route1627 : Chain :=
  ⟨⟨6946936786, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6946936786 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 6031954 (mod 8388608): B = 6948811090 (mod 9663676416), clock 30, endpoint 835741496 + 1162261467 z. -/
def route1628 : Chain :=
  ⟨⟨6948811090, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6948811090 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 6032279 (mod 8388608): B = 6949185490 (mod 9663676416), clock 30, endpoint 92865170 + 129140163 z. -/
def route1629 : Chain :=
  ⟨⟨6949185490, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6949185490 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 6032824 (mod 8388608): B = 6949813330 (mod 9663676416), clock 30, endpoint 278620679 + 387420489 z. -/
def route1630 : Chain :=
  ⟨⟨6949813330, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6949813330 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 6032835 (mod 8388608): B = 6949826002 (mod 9663676416), clock 30, endpoint 835863563 + 1162261467 z. -/
def route1631 : Chain :=
  ⟨⟨6949826002, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6949826002 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 6032887 (mod 8388608): B = 6949885906 (mod 9663676416), clock 30, endpoint 92874530 + 129140163 z. -/
def route1632 : Chain :=
  ⟨⟨6949885906, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6949885906 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 6033172 (mod 8388608): B = 6950214226 (mod 9663676416), clock 30, endpoint 835910252 + 1162261467 z. -/
def route1633 : Chain :=
  ⟨⟨6950214226, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6950214226 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 6033318 (mod 8388608): B = 6950382418 (mod 9663676416), clock 30, endpoint 278643494 + 387420489 z. -/
def route1634 : Chain :=
  ⟨⟨6950382418, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6950382418 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 6033322 (mod 8388608): B = 6950387026 (mod 9663676416), clock 30, endpoint 2507793104 + 3486784401 z. -/
def route1635 : Chain :=
  ⟨⟨6950387026, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6950387026 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 6033394 (mod 8388608): B = 6950469970 (mod 9663676416), clock 30, endpoint 278647004 + 387420489 z. -/
def route1636 : Chain :=
  ⟨⟨6950469970, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6950469970 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 6033861 (mod 8388608): B = 6951007954 (mod 9663676416), clock 30, endpoint 836005718 + 1162261467 z. -/
def route1637 : Chain :=
  ⟨⟨6951007954, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6951007954 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 6034078 (mod 8388608): B = 6951257938 (mod 9663676416), clock 30, endpoint 278678594 + 387420489 z. -/
def route1638 : Chain :=
  ⟨⟨6951257938, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6951257938 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 6034230 (mod 8388608): B = 6951433042 (mod 9663676416), clock 30, endpoint 278685614 + 387420489 z. -/
def route1639 : Chain :=
  ⟨⟨6951433042, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6951433042 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 6034344 (mod 8388608): B = 6951564370 (mod 9663676416), clock 30, endpoint 278690879 + 387420489 z. -/
def route1640 : Chain :=
  ⟨⟨6951564370, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6951564370 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 6034682 (mod 8388608): B = 6951953746 (mod 9663676416), clock 30, endpoint 836119466 + 1162261467 z. -/
def route1641 : Chain :=
  ⟨⟨6951953746, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6951953746 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 6034751 (mod 8388608): B = 6952033234 (mod 9663676416), clock 30, endpoint 836129027 + 1162261467 z. -/
def route1642 : Chain :=
  ⟨⟨6952033234, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6952033234 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 6035463 (mod 8388608): B = 6952853458 (mod 9663676416), clock 30, endpoint 836227676 + 1162261467 z. -/
def route1643 : Chain :=
  ⟨⟨6952853458, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6952853458 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 6035697 (mod 8388608): B = 6953123026 (mod 9663676416), clock 30, endpoint 278753366 + 387420489 z. -/
def route1644 : Chain :=
  ⟨⟨6953123026, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6953123026 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 6036115 (mod 8388608): B = 6953604562 (mod 9663676416), clock 30, endpoint 278772671 + 387420489 z. -/
def route1645 : Chain :=
  ⟨⟨6953604562, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6953604562 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 6036262 (mod 8388608): B = 6953773906 (mod 9663676416), clock 30, endpoint 92926487 + 129140163 z. -/
def route1646 : Chain :=
  ⟨⟨6953773906, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6953773906 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 6036307 (mod 8388608): B = 6953825746 (mod 9663676416), clock 30, endpoint 92927180 + 129140163 z. -/
def route1647 : Chain :=
  ⟨⟨6953825746, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6953825746 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 6036664 (mod 8388608): B = 6954237010 (mod 9663676416), clock 30, endpoint 836394077 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨6954237010, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6954237010 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 6036778 (mod 8388608): B = 6954368338 (mod 9663676416), clock 30, endpoint 836409872 + 1162261467 z. -/
def route1649 : Chain :=
  ⟨⟨6954368338, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6954368338 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 6036967 (mod 8388608): B = 6954586066 (mod 9663676416), clock 30, endpoint 92937341 + 129140163 z. -/
def route1650 : Chain :=
  ⟨⟨6954586066, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6954586066 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 6037234 (mod 8388608): B = 6954893650 (mod 9663676416), clock 30, endpoint 836473052 + 1162261467 z. -/
def route1651 : Chain :=
  ⟨⟨6954893650, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6954893650 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 6037331 (mod 8388608): B = 6955005394 (mod 9663676416), clock 30, endpoint 2509459481 + 3486784401 z. -/
def route1652 : Chain :=
  ⟨⟨6955005394, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6955005394 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 6037332 (mod 8388608): B = 6955006546 (mod 9663676416), clock 30, endpoint 836486630 + 1162261467 z. -/
def route1653 : Chain :=
  ⟨⟨6955006546, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6955006546 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 6037452 (mod 8388608): B = 6955144786 (mod 9663676416), clock 30, endpoint 278834420 + 387420489 z. -/
def route1654 : Chain :=
  ⟨⟨6955144786, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6955144786 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 6037573 (mod 8388608): B = 6955284178 (mod 9663676416), clock 30, endpoint 278840009 + 387420489 z. -/
def route1655 : Chain :=
  ⟨⟨6955284178, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6955284178 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 6037970 (mod 8388608): B = 6955741522 (mod 9663676416), clock 30, endpoint 2509725080 + 3486784401 z. -/
def route1656 : Chain :=
  ⟨⟨6955741522, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6955741522 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 6038499 (mod 8388608): B = 6956350930 (mod 9663676416), clock 30, endpoint 278882777 + 387420489 z. -/
def route1657 : Chain :=
  ⟨⟨6956350930, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6956350930 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 6038644 (mod 8388608): B = 6956517970 (mod 9663676416), clock 30, endpoint 2510005232 + 3486784401 z. -/
def route1658 : Chain :=
  ⟨⟨6956517970, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6956517970 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 6039428 (mod 8388608): B = 6957421138 (mod 9663676416), clock 30, endpoint 836777036 + 1162261467 z. -/
def route1659 : Chain :=
  ⟨⟨6957421138, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6957421138 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 6039718 (mod 8388608): B = 6957755218 (mod 9663676416), clock 30, endpoint 2510451650 + 3486784401 z. -/
def route1660 : Chain :=
  ⟨⟨6957755218, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6957755218 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 6039850 (mod 8388608): B = 6957907282 (mod 9663676416), clock 30, endpoint 2510506514 + 3486784401 z. -/
def route1661 : Chain :=
  ⟨⟨6957907282, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6957907282 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 6040383 (mod 8388608): B = 6958521298 (mod 9663676416), clock 30, endpoint 836909354 + 1162261467 z. -/
def route1662 : Chain :=
  ⟨⟨6958521298, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6958521298 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 6040425 (mod 8388608): B = 6958569682 (mod 9663676416), clock 30, endpoint 2510745518 + 3486784401 z. -/
def route1663 : Chain :=
  ⟨⟨6958569682, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6958569682 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 6040487 (mod 8388608): B = 6958641106 (mod 9663676416), clock 30, endpoint 92991530 + 129140163 z. -/
def route1664 : Chain :=
  ⟨⟨6958641106, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6958641106 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 6040594 (mod 8388608): B = 6958764370 (mod 9663676416), clock 30, endpoint 2510815763 + 3486784401 z. -/
def route1665 : Chain :=
  ⟨⟨6958764370, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6958764370 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 6040599 (mod 8388608): B = 6958770130 (mod 9663676416), clock 30, endpoint 278979761 + 387420489 z. -/
def route1666 : Chain :=
  ⟨⟨6958770130, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6958770130 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 6040938 (mod 8388608): B = 6959160658 (mod 9663676416), clock 30, endpoint 836986250 + 1162261467 z. -/
def route1667 : Chain :=
  ⟨⟨6959160658, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6959160658 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 6040987 (mod 8388608): B = 6959217106 (mod 9663676416), clock 30, endpoint 278997680 + 387420489 z. -/
def route1668 : Chain :=
  ⟨⟨6959217106, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6959217106 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 6041204 (mod 8388608): B = 6959467090 (mod 9663676416), clock 30, endpoint 837023105 + 1162261467 z. -/
def route1669 : Chain :=
  ⟨⟨6959467090, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6959467090 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 6041245 (mod 8388608): B = 6959514322 (mod 9663676416), clock 30, endpoint 279009596 + 387420489 z. -/
def route1670 : Chain :=
  ⟨⟨6959514322, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6959514322 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 6041328 (mod 8388608): B = 6959609938 (mod 9663676416), clock 30, endpoint 279013430 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨6959609938, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6959609938 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 6041751 (mod 8388608): B = 6960097234 (mod 9663676416), clock 30, endpoint 837098894 + 1162261467 z. -/
def route1672 : Chain :=
  ⟨⟨6960097234, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6960097234 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 6041959 (mod 8388608): B = 6960336850 (mod 9663676416), clock 30, endpoint 837127712 + 1162261467 z. -/
def route1673 : Chain :=
  ⟨⟨6960336850, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6960336850 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 6041967 (mod 8388608): B = 6960346066 (mod 9663676416), clock 30, endpoint 279042941 + 387420489 z. -/
def route1674 : Chain :=
  ⟨⟨6960346066, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6960346066 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 6042245 (mod 8388608): B = 6960666322 (mod 9663676416), clock 30, endpoint 837167339 + 1162261467 z. -/
def route1675 : Chain :=
  ⟨⟨6960666322, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6960666322 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 6042575 (mod 8388608): B = 6961046482 (mod 9663676416), clock 30, endpoint 279071021 + 387420489 z. -/
def route1676 : Chain :=
  ⟨⟨6961046482, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6961046482 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 6042762 (mod 8388608): B = 6961261906 (mod 9663676416), clock 30, endpoint 837238970 + 1162261467 z. -/
def route1677 : Chain :=
  ⟨⟨6961261906, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6961261906 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 6043098 (mod 8388608): B = 6961648978 (mod 9663676416), clock 30, endpoint 2511856568 + 3486784401 z. -/
def route1678 : Chain :=
  ⟨⟨6961648978, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6961648978 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 6043449 (mod 8388608): B = 6962053330 (mod 9663676416), clock 30, endpoint 279111386 + 387420489 z. -/
def route1679 : Chain :=
  ⟨⟨6962053330, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6962053330 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 6043478 (mod 8388608): B = 6962086738 (mod 9663676416), clock 30, endpoint 2512014518 + 3486784401 z. -/
def route1680 : Chain :=
  ⟨⟨6962086738, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6962086738 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 6044050 (mod 8388608): B = 6962745682 (mod 9663676416), clock 30, endpoint 279139142 + 387420489 z. -/
def route1681 : Chain :=
  ⟨⟨6962745682, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6962745682 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 6044419 (mod 8388608): B = 6963170770 (mod 9663676416), clock 30, endpoint 837468551 + 1162261467 z. -/
def route1682 : Chain :=
  ⟨⟨6963170770, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6963170770 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 6044615 (mod 8388608): B = 6963396562 (mod 9663676416), clock 30, endpoint 93055079 + 129140163 z. -/
def route1683 : Chain :=
  ⟨⟨6963396562, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6963396562 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 6044755 (mod 8388608): B = 6963557842 (mod 9663676416), clock 30, endpoint 279171704 + 387420489 z. -/
def route1684 : Chain :=
  ⟨⟨6963557842, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6963557842 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 6044911 (mod 8388608): B = 6963737554 (mod 9663676416), clock 30, endpoint 31019879 + 43046721 z. -/
def route1685 : Chain :=
  ⟨⟨6963737554, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6963737554 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 6044979 (mod 8388608): B = 6963815890 (mod 9663676416), clock 30, endpoint 837546140 + 1162261467 z. -/
def route1686 : Chain :=
  ⟨⟨6963815890, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6963815890 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 6045191 (mod 8388608): B = 6964060114 (mod 9663676416), clock 30, endpoint 837575513 + 1162261467 z. -/
def route1687 : Chain :=
  ⟨⟨6964060114, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6964060114 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 6045207 (mod 8388608): B = 6964078546 (mod 9663676416), clock 30, endpoint 837577730 + 1162261467 z. -/
def route1688 : Chain :=
  ⟨⟨6964078546, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6964078546 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 6045278 (mod 8388608): B = 6964160338 (mod 9663676416), clock 30, endpoint 7538288105 + 10460353203 z. -/
def route1689 : Chain :=
  ⟨⟨6964160338, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6964160338 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 6045869 (mod 8388608): B = 6964841170 (mod 9663676416), clock 30, endpoint 93074384 + 129140163 z. -/
def route1690 : Chain :=
  ⟨⟨6964841170, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6964841170 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 6046287 (mod 8388608): B = 6965322706 (mod 9663676416), clock 30, endpoint 93080819 + 129140163 z. -/
def route1691 : Chain :=
  ⟨⟨6965322706, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6965322706 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 6046583 (mod 8388608): B = 6965663698 (mod 9663676416), clock 30, endpoint 10342820 + 14348907 z. -/
def route1692 : Chain :=
  ⟨⟨6965663698, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6965663698 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 6046650 (mod 8388608): B = 6965740882 (mod 9663676416), clock 30, endpoint 2513332982 + 3486784401 z. -/
def route1693 : Chain :=
  ⟨⟨6965740882, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6965740882 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 6046895 (mod 8388608): B = 6966023122 (mod 9663676416), clock 30, endpoint 93090179 + 129140163 z. -/
def route1694 : Chain :=
  ⟨⟨6966023122, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6966023122 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 6047242 (mod 8388608): B = 6966422866 (mod 9663676416), clock 30, endpoint 279286562 + 387420489 z. -/
def route1695 : Chain :=
  ⟨⟨6966422866, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6966422866 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 6047705 (mod 8388608): B = 6966956242 (mod 9663676416), clock 30, endpoint 279307946 + 387420489 z. -/
def route1696 : Chain :=
  ⟨⟨6966956242, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6966956242 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 6047786 (mod 8388608): B = 6967049554 (mod 9663676416), clock 30, endpoint 837935057 + 1162261467 z. -/
def route1697 : Chain :=
  ⟨⟨6967049554, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6967049554 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 6048389 (mod 8388608): B = 6967744210 (mod 9663676416), clock 30, endpoint 279339536 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨6967744210, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6967744210 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 6048523 (mod 8388608): B = 6967898578 (mod 9663676416), clock 30, endpoint 838037171 + 1162261467 z. -/
def route1699 : Chain :=
  ⟨⟨6967898578, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6967898578 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 6048559 (mod 8388608): B = 6967940050 (mod 9663676416), clock 30, endpoint 31038599 + 43046721 z. -/
def route1700 : Chain :=
  ⟨⟨6967940050, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6967940050 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 6048719 (mod 8388608): B = 6968124370 (mod 9663676416), clock 30, endpoint 93118259 + 129140163 z. -/
def route1701 : Chain :=
  ⟨⟨6968124370, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6968124370 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 6048941 (mod 8388608): B = 6968380114 (mod 9663676416), clock 30, endpoint 838095086 + 1162261467 z. -/
def route1702 : Chain :=
  ⟨⟨6968380114, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6968380114 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 6049112 (mod 8388608): B = 6968577106 (mod 9663676416), clock 30, endpoint 279372926 + 387420489 z. -/
def route1703 : Chain :=
  ⟨⟨6968577106, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6968577106 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 6049134 (mod 8388608): B = 6968602450 (mod 9663676416), clock 30, endpoint 838121825 + 1162261467 z. -/
def route1704 : Chain :=
  ⟨⟨6968602450, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6968602450 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 6049226 (mod 8388608): B = 6968708434 (mod 9663676416), clock 30, endpoint 279378191 + 387420489 z. -/
def route1705 : Chain :=
  ⟨⟨6968708434, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6968708434 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 6049415 (mod 8388608): B = 6968926162 (mod 9663676416), clock 30, endpoint 279386921 + 387420489 z. -/
def route1706 : Chain :=
  ⟨⟨6968926162, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6968926162 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 6049492 (mod 8388608): B = 6969014866 (mod 9663676416), clock 30, endpoint 279390476 + 387420489 z. -/
def route1707 : Chain :=
  ⟨⟨6969014866, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6969014866 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 6049743 (mod 8388608): B = 6969304018 (mod 9663676416), clock 30, endpoint 2514618614 + 3486784401 z. -/
def route1708 : Chain :=
  ⟨⟨6969304018, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6969304018 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 6049849 (mod 8388608): B = 6969426130 (mod 9663676416), clock 30, endpoint 279406964 + 387420489 z. -/
def route1709 : Chain :=
  ⟨⟨6969426130, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6969426130 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 6050142 (mod 8388608): B = 6969763666 (mod 9663676416), clock 30, endpoint 838261487 + 1162261467 z. -/
def route1710 : Chain :=
  ⟨⟨6969763666, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6969763666 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 6050771 (mod 8388608): B = 6970488274 (mod 9663676416), clock 30, endpoint 93149849 + 129140163 z. -/
def route1711 : Chain :=
  ⟨⟨6970488274, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6970488274 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 6050974 (mod 8388608): B = 6970722130 (mod 9663676416), clock 30, endpoint 279458921 + 387420489 z. -/
def route1712 : Chain :=
  ⟨⟨6970722130, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6970722130 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 6051263 (mod 8388608): B = 6971055058 (mod 9663676416), clock 30, endpoint 279472268 + 387420489 z. -/
def route1713 : Chain :=
  ⟨⟨6971055058, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6971055058 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 6051966 (mod 8388608): B = 6971864914 (mod 9663676416), clock 30, endpoint 838514207 + 1162261467 z. -/
def route1714 : Chain :=
  ⟨⟨6971864914, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6971864914 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 6052306 (mod 8388608): B = 6972256594 (mod 9663676416), clock 30, endpoint 838561313 + 1162261467 z. -/
def route1715 : Chain :=
  ⟨⟨6972256594, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6972256594 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 6052435 (mod 8388608): B = 6972405202 (mod 9663676416), clock 30, endpoint 31058489 + 43046721 z. -/
def route1716 : Chain :=
  ⟨⟨6972405202, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6972405202 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 6052610 (mod 8388608): B = 6972606802 (mod 9663676416), clock 30, endpoint 838603433 + 1162261467 z. -/
def route1717 : Chain :=
  ⟨⟨6972606802, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6972606802 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 6052914 (mod 8388608): B = 6972957010 (mod 9663676416), clock 30, endpoint 838645553 + 1162261467 z. -/
def route1718 : Chain :=
  ⟨⟨6972957010, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6972957010 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 6052952 (mod 8388608): B = 6973000786 (mod 9663676416), clock 30, endpoint 838650818 + 1162261467 z. -/
def route1719 : Chain :=
  ⟨⟨6973000786, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6973000786 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 6052996 (mod 8388608): B = 6973051474 (mod 9663676416), clock 30, endpoint 279552305 + 387420489 z. -/
def route1720 : Chain :=
  ⟨⟨6973051474, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6973051474 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 6053066 (mod 8388608): B = 6973132114 (mod 9663676416), clock 30, endpoint 838666613 + 1162261467 z. -/
def route1721 : Chain :=
  ⟨⟨6973132114, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6973132114 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 6053080 (mod 8388608): B = 6973148242 (mod 9663676416), clock 30, endpoint 2516005658 + 3486784401 z. -/
def route1722 : Chain :=
  ⟨⟨6973148242, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6973148242 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 6054239 (mod 8388608): B = 6974483410 (mod 9663676416), clock 30, endpoint 7549462217 + 10460353203 z. -/
def route1723 : Chain :=
  ⟨⟨6974483410, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6974483410 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 6054431 (mod 8388608): B = 6974704594 (mod 9663676416), clock 30, endpoint 279618581 + 387420489 z. -/
def route1724 : Chain :=
  ⟨⟨6974704594, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6974704594 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 6054569 (mod 8388608): B = 6974863570 (mod 9663676416), clock 30, endpoint 279624953 + 387420489 z. -/
def route1725 : Chain :=
  ⟨⟨6974863570, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6974863570 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 6054640 (mod 8388608): B = 6974945362 (mod 9663676416), clock 30, endpoint 93209411 + 129140163 z. -/
def route1726 : Chain :=
  ⟨⟨6974945362, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6974945362 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 6054866 (mod 8388608): B = 6975205714 (mod 9663676416), clock 30, endpoint 2516748023 + 3486784401 z. -/
def route1727 : Chain :=
  ⟨⟨6975205714, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6975205714 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 6054982 (mod 8388608): B = 6975339346 (mod 9663676416), clock 30, endpoint 93214676 + 129140163 z. -/
def route1728 : Chain :=
  ⟨⟨6975339346, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6975339346 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 6055550 (mod 8388608): B = 6975993682 (mod 9663676416), clock 30, endpoint 2517032333 + 3486784401 z. -/
def route1729 : Chain :=
  ⟨⟨6975993682, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6975993682 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 6055678 (mod 8388608): B = 6976141138 (mod 9663676416), clock 30, endpoint 279676172 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨6976141138, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6976141138 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 6056515 (mod 8388608): B = 6977105362 (mod 9663676416), clock 30, endpoint 279714827 + 387420489 z. -/
def route1731 : Chain :=
  ⟨⟨6977105362, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6977105362 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 6056705 (mod 8388608): B = 6977324242 (mod 9663676416), clock 30, endpoint 279723602 + 387420489 z. -/
def route1732 : Chain :=
  ⟨⟨6977324242, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6977324242 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 6056819 (mod 8388608): B = 6977455570 (mod 9663676416), clock 30, endpoint 279728867 + 387420489 z. -/
def route1733 : Chain :=
  ⟨⟨6977455570, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6977455570 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 6056981 (mod 8388608): B = 6977642194 (mod 9663676416), clock 30, endpoint 31081817 + 43046721 z. -/
def route1734 : Chain :=
  ⟨⟨6977642194, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6977642194 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 6057009 (mod 8388608): B = 6977674450 (mod 9663676416), clock 30, endpoint 279737642 + 387420489 z. -/
def route1735 : Chain :=
  ⟨⟨6977674450, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6977674450 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 6057112 (mod 8388608): B = 6977793106 (mod 9663676416), clock 30, endpoint 839227196 + 1162261467 z. -/
def route1736 : Chain :=
  ⟨⟨6977793106, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6977793106 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 6057188 (mod 8388608): B = 6977880658 (mod 9663676416), clock 30, endpoint 839237726 + 1162261467 z. -/
def route1737 : Chain :=
  ⟨⟨6977880658, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6977880658 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 6057454 (mod 8388608): B = 6978187090 (mod 9663676416), clock 30, endpoint 839274581 + 1162261467 z. -/
def route1738 : Chain :=
  ⟨⟨6978187090, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6978187090 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 6057905 (mod 8388608): B = 6978706642 (mod 9663676416), clock 30, endpoint 839337068 + 1162261467 z. -/
def route1739 : Chain :=
  ⟨⟨6978706642, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6978706642 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 6057986 (mod 8388608): B = 6978799954 (mod 9663676416), clock 30, endpoint 839348291 + 1162261467 z. -/
def route1740 : Chain :=
  ⟨⟨6978799954, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6978799954 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 6058039 (mod 8388608): B = 6978861010 (mod 9663676416), clock 30, endpoint 839355635 + 1162261467 z. -/
def route1741 : Chain :=
  ⟨⟨6978861010, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6978861010 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 6058709 (mod 8388608): B = 6979632850 (mod 9663676416), clock 30, endpoint 279816155 + 387420489 z. -/
def route1742 : Chain :=
  ⟨⟨6979632850, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6979632850 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 6058757 (mod 8388608): B = 6979688146 (mod 9663676416), clock 30, endpoint 279818372 + 387420489 z. -/
def route1743 : Chain :=
  ⟨⟨6979688146, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6979688146 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 6058894 (mod 8388608): B = 6979845970 (mod 9663676416), clock 30, endpoint 279824699 + 387420489 z. -/
def route1744 : Chain :=
  ⟨⟨6979845970, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6979845970 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 6059154 (mod 8388608): B = 6980145490 (mod 9663676416), clock 30, endpoint 839510120 + 1162261467 z. -/
def route1745 : Chain :=
  ⟨⟨6980145490, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6980145490 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 6059903 (mod 8388608): B = 6981008338 (mod 9663676416), clock 30, endpoint 279871301 + 387420489 z. -/
def route1746 : Chain :=
  ⟨⟨6981008338, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6981008338 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 6060801 (mod 8388608): B = 6982042834 (mod 9663676416), clock 30, endpoint 279912773 + 387420489 z. -/
def route1747 : Chain :=
  ⟨⟨6982042834, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6982042834 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 6061023 (mod 8388608): B = 6982298578 (mod 9663676416), clock 30, endpoint 839769074 + 1162261467 z. -/
def route1748 : Chain :=
  ⟨⟨6982298578, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6982298578 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 6061677 (mod 8388608): B = 6983051986 (mod 9663676416), clock 30, endpoint 93317744 + 129140163 z. -/
def route1749 : Chain :=
  ⟨⟨6983051986, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6983051986 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 6061701 (mod 8388608): B = 6983079634 (mod 9663676416), clock 30, endpoint 93318113 + 129140163 z. -/
def route1750 : Chain :=
  ⟨⟨6983079634, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6983079634 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 6062037 (mod 8388608): B = 6983466706 (mod 9663676416), clock 30, endpoint 839909567 + 1162261467 z. -/
def route1751 : Chain :=
  ⟨⟨6983466706, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6983466706 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 6062043 (mod 8388608): B = 6983473618 (mod 9663676416), clock 30, endpoint 93323378 + 129140163 z. -/
def route1752 : Chain :=
  ⟨⟨6983473618, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6983473618 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 6062231 (mod 8388608): B = 6983690194 (mod 9663676416), clock 30, endpoint 2519809337 + 3486784401 z. -/
def route1753 : Chain :=
  ⟨⟨6983690194, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6983690194 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 6062616 (mod 8388608): B = 6984133714 (mod 9663676416), clock 30, endpoint 2519969363 + 3486784401 z. -/
def route1754 : Chain :=
  ⟨⟨6984133714, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6984133714 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 6062853 (mod 8388608): B = 6984406738 (mod 9663676416), clock 30, endpoint 280007543 + 387420489 z. -/
def route1755 : Chain :=
  ⟨⟨6984406738, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6984406738 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 6062984 (mod 8388608): B = 6984557650 (mod 9663676416), clock 30, endpoint 840040775 + 1162261467 z. -/
def route1756 : Chain :=
  ⟨⟨6984557650, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6984557650 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 6063352 (mod 8388608): B = 6984981586 (mod 9663676416), clock 30, endpoint 7560825869 + 10460353203 z. -/
def route1757 : Chain :=
  ⟨⟨6984981586, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6984981586 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 6063423 (mod 8388608): B = 6985063378 (mod 9663676416), clock 30, endpoint 280033868 + 387420489 z. -/
def route1758 : Chain :=
  ⟨⟨6985063378, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6985063378 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 6063629 (mod 8388608): B = 6985300690 (mod 9663676416), clock 30, endpoint 280043381 + 387420489 z. -/
def route1759 : Chain :=
  ⟨⟨6985300690, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6985300690 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 6064176 (mod 8388608): B = 6985930834 (mod 9663676416), clock 30, endpoint 280068644 + 387420489 z. -/
def route1760 : Chain :=
  ⟨⟨6985930834, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6985930834 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 6064450 (mod 8388608): B = 6986246482 (mod 9663676416), clock 30, endpoint 280081298 + 387420489 z. -/
def route1761 : Chain :=
  ⟨⟨6986246482, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6986246482 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 6064738 (mod 8388608): B = 6986578258 (mod 9663676416), clock 30, endpoint 840283796 + 1162261467 z. -/
def route1762 : Chain :=
  ⟨⟨6986578258, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6986578258 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 6064776 (mod 8388608): B = 6986622034 (mod 9663676416), clock 30, endpoint 840289061 + 1162261467 z. -/
def route1763 : Chain :=
  ⟨⟨6986622034, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6986622034 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 6064830 (mod 8388608): B = 6986684242 (mod 9663676416), clock 30, endpoint 280098848 + 387420489 z. -/
def route1764 : Chain :=
  ⟨⟨6986684242, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6986684242 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 6065784 (mod 8388608): B = 6987783250 (mod 9663676416), clock 30, endpoint 840428723 + 1162261467 z. -/
def route1765 : Chain :=
  ⟨⟨6987783250, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6987783250 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 6065878 (mod 8388608): B = 6987891538 (mod 9663676416), clock 30, endpoint 840441746 + 1162261467 z. -/
def route1766 : Chain :=
  ⟨⟨6987891538, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6987891538 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 6065919 (mod 8388608): B = 6987938770 (mod 9663676416), clock 30, endpoint 93383048 + 129140163 z. -/
def route1767 : Chain :=
  ⟨⟨6987938770, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6987938770 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 6066160 (mod 8388608): B = 6988216402 (mod 9663676416), clock 30, endpoint 280160273 + 387420489 z. -/
def route1768 : Chain :=
  ⟨⟨6988216402, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6988216402 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 6066501 (mod 8388608): B = 6988609234 (mod 9663676416), clock 30, endpoint 2521584209 + 3486784401 z. -/
def route1769 : Chain :=
  ⟨⟨6988609234, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6988609234 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 6066871 (mod 8388608): B = 6989035474 (mod 9663676416), clock 30, endpoint 840579329 + 1162261467 z. -/
def route1770 : Chain :=
  ⟨⟨6989035474, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6989035474 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 6067142 (mod 8388608): B = 6989347666 (mod 9663676416), clock 30, endpoint 93401876 + 129140163 z. -/
def route1771 : Chain :=
  ⟨⟨6989347666, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6989347666 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 6067350 (mod 8388608): B = 6989587282 (mod 9663676416), clock 30, endpoint 840645695 + 1162261467 z. -/
def route1772 : Chain :=
  ⟨⟨6989587282, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6989587282 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 6067470 (mod 8388608): B = 6989725522 (mod 9663676416), clock 30, endpoint 93406925 + 129140163 z. -/
def route1773 : Chain :=
  ⟨⟨6989725522, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6989725522 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 6068637 (mod 8388608): B = 6991069906 (mod 9663676416), clock 30, endpoint 31141631 + 43046721 z. -/
def route1774 : Chain :=
  ⟨⟨6991069906, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6991069906 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 6068974 (mod 8388608): B = 6991458130 (mod 9663676416), clock 30, endpoint 840870704 + 1162261467 z. -/
def route1775 : Chain :=
  ⟨⟨6991458130, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6991458130 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 6069394 (mod 8388608): B = 6991941970 (mod 9663676416), clock 30, endpoint 840928898 + 1162261467 z. -/
def route1776 : Chain :=
  ⟨⟨6991941970, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6991941970 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 6070196 (mod 8388608): B = 6992865874 (mod 9663676416), clock 30, endpoint 280346672 + 387420489 z. -/
def route1777 : Chain :=
  ⟨⟨6992865874, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6992865874 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 6070547 (mod 8388608): B = 6993270226 (mod 9663676416), clock 30, endpoint 31151432 + 43046721 z. -/
def route1778 : Chain :=
  ⟨⟨6993270226, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6993270226 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 6070598 (mod 8388608): B = 6993328978 (mod 9663676416), clock 30, endpoint 280365239 + 387420489 z. -/
def route1779 : Chain :=
  ⟨⟨6993328978, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6993328978 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 6070888 (mod 8388608): B = 6993663058 (mod 9663676416), clock 30, endpoint 2523407681 + 3486784401 z. -/
def route1780 : Chain :=
  ⟨⟨6993663058, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6993663058 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 6071603 (mod 8388608): B = 6994486738 (mod 9663676416), clock 30, endpoint 841234958 + 1162261467 z. -/
def route1781 : Chain :=
  ⟨⟨6994486738, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6994486738 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 6072575 (mod 8388608): B = 6995606482 (mod 9663676416), clock 30, endpoint 280456544 + 387420489 z. -/
def route1782 : Chain :=
  ⟨⟨6995606482, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6995606482 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 6072689 (mod 8388608): B = 6995737810 (mod 9663676416), clock 30, endpoint 280461809 + 387420489 z. -/
def route1783 : Chain :=
  ⟨⟨6995737810, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6995737810 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 6072759 (mod 8388608): B = 6995818450 (mod 9663676416), clock 30, endpoint 841395125 + 1162261467 z. -/
def route1784 : Chain :=
  ⟨⟨6995818450, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6995818450 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 6072871 (mod 8388608): B = 6995947474 (mod 9663676416), clock 30, endpoint 280470215 + 387420489 z. -/
def route1785 : Chain :=
  ⟨⟨6995947474, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6995947474 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 6073073 (mod 8388608): B = 6996180178 (mod 9663676416), clock 30, endpoint 841438631 + 1162261467 z. -/
def route1786 : Chain :=
  ⟨⟨6996180178, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996180178 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 6073177 (mod 8388608): B = 6996299986 (mod 9663676416), clock 30, endpoint 93494783 + 129140163 z. -/
def route1787 : Chain :=
  ⟨⟨6996299986, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996299986 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 6073251 (mod 8388608): B = 6996385234 (mod 9663676416), clock 30, endpoint 280487765 + 387420489 z. -/
def route1788 : Chain :=
  ⟨⟨6996385234, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996385234 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 6073265 (mod 8388608): B = 6996401362 (mod 9663676416), clock 30, endpoint 841465232 + 1162261467 z. -/
def route1789 : Chain :=
  ⟨⟨6996401362, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996401362 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 6073395 (mod 8388608): B = 6996551122 (mod 9663676416), clock 30, endpoint 841483244 + 1162261467 z. -/
def route1790 : Chain :=
  ⟨⟨6996551122, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996551122 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 6073400 (mod 8388608): B = 6996556882 (mod 9663676416), clock 30, endpoint 841483937 + 1162261467 z. -/
def route1791 : Chain :=
  ⟨⟨6996556882, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996556882 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 6073599 (mod 8388608): B = 6996786130 (mod 9663676416), clock 30, endpoint 2524534526 + 3486784401 z. -/
def route1792 : Chain :=
  ⟨⟨6996786130, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996786130 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 6073623 (mod 8388608): B = 6996813778 (mod 9663676416), clock 30, endpoint 841514834 + 1162261467 z. -/
def route1793 : Chain :=
  ⟨⟨6996813778, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996813778 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 6073639 (mod 8388608): B = 6996832210 (mod 9663676416), clock 30, endpoint 280505684 + 387420489 z. -/
def route1794 : Chain :=
  ⟨⟨6996832210, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996832210 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 6073651 (mod 8388608): B = 6996846034 (mod 9663676416), clock 30, endpoint 7573668419 + 10460353203 z. -/
def route1795 : Chain :=
  ⟨⟨6996846034, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996846034 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23M
