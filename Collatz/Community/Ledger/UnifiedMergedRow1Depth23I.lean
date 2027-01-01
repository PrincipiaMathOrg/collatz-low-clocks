import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 I: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23I
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 3707932 (mod 8388608): B = 4271537746 (mod 9663676416), clock 30, endpoint 57082529 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨4271537746, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4271537746 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 3708008 (mod 8388608): B = 4271625298 (mod 9663676416), clock 30, endpoint 513753284 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨4271625298, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4271625298 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 3708106 (mod 8388608): B = 4271738194 (mod 9663676416), clock 30, endpoint 513766862 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨4271738194, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4271738194 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 3708774 (mod 8388608): B = 4272507730 (mod 9663676416), clock 30, endpoint 171286472 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨4272507730, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4272507730 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 3708910 (mod 8388608): B = 4272664402 (mod 9663676416), clock 30, endpoint 513878258 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨4272664402, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4272664402 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3708943 (mod 8388608): B = 4272702418 (mod 9663676416), clock 30, endpoint 19032698 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨4272702418, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4272702418 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3709762 (mod 8388608): B = 4273645906 (mod 9663676416), clock 30, endpoint 171332102 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨4273645906, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4273645906 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3709799 (mod 8388608): B = 4273688530 (mod 9663676416), clock 30, endpoint 171333812 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨4273688530, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4273688530 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3710207 (mod 8388608): B = 4274158546 (mod 9663676416), clock 30, endpoint 514057961 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨4274158546, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274158546 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3710447 (mod 8388608): B = 4274435026 (mod 9663676416), clock 30, endpoint 57121247 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨4274435026, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274435026 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3710782 (mod 8388608): B = 4274820946 (mod 9663676416), clock 30, endpoint 57126404 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨4274820946, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274820946 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3710789 (mod 8388608): B = 4274829010 (mod 9663676416), clock 30, endpoint 57126512 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨4274829010, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274829010 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3710898 (mod 8388608): B = 4274954578 (mod 9663676416), clock 30, endpoint 514153700 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨4274954578, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274954578 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3711024 (mod 8388608): B = 4275099730 (mod 9663676416), clock 30, endpoint 57130130 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨4275099730, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4275099730 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3711155 (mod 8388608): B = 4275250642 (mod 9663676416), clock 30, endpoint 57132146 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨4275250642, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4275250642 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3711376 (mod 8388608): B = 4275505234 (mod 9663676416), clock 30, endpoint 57135548 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨4275505234, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4275505234 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3711527 (mod 8388608): B = 4275679186 (mod 9663676416), clock 30, endpoint 514240850 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨4275679186, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4275679186 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3712206 (mod 8388608): B = 4276461394 (mod 9663676416), clock 30, endpoint 514334927 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨4276461394, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4276461394 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3712853 (mod 8388608): B = 4277206738 (mod 9663676416), clock 30, endpoint 171474857 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨4277206738, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4277206738 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3713374 (mod 8388608): B = 4277806930 (mod 9663676416), clock 30, endpoint 514496756 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨4277806930, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4277806930 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3713509 (mod 8388608): B = 4277962450 (mod 9663676416), clock 30, endpoint 171505154 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨4277962450, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4277962450 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3714430 (mod 8388608): B = 4279023442 (mod 9663676416), clock 30, endpoint 57182564 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨4279023442, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4279023442 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3714518 (mod 8388608): B = 4279124818 (mod 9663676416), clock 30, endpoint 1543965779 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨4279124818, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4279124818 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3714630 (mod 8388608): B = 4279253842 (mod 9663676416), clock 30, endpoint 514670780 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨4279253842, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4279253842 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3715214 (mod 8388608): B = 4279926610 (mod 9663676416), clock 30, endpoint 57194633 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨4279926610, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4279926610 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3716055 (mod 8388608): B = 4280895442 (mod 9663676416), clock 30, endpoint 171622739 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨4280895442, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4280895442 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3716131 (mod 8388608): B = 4280982994 (mod 9663676416), clock 30, endpoint 171626249 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨4280982994, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4280982994 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3716411 (mod 8388608): B = 4281305554 (mod 9663676416), clock 30, endpoint 171639182 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨4281305554, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4281305554 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3716777 (mod 8388608): B = 4281727186 (mod 9663676416), clock 30, endpoint 171656084 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨4281727186, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4281727186 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3717127 (mod 8388608): B = 4282130386 (mod 9663676416), clock 30, endpoint 171672248 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨4282130386, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4282130386 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3717169 (mod 8388608): B = 4282178770 (mod 9663676416), clock 30, endpoint 515022563 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨4282178770, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4282178770 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3717385 (mod 8388608): B = 4282427602 (mod 9663676416), clock 30, endpoint 171684164 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨4282427602, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4282427602 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3717659 (mod 8388608): B = 4282743250 (mod 9663676416), clock 30, endpoint 171696818 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨4282743250, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4282743250 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3718175 (mod 8388608): B = 4283337682 (mod 9663676416), clock 30, endpoint 515161946 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨4283337682, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283337682 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3718183 (mod 8388608): B = 4283346898 (mod 9663676416), clock 30, endpoint 171721019 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨4283346898, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283346898 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3718206 (mod 8388608): B = 4283373394 (mod 9663676416), clock 30, endpoint 57240695 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨4283373394, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283373394 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3718391 (mod 8388608): B = 4283586514 (mod 9663676416), clock 30, endpoint 19081181 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨4283586514, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283586514 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 3718423 (mod 8388608): B = 4283623378 (mod 9663676416), clock 30, endpoint 515196308 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨4283623378, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283623378 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 3718495 (mod 8388608): B = 4283706322 (mod 9663676416), clock 30, endpoint 171735428 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨4283706322, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283706322 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 3718750 (mod 8388608): B = 4284000082 (mod 9663676416), clock 30, endpoint 515241614 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨4284000082, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4284000082 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 3718829 (mod 8388608): B = 4284091090 (mod 9663676416), clock 30, endpoint 171750854 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨4284091090, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4284091090 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 3719352 (mod 8388608): B = 4284693586 (mod 9663676416), clock 30, endpoint 1545975065 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨4284693586, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4284693586 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 3719425 (mod 8388608): B = 4284777682 (mod 9663676416), clock 30, endpoint 57259460 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨4284777682, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4284777682 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 3719895 (mod 8388608): B = 4285319122 (mod 9663676416), clock 30, endpoint 57266696 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨4285319122, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4285319122 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 3720152 (mod 8388608): B = 4285615186 (mod 9663676416), clock 30, endpoint 171811955 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨4285615186, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4285615186 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 3721575 (mod 8388608): B = 4287254482 (mod 9663676416), clock 30, endpoint 515633024 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨4287254482, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4287254482 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 3722199 (mod 8388608): B = 4287973330 (mod 9663676416), clock 30, endpoint 57302165 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨4287973330, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4287973330 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 3722508 (mod 8388608): B = 4288329298 (mod 9663676416), clock 30, endpoint 171920765 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨4288329298, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4288329298 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 3722553 (mod 8388608): B = 4288381138 (mod 9663676416), clock 30, endpoint 171922844 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨4288381138, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4288381138 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 3722859 (mod 8388608): B = 4288733650 (mod 9663676416), clock 30, endpoint 57312326 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨4288733650, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4288733650 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 3723177 (mod 8388608): B = 4289099986 (mod 9663676416), clock 30, endpoint 171951662 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨4289099986, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4289099986 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 3723572 (mod 8388608): B = 4289555026 (mod 9663676416), clock 30, endpoint 171969905 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨4289555026, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4289555026 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 3723726 (mod 8388608): B = 4289732434 (mod 9663676416), clock 30, endpoint 515931050 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨4289732434, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4289732434 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 3724104 (mod 8388608): B = 4290167890 (mod 9663676416), clock 30, endpoint 171994475 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨4290167890, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4290167890 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 3724227 (mod 8388608): B = 4290309586 (mod 9663676416), clock 30, endpoint 57333386 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨4290309586, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4290309586 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 3724530 (mod 8388608): B = 4290658642 (mod 9663676416), clock 30, endpoint 172014149 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨4290658642, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4290658642 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 3724590 (mod 8388608): B = 4290727762 (mod 9663676416), clock 30, endpoint 516050759 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨4290727762, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4290727762 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 3725138 (mod 8388608): B = 4291359058 (mod 9663676416), clock 30, endpoint 172042229 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨4291359058, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4291359058 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 3725246 (mod 8388608): B = 4291483474 (mod 9663676416), clock 30, endpoint 57349073 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨4291483474, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4291483474 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 3725366 (mod 8388608): B = 4291621714 (mod 9663676416), clock 30, endpoint 172052759 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨4291621714, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4291621714 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 3725735 (mod 8388608): B = 4292046802 (mod 9663676416), clock 30, endpoint 516209402 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨4292046802, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4292046802 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 3725826 (mod 8388608): B = 4292151634 (mod 9663676416), clock 30, endpoint 516222011 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨4292151634, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4292151634 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 3725940 (mod 8388608): B = 4292282962 (mod 9663676416), clock 30, endpoint 1548713414 + 3486784401 z. -/
def route62 : Chain :=
  ⟨⟨4292282962, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4292282962 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 3726064 (mod 8388608): B = 4292425810 (mod 9663676416), clock 30, endpoint 19120556 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨4292425810, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4292425810 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 3726075 (mod 8388608): B = 4292438482 (mod 9663676416), clock 30, endpoint 57361835 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨4292438482, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4292438482 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 3727407 (mod 8388608): B = 4293972946 (mod 9663676416), clock 30, endpoint 516441062 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨4293972946, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4293972946 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 3727646 (mod 8388608): B = 4294248274 (mod 9663676416), clock 30, endpoint 172158059 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨4294248274, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4294248274 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 3727667 (mod 8388608): B = 4294272466 (mod 9663676416), clock 30, endpoint 1549431254 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨4294272466, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4294272466 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 3727791 (mod 8388608): B = 4294415314 (mod 9663676416), clock 30, endpoint 1549482797 + 3486784401 z. -/
def route68 : Chain :=
  ⟨⟨4294415314, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4294415314 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 3727834 (mod 8388608): B = 4294464850 (mod 9663676416), clock 30, endpoint 1549500668 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨4294464850, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4294464850 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 3728479 (mod 8388608): B = 4295207890 (mod 9663676416), clock 30, endpoint 4649306303 + 10460353203 z. -/
def route70 : Chain :=
  ⟨⟨4295207890, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4295207890 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 3728750 (mod 8388608): B = 4295520082 (mod 9663676416), clock 30, endpoint 516627137 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨4295520082, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4295520082 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 3729152 (mod 8388608): B = 4295983186 (mod 9663676416), clock 30, endpoint 516682835 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨4295983186, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4295983186 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 3729208 (mod 8388608): B = 4296047698 (mod 9663676416), clock 30, endpoint 516690596 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨4296047698, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4296047698 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 3729350 (mod 8388608): B = 4296211282 (mod 9663676416), clock 30, endpoint 57412253 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨4296211282, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4296211282 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 3730005 (mod 8388608): B = 4296965842 (mod 9663676416), clock 30, endpoint 19140779 + 43046721 z. -/
def route75 : Chain :=
  ⟨⟨4296965842, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4296965842 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 3730455 (mod 8388608): B = 4297484242 (mod 9663676416), clock 30, endpoint 4651770323 + 10460353203 z. -/
def route76 : Chain :=
  ⟨⟨4297484242, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4297484242 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 3730703 (mod 8388608): B = 4297769938 (mod 9663676416), clock 30, endpoint 19144361 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨4297769938, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4297769938 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 3730792 (mod 8388608): B = 4297872466 (mod 9663676416), clock 30, endpoint 516910061 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨4297872466, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4297872466 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 3730823 (mod 8388608): B = 4297908178 (mod 9663676416), clock 30, endpoint 172304786 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨4297908178, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4297908178 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 3730982 (mod 8388608): B = 4298091346 (mod 9663676416), clock 30, endpoint 172312130 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨4298091346, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4298091346 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 3731082 (mod 8388608): B = 4298206546 (mod 9663676416), clock 30, endpoint 1550850725 + 3486784401 z. -/
def route81 : Chain :=
  ⟨⟨4298206546, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4298206546 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 3732126 (mod 8388608): B = 4299409234 (mod 9663676416), clock 30, endpoint 1551284669 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨4299409234, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4299409234 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 3732241 (mod 8388608): B = 4299541714 (mod 9663676416), clock 30, endpoint 517110824 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨4299541714, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4299541714 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 3732313 (mod 8388608): B = 4299624658 (mod 9663676416), clock 30, endpoint 172373600 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨4299624658, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4299624658 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 3732799 (mod 8388608): B = 4300184530 (mod 9663676416), clock 30, endpoint 172396046 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨4300184530, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4300184530 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 3732910 (mod 8388608): B = 4300312402 (mod 9663676416), clock 30, endpoint 517203515 + 1162261467 z. -/
def route86 : Chain :=
  ⟨⟨4300312402, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4300312402 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 3732959 (mod 8388608): B = 4300368850 (mod 9663676416), clock 30, endpoint 172403435 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨4300368850, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4300368850 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 3733001 (mod 8388608): B = 4300417234 (mod 9663676416), clock 30, endpoint 517216124 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨4300417234, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4300417234 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 3733255 (mod 8388608): B = 4300709842 (mod 9663676416), clock 30, endpoint 172417106 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨4300709842, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4300709842 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 3733415 (mod 8388608): B = 4300894162 (mod 9663676416), clock 30, endpoint 172424495 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨4300894162, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4300894162 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 3733561 (mod 8388608): B = 4301062354 (mod 9663676416), clock 30, endpoint 57477080 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨4301062354, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4301062354 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 3733567 (mod 8388608): B = 4301069266 (mod 9663676416), clock 30, endpoint 172431515 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨4301069266, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4301069266 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 3734479 (mod 8388608): B = 4302119890 (mod 9663676416), clock 30, endpoint 172473635 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨4302119890, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4302119890 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 3734787 (mod 8388608): B = 4302474706 (mod 9663676416), clock 30, endpoint 517463579 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨4302474706, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4302474706 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 3735416 (mod 8388608): B = 4303199314 (mod 9663676416), clock 30, endpoint 57505637 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨4303199314, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4303199314 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 3735717 (mod 8388608): B = 4303546066 (mod 9663676416), clock 30, endpoint 517592432 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨4303546066, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4303546066 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 3735827 (mod 8388608): B = 4303672786 (mod 9663676416), clock 30, endpoint 517607678 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨4303672786, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4303672786 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 3735955 (mod 8388608): B = 4303820242 (mod 9663676416), clock 30, endpoint 57513935 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨4303820242, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4303820242 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 3736026 (mod 8388608): B = 4303902034 (mod 9663676416), clock 30, endpoint 1552905731 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨4303902034, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4303902034 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 3736341 (mod 8388608): B = 4304264914 (mod 9663676416), clock 30, endpoint 172559630 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨4304264914, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4304264914 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 3736680 (mod 8388608): B = 4304655442 (mod 9663676416), clock 30, endpoint 4659532715 + 10460353203 z. -/
def route101 : Chain :=
  ⟨⟨4304655442, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4304655442 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 3736739 (mod 8388608): B = 4304723410 (mod 9663676416), clock 30, endpoint 57526004 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨4304723410, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4304723410 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 3736959 (mod 8388608): B = 4304976850 (mod 9663676416), clock 30, endpoint 19176464 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨4304976850, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4304976850 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 3737022 (mod 8388608): B = 4305049426 (mod 9663676416), clock 30, endpoint 4659959180 + 10460353203 z. -/
def route104 : Chain :=
  ⟨⟨4305049426, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4305049426 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 3737337 (mod 8388608): B = 4305412306 (mod 9663676416), clock 30, endpoint 57535211 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨4305412306, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4305412306 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 3737959 (mod 8388608): B = 4306128850 (mod 9663676416), clock 30, endpoint 1553709197 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨4306128850, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4306128850 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 3738067 (mod 8388608): B = 4306253266 (mod 9663676416), clock 30, endpoint 1553754089 + 3486784401 z. -/
def route107 : Chain :=
  ⟨⟨4306253266, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4306253266 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 3739534 (mod 8388608): B = 4307943250 (mod 9663676416), clock 30, endpoint 1554363857 + 3486784401 z. -/
def route108 : Chain :=
  ⟨⟨4307943250, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4307943250 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 3739648 (mod 8388608): B = 4308074578 (mod 9663676416), clock 30, endpoint 1554411242 + 3486784401 z. -/
def route109 : Chain :=
  ⟨⟨4308074578, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4308074578 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 3739974 (mod 8388608): B = 4308450130 (mod 9663676416), clock 30, endpoint 172727417 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨4308450130, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4308450130 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 3740327 (mod 8388608): B = 4308856786 (mod 9663676416), clock 30, endpoint 1554693473 + 3486784401 z. -/
def route111 : Chain :=
  ⟨⟨4308856786, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4308856786 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 3740392 (mod 8388608): B = 4308931666 (mod 9663676416), clock 30, endpoint 172746722 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨4308931666, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4308931666 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 3740455 (mod 8388608): B = 4309004242 (mod 9663676416), clock 30, endpoint 4664240030 + 10460353203 z. -/
def route113 : Chain :=
  ⟨⟨4309004242, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4309004242 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 3740518 (mod 8388608): B = 4309076818 (mod 9663676416), clock 30, endpoint 518257622 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨4309076818, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4309076818 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 3740650 (mod 8388608): B = 4309228882 (mod 9663676416), clock 30, endpoint 518275910 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨4309228882, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4309228882 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 3741182 (mod 8388608): B = 4309841746 (mod 9663676416), clock 30, endpoint 518349620 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨4309841746, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4309841746 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 3741198 (mod 8388608): B = 4309860178 (mod 9663676416), clock 30, endpoint 172783946 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨4309860178, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4309860178 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 3741304 (mod 8388608): B = 4309982290 (mod 9663676416), clock 30, endpoint 172788842 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨4309982290, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4309982290 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 3741463 (mod 8388608): B = 4310165458 (mod 9663676416), clock 30, endpoint 172796186 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨4310165458, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4310165458 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 3741719 (mod 8388608): B = 4310460370 (mod 9663676416), clock 30, endpoint 518424023 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨4310460370, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4310460370 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 3742110 (mod 8388608): B = 4310910802 (mod 9663676416), clock 30, endpoint 172826066 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨4310910802, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4310910802 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 3742122 (mod 8388608): B = 4310924626 (mod 9663676416), clock 30, endpoint 518479859 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨4310924626, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4310924626 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 3742477 (mod 8388608): B = 4311333586 (mod 9663676416), clock 30, endpoint 57614339 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨4311333586, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4311333586 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 3742600 (mod 8388608): B = 4311475282 (mod 9663676416), clock 30, endpoint 518546087 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨4311475282, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4311475282 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 3743191 (mod 8388608): B = 4312156114 (mod 9663676416), clock 30, endpoint 518627972 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨4312156114, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4312156114 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 3743462 (mod 8388608): B = 4312468306 (mod 9663676416), clock 30, endpoint 518665520 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨4312468306, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4312468306 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 3743493 (mod 8388608): B = 4312504018 (mod 9663676416), clock 30, endpoint 57629981 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨4312504018, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4312504018 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 3744066 (mod 8388608): B = 4313164114 (mod 9663676416), clock 30, endpoint 57638801 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨4313164114, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4313164114 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 3744354 (mod 8388608): B = 4313495890 (mod 9663676416), clock 30, endpoint 518789108 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨4313495890, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4313495890 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 3744658 (mod 8388608): B = 4313846098 (mod 9663676416), clock 30, endpoint 518831228 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨4313846098, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4313846098 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 3745008 (mod 8388608): B = 4314249298 (mod 9663676416), clock 30, endpoint 6405923 + 14348907 z. -/
def route131 : Chain :=
  ⟨⟨4314249298, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4314249298 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 3745134 (mod 8388608): B = 4314394450 (mod 9663676416), clock 30, endpoint 1556691536 + 3486784401 z. -/
def route132 : Chain :=
  ⟨⟨4314394450, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4314394450 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 3745453 (mod 8388608): B = 4314761938 (mod 9663676416), clock 30, endpoint 172980461 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨4314761938, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4314761938 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 3746624 (mod 8388608): B = 4316110930 (mod 9663676416), clock 30, endpoint 519103622 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨4316110930, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4316110930 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 3747730 (mod 8388608): B = 4317385042 (mod 9663676416), clock 30, endpoint 1557770582 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨4317385042, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317385042 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 3747971 (mod 8388608): B = 4317662674 (mod 9663676416), clock 30, endpoint 519290252 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨4317662674, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317662674 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 3748231 (mod 8388608): B = 4317962194 (mod 9663676416), clock 30, endpoint 19234307 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨4317962194, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317962194 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 3748263 (mod 8388608): B = 4317999058 (mod 9663676416), clock 30, endpoint 519330710 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨4317999058, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317999058 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 3748345 (mod 8388608): B = 4318093522 (mod 9663676416), clock 30, endpoint 19234892 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨4318093522, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318093522 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 3748479 (mod 8388608): B = 4318247890 (mod 9663676416), clock 30, endpoint 173120213 + 387420489 z. -/
def route140 : Chain :=
  ⟨⟨4318247890, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318247890 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 3748866 (mod 8388608): B = 4318693714 (mod 9663676416), clock 30, endpoint 173138087 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨4318693714, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318693714 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 3749057 (mod 8388608): B = 4318913746 (mod 9663676416), clock 30, endpoint 173146907 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨4318913746, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318913746 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 3749122 (mod 8388608): B = 4318988626 (mod 9663676416), clock 30, endpoint 519449726 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨4318988626, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318988626 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 3749171 (mod 8388608): B = 4319045074 (mod 9663676416), clock 30, endpoint 173152172 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨4319045074, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4319045074 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 3749733 (mod 8388608): B = 4319692498 (mod 9663676416), clock 30, endpoint 173178128 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨4319692498, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4319692498 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 3749780 (mod 8388608): B = 4319746642 (mod 9663676416), clock 30, endpoint 519540893 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨4319746642, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4319746642 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 3749849 (mod 8388608): B = 4319826130 (mod 9663676416), clock 30, endpoint 57727829 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨4319826130, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4319826130 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 3749941 (mod 8388608): B = 4319932114 (mod 9663676416), clock 30, endpoint 19243082 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨4319932114, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4319932114 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 3749953 (mod 8388608): B = 4319945938 (mod 9663676416), clock 30, endpoint 519564863 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨4319945938, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4319945938 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 3750034 (mod 8388608): B = 4320039250 (mod 9663676416), clock 30, endpoint 519576086 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨4320039250, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320039250 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 3750121 (mod 8388608): B = 4320139474 (mod 9663676416), clock 30, endpoint 173196047 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨4320139474, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320139474 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 3750190 (mod 8388608): B = 4320218962 (mod 9663676416), clock 30, endpoint 1558793099 + 3486784401 z. -/
def route152 : Chain :=
  ⟨⟨4320218962, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320218962 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 3750455 (mod 8388608): B = 4320524242 (mod 9663676416), clock 30, endpoint 173211473 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨4320524242, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320524242 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 3750533 (mod 8388608): B = 4320614098 (mod 9663676416), clock 30, endpoint 57738359 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨4320614098, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320614098 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 3750615 (mod 8388608): B = 4320708562 (mod 9663676416), clock 30, endpoint 173218862 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨4320708562, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320708562 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 3750638 (mod 8388608): B = 4320735058 (mod 9663676416), clock 30, endpoint 173219924 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨4320735058, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320735058 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 3750642 (mod 8388608): B = 4320739666 (mod 9663676416), clock 30, endpoint 519660326 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨4320739666, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320739666 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 3750739 (mod 8388608): B = 4320851410 (mod 9663676416), clock 30, endpoint 19247177 + 43046721 z. -/
def route158 : Chain :=
  ⟨⟨4320851410, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320851410 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 3750759 (mod 8388608): B = 4320874450 (mod 9663676416), clock 30, endpoint 173225513 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨4320874450, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4320874450 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 3751089 (mod 8388608): B = 4321254610 (mod 9663676416), clock 30, endpoint 57746918 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨4321254610, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4321254610 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 3751215 (mod 8388608): B = 4321399762 (mod 9663676416), clock 30, endpoint 173246573 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨4321399762, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4321399762 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 3751443 (mod 8388608): B = 4321662418 (mod 9663676416), clock 30, endpoint 173257103 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨4321662418, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4321662418 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 3751544 (mod 8388608): B = 4321778770 (mod 9663676416), clock 30, endpoint 519785300 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨4321778770, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4321778770 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 3753127 (mod 8388608): B = 4323602386 (mod 9663676416), clock 30, endpoint 520004630 + 1162261467 z. -/
def route164 : Chain :=
  ⟨⟨4323602386, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4323602386 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 3753201 (mod 8388608): B = 4323687634 (mod 9663676416), clock 30, endpoint 520014881 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨4323687634, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4323687634 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 3753255 (mod 8388608): B = 4323749842 (mod 9663676416), clock 30, endpoint 57780263 + 129140163 z. -/
def route166 : Chain :=
  ⟨⟨4323749842, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4323749842 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 3753407 (mod 8388608): B = 4323924946 (mod 9663676416), clock 30, endpoint 57782603 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨4323924946, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4323924946 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 3753635 (mod 8388608): B = 4324187602 (mod 9663676416), clock 30, endpoint 57786113 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨4324187602, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4324187602 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 3753749 (mod 8388608): B = 4324318930 (mod 9663676416), clock 30, endpoint 57787868 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨4324318930, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4324318930 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 3753823 (mod 8388608): B = 4324404178 (mod 9663676416), clock 30, endpoint 1560303182 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨4324404178, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4324404178 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 3754091 (mod 8388608): B = 4324712914 (mod 9663676416), clock 30, endpoint 57793133 + 129140163 z. -/
def route171 : Chain :=
  ⟨⟨4324712914, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4324712914 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 3754626 (mod 8388608): B = 4325329234 (mod 9663676416), clock 30, endpoint 1560636953 + 3486784401 z. -/
def route172 : Chain :=
  ⟨⟨4325329234, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4325329234 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 3754775 (mod 8388608): B = 4325500882 (mod 9663676416), clock 30, endpoint 57803663 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨4325500882, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4325500882 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 3754841 (mod 8388608): B = 4325576914 (mod 9663676416), clock 30, endpoint 173414036 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨4325576914, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4325576914 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 3755003 (mod 8388608): B = 4325763538 (mod 9663676416), clock 30, endpoint 57807173 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨4325763538, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4325763538 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 3755117 (mod 8388608): B = 4325894866 (mod 9663676416), clock 30, endpoint 57808928 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨4325894866, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4325894866 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 3755122 (mod 8388608): B = 4325900626 (mod 9663676416), clock 30, endpoint 173427014 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨4325900626, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4325900626 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 3755243 (mod 8388608): B = 4326040018 (mod 9663676416), clock 30, endpoint 173432603 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨4326040018, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4326040018 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 3755459 (mod 8388608): B = 4326288850 (mod 9663676416), clock 30, endpoint 57814193 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨4326288850, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4326288850 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 3756286 (mod 8388608): B = 4327241554 (mod 9663676416), clock 30, endpoint 520442315 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨4327241554, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4327241554 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 3756485 (mod 8388608): B = 4327470802 (mod 9663676416), clock 30, endpoint 57829988 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨4327470802, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4327470802 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 3756515 (mod 8388608): B = 4327505362 (mod 9663676416), clock 30, endpoint 6425606 + 14348907 z. -/
def route182 : Chain :=
  ⟨⟨4327505362, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4327505362 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 3756569 (mod 8388608): B = 4327567570 (mod 9663676416), clock 30, endpoint 57831281 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨4327567570, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4327567570 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 3756599 (mod 8388608): B = 4327602130 (mod 9663676416), clock 30, endpoint 57831743 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨4327602130, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4327602130 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 3757014 (mod 8388608): B = 4328080210 (mod 9663676416), clock 30, endpoint 520543181 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨4328080210, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4328080210 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 3757095 (mod 8388608): B = 4328173522 (mod 9663676416), clock 30, endpoint 520554404 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨4328173522, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4328173522 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 3757106 (mod 8388608): B = 4328186194 (mod 9663676416), clock 30, endpoint 173518643 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨4328186194, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4328186194 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 3757283 (mod 8388608): B = 4328390098 (mod 9663676416), clock 30, endpoint 57842273 + 129140163 z. -/
def route188 : Chain :=
  ⟨⟨4328390098, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4328390098 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 3757703 (mod 8388608): B = 4328873938 (mod 9663676416), clock 30, endpoint 520638644 + 1162261467 z. -/
def route189 : Chain :=
  ⟨⟨4328873938, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4328873938 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 3758246 (mod 8388608): B = 4329499474 (mod 9663676416), clock 30, endpoint 173571293 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨4329499474, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4329499474 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 3758398 (mod 8388608): B = 4329674578 (mod 9663676416), clock 30, endpoint 173578313 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨4329674578, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4329674578 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 3759158 (mod 8388608): B = 4330550098 (mod 9663676416), clock 30, endpoint 173613413 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨4330550098, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4330550098 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 3759816 (mod 8388608): B = 4331308114 (mod 9663676416), clock 30, endpoint 520931405 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨4331308114, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4331308114 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 3760019 (mod 8388608): B = 4331541970 (mod 9663676416), clock 30, endpoint 57884393 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨4331541970, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4331541970 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 3760582 (mod 8388608): B = 4332190546 (mod 9663676416), clock 30, endpoint 57893060 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨4332190546, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4332190546 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 3760946 (mod 8388608): B = 4332609874 (mod 9663676416), clock 30, endpoint 521087969 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨4332609874, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4332609874 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 3761848 (mod 8388608): B = 4333648978 (mod 9663676416), clock 30, endpoint 521212943 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨4333648978, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4333648978 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 3762024 (mod 8388608): B = 4333851730 (mod 9663676416), clock 30, endpoint 1563711986 + 3486784401 z. -/
def route198 : Chain :=
  ⟨⟨4333851730, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4333851730 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 3762246 (mod 8388608): B = 4334107474 (mod 9663676416), clock 30, endpoint 19306226 + 43046721 z. -/
def route199 : Chain :=
  ⟨⟨4334107474, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4334107474 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 3762818 (mod 8388608): B = 4334766418 (mod 9663676416), clock 30, endpoint 1564042016 + 3486784401 z. -/
def route200 : Chain :=
  ⟨⟨4334766418, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4334766418 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 3762936 (mod 8388608): B = 4334902354 (mod 9663676416), clock 30, endpoint 1564091066 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨4334902354, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4334902354 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 3763977 (mod 8388608): B = 4336101586 (mod 9663676416), clock 30, endpoint 173835974 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨4336101586, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4336101586 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 3763978 (mod 8388608): B = 4336102738 (mod 9663676416), clock 30, endpoint 57945341 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨4336102738, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4336102738 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 3764145 (mod 8388608): B = 4336295122 (mod 9663676416), clock 30, endpoint 521531198 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨4336295122, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4336295122 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 3764976 (mod 8388608): B = 4337252434 (mod 9663676416), clock 30, endpoint 521646338 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨4337252434, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4337252434 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 3765144 (mod 8388608): B = 4337445970 (mod 9663676416), clock 30, endpoint 521669612 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨4337445970, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4337445970 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 3765368 (mod 8388608): B = 4337704018 (mod 9663676416), clock 30, endpoint 1565101946 + 3486784401 z. -/
def route207 : Chain :=
  ⟨⟨4337704018, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4337704018 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 3765752 (mod 8388608): B = 4338146386 (mod 9663676416), clock 30, endpoint 521753852 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨4338146386, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4338146386 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 3765887 (mod 8388608): B = 4338301906 (mod 9663676416), clock 30, endpoint 19324910 + 43046721 z. -/
def route209 : Chain :=
  ⟨⟨4338301906, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4338301906 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 3765919 (mod 8388608): B = 4338338770 (mod 9663676416), clock 30, endpoint 521776991 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨4338338770, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4338338770 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 3766280 (mod 8388608): B = 4338754642 (mod 9663676416), clock 30, endpoint 173942336 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨4338754642, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4338754642 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 3766447 (mod 8388608): B = 4338947026 (mod 9663676416), clock 30, endpoint 173950049 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨4338947026, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4338947026 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 3766451 (mod 8388608): B = 4338951634 (mod 9663676416), clock 30, endpoint 521850701 + 1162261467 z. -/
def route213 : Chain :=
  ⟨⟨4338951634, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4338951634 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 3766485 (mod 8388608): B = 4338990802 (mod 9663676416), clock 30, endpoint 173951804 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨4338990802, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4338990802 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 3766593 (mod 8388608): B = 4339115218 (mod 9663676416), clock 30, endpoint 57985598 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨4339115218, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4339115218 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 3766811 (mod 8388608): B = 4339366354 (mod 9663676416), clock 30, endpoint 521900579 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨4339366354, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4339366354 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 3766949 (mod 8388608): B = 4339525330 (mod 9663676416), clock 30, endpoint 57991079 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨4339525330, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4339525330 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 3766967 (mod 8388608): B = 4339546066 (mod 9663676416), clock 30, endpoint 1565766578 + 3486784401 z. -/
def route218 : Chain :=
  ⟨⟨4339546066, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4339546066 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 3767176 (mod 8388608): B = 4339786834 (mod 9663676416), clock 30, endpoint 521951150 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨4339786834, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4339786834 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 3767225 (mod 8388608): B = 4339843282 (mod 9663676416), clock 30, endpoint 57995327 + 129140163 z. -/
def route220 : Chain :=
  ⟨⟨4339843282, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4339843282 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 3768275 (mod 8388608): B = 4341052882 (mod 9663676416), clock 30, endpoint 522103421 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨4341052882, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4341052882 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 3768795 (mod 8388608): B = 4341651922 (mod 9663676416), clock 30, endpoint 174058490 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨4341651922, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4341651922 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 3769087 (mod 8388608): B = 4341988306 (mod 9663676416), clock 30, endpoint 58023992 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨4341988306, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4341988306 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 3769695 (mod 8388608): B = 4342688722 (mod 9663676416), clock 30, endpoint 58033352 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨4342688722, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4342688722 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 3769827 (mod 8388608): B = 4342840786 (mod 9663676416), clock 30, endpoint 58035386 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨4342840786, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4342840786 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 3769923 (mod 8388608): B = 4342951378 (mod 9663676416), clock 30, endpoint 58036862 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨4342951378, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4342951378 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 3770384 (mod 8388608): B = 4343482450 (mod 9663676416), clock 30, endpoint 174131876 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨4343482450, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4343482450 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 3770607 (mod 8388608): B = 4343739346 (mod 9663676416), clock 30, endpoint 58047392 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨4343739346, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4343739346 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 3771714 (mod 8388608): B = 4345014610 (mod 9663676416), clock 30, endpoint 174193301 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨4345014610, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4345014610 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 3771859 (mod 8388608): B = 4345181650 (mod 9663676416), clock 30, endpoint 1567799975 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨4345181650, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4345181650 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 3772118 (mod 8388608): B = 4345480018 (mod 9663676416), clock 30, endpoint 522635876 + 1162261467 z. -/
def route231 : Chain :=
  ⟨⟨4345480018, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4345480018 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 3772431 (mod 8388608): B = 4345840594 (mod 9663676416), clock 30, endpoint 58075472 + 129140163 z. -/
def route232 : Chain :=
  ⟨⟨4345840594, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4345840594 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 3772618 (mod 8388608): B = 4346056018 (mod 9663676416), clock 30, endpoint 522705152 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨4346056018, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346056018 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 3772659 (mod 8388608): B = 4346103250 (mod 9663676416), clock 30, endpoint 58078982 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨4346103250, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346103250 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 3772710 (mod 8388608): B = 4346162002 (mod 9663676416), clock 30, endpoint 174239300 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨4346162002, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346162002 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 3772727 (mod 8388608): B = 4346181586 (mod 9663676416), clock 30, endpoint 19360010 + 43046721 z. -/
def route236 : Chain :=
  ⟨⟨4346181586, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346181586 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 3772752 (mod 8388608): B = 4346210386 (mod 9663676416), clock 30, endpoint 522723719 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨4346210386, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346210386 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 3772822 (mod 8388608): B = 4346291026 (mod 9663676416), clock 30, endpoint 1568200250 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨4346291026, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346291026 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 3773394 (mod 8388608): B = 4346949970 (mod 9663676416), clock 30, endpoint 174270890 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨4346949970, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346949970 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 3773786 (mod 8388608): B = 4347401554 (mod 9663676416), clock 30, endpoint 522866981 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨4347401554, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4347401554 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 3774078 (mod 8388608): B = 4347737938 (mod 9663676416), clock 30, endpoint 174302480 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨4347737938, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4347737938 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 3774367 (mod 8388608): B = 4348070866 (mod 9663676416), clock 30, endpoint 174315827 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨4348070866, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4348070866 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 3774587 (mod 8388608): B = 4348324306 (mod 9663676416), clock 30, endpoint 174325988 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨4348324306, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4348324306 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 3774711 (mod 8388608): B = 4348467154 (mod 9663676416), clock 30, endpoint 58110572 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨4348467154, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4348467154 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 3775806 (mod 8388608): B = 4349728594 (mod 9663676416), clock 30, endpoint 58127429 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨4349728594, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4349728594 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 3776170 (mod 8388608): B = 4350147922 (mod 9663676416), clock 30, endpoint 523197290 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨4350147922, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4350147922 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 3776248 (mod 8388608): B = 4350237778 (mod 9663676416), clock 30, endpoint 523208099 + 1162261467 z. -/
def route247 : Chain :=
  ⟨⟨4350237778, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4350237778 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 3776302 (mod 8388608): B = 4350299986 (mod 9663676416), clock 30, endpoint 1569646736 + 3486784401 z. -/
def route248 : Chain :=
  ⟨⟨4350299986, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4350299986 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 3776343 (mod 8388608): B = 4350347218 (mod 9663676416), clock 30, endpoint 174407087 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨4350347218, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4350347218 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 3776398 (mod 8388608): B = 4350410578 (mod 9663676416), clock 30, endpoint 523228880 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨4350410578, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4350410578 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 3776414 (mod 8388608): B = 4350429010 (mod 9663676416), clock 30, endpoint 58136789 + 129140163 z. -/
def route251 : Chain :=
  ⟨⟨4350429010, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4350429010 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 3776512 (mod 8388608): B = 4350541906 (mod 9663676416), clock 30, endpoint 523244675 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨4350541906, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4350541906 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 3776664 (mod 8388608): B = 4350717010 (mod 9663676416), clock 30, endpoint 523265735 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨4350717010, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4350717010 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 3776982 (mod 8388608): B = 4351083346 (mod 9663676416), clock 30, endpoint 1569929384 + 3486784401 z. -/
def route254 : Chain :=
  ⟨⟨4351083346, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4351083346 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 3777495 (mod 8388608): B = 4351674322 (mod 9663676416), clock 30, endpoint 4710427850 + 10460353203 z. -/
def route255 : Chain :=
  ⟨⟨4351674322, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4351674322 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 3777856 (mod 8388608): B = 4352090194 (mod 9663676416), clock 30, endpoint 1570292669 + 3486784401 z. -/
def route256 : Chain :=
  ⟨⟨4352090194, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4352090194 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 3778516 (mod 8388608): B = 4352850514 (mod 9663676416), clock 30, endpoint 523522334 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨4352850514, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4352850514 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 3779454 (mod 8388608): B = 4353931090 (mod 9663676416), clock 30, endpoint 58183589 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨4353931090, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4353931090 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 3780062 (mod 8388608): B = 4354631506 (mod 9663676416), clock 30, endpoint 58192949 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨4354631506, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4354631506 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 3780143 (mod 8388608): B = 4354724818 (mod 9663676416), clock 30, endpoint 174582587 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨4354724818, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4354724818 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 3780713 (mod 8388608): B = 4355381458 (mod 9663676416), clock 30, endpoint 174608912 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨4355381458, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4355381458 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 3780746 (mod 8388608): B = 4355419474 (mod 9663676416), clock 30, endpoint 58203479 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨4355419474, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4355419474 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 3781253 (mod 8388608): B = 4356003538 (mod 9663676416), clock 30, endpoint 174633851 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨4356003538, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4356003538 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 3781291 (mod 8388608): B = 4356047314 (mod 9663676416), clock 30, endpoint 174635606 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨4356047314, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4356047314 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 3781487 (mod 8388608): B = 4356273106 (mod 9663676416), clock 30, endpoint 523933973 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨4356273106, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4356273106 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 3782378 (mod 8388608): B = 4357299538 (mod 9663676416), clock 30, endpoint 174685808 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨4357299538, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4357299538 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 3782530 (mod 8388608): B = 4357474642 (mod 9663676416), clock 30, endpoint 174692828 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨4357474642, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4357474642 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 3782606 (mod 8388608): B = 4357562194 (mod 9663676416), clock 30, endpoint 174696338 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨4357562194, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4357562194 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 3782735 (mod 8388608): B = 4357710802 (mod 9663676416), clock 30, endpoint 174702296 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨4357710802, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4357710802 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 3782739 (mod 8388608): B = 4357715410 (mod 9663676416), clock 30, endpoint 4716966980 + 10460353203 z. -/
def route270 : Chain :=
  ⟨⟨4357715410, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4357715410 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 3783001 (mod 8388608): B = 4358017234 (mod 9663676416), clock 30, endpoint 174714581 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨4358017234, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4358017234 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 3783294 (mod 8388608): B = 4358354770 (mod 9663676416), clock 30, endpoint 524184338 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨4358354770, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4358354770 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 3783550 (mod 8388608): B = 4358649682 (mod 9663676416), clock 30, endpoint 19415549 + 43046721 z. -/
def route273 : Chain :=
  ⟨⟨4358649682, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4358649682 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 3785321 (mod 8388608): B = 4360689874 (mod 9663676416), clock 30, endpoint 524465183 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨4360689874, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4360689874 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 3785354 (mod 8388608): B = 4360727890 (mod 9663676416), clock 30, endpoint 4720227797 + 10460353203 z. -/
def route275 : Chain :=
  ⟨⟨4360727890, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4360727890 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 3785831 (mod 8388608): B = 4361277394 (mod 9663676416), clock 30, endpoint 58281761 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨4361277394, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4361277394 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 3786505 (mod 8388608): B = 4362053842 (mod 9663676416), clock 30, endpoint 174876410 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨4362053842, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4362053842 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 3786672 (mod 8388608): B = 4362246226 (mod 9663676416), clock 30, endpoint 174884123 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨4362246226, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4362246226 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 3786895 (mod 8388608): B = 4362503122 (mod 9663676416), clock 30, endpoint 58298141 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨4362503122, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4362503122 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 3786945 (mod 8388608): B = 4362560722 (mod 9663676416), clock 30, endpoint 524690192 + 1162261467 z. -/
def route280 : Chain :=
  ⟨⟨4362560722, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4362560722 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 3787007 (mod 8388608): B = 4362632146 (mod 9663676416), clock 30, endpoint 1574096348 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨4362632146, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4362632146 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 3787064 (mod 8388608): B = 4362697810 (mod 9663676416), clock 30, endpoint 4722360122 + 10460353203 z. -/
def route282 : Chain :=
  ⟨⟨4362697810, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4362697810 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 3787102 (mod 8388608): B = 4362741586 (mod 9663676416), clock 30, endpoint 524711945 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨4362741586, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4362741586 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 3787533 (mod 8388608): B = 4363238098 (mod 9663676416), clock 30, endpoint 19435988 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨4363238098, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4363238098 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 3787592 (mod 8388608): B = 4363306066 (mod 9663676416), clock 30, endpoint 174926612 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨4363306066, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4363306066 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 3787949 (mod 8388608): B = 4363717330 (mod 9663676416), clock 30, endpoint 174943100 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨4363717330, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4363717330 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 3788838 (mod 8388608): B = 4364741458 (mod 9663676416), clock 30, endpoint 174984158 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨4364741458, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4364741458 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 3788926 (mod 8388608): B = 4364842834 (mod 9663676416), clock 30, endpoint 524964665 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨4364842834, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4364842834 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 3789382 (mod 8388608): B = 4365368146 (mod 9663676416), clock 30, endpoint 525027845 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨4365368146, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4365368146 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 3789671 (mod 8388608): B = 4365701074 (mod 9663676416), clock 30, endpoint 525067886 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨4365701074, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4365701074 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 3789826 (mod 8388608): B = 4365879634 (mod 9663676416), clock 30, endpoint 175029788 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨4365879634, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4365879634 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 3790014 (mod 8388608): B = 4366096210 (mod 9663676416), clock 30, endpoint 175038470 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨4366096210, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4366096210 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 3790290 (mod 8388608): B = 4366414162 (mod 9663676416), clock 30, endpoint 175051217 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨4366414162, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4366414162 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 3790712 (mod 8388608): B = 4366900306 (mod 9663676416), clock 30, endpoint 525212120 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨4366900306, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4366900306 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 3791030 (mod 8388608): B = 4367266642 (mod 9663676416), clock 30, endpoint 58361798 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨4367266642, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4367266642 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 3791850 (mod 8388608): B = 4368211282 (mod 9663676416), clock 30, endpoint 525369791 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨4368211282, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4368211282 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 3792208 (mod 8388608): B = 4368623698 (mod 9663676416), clock 30, endpoint 58379933 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨4368623698, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4368623698 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 3792367 (mod 8388608): B = 4368806866 (mod 9663676416), clock 30, endpoint 58382381 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨4368806866, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4368806866 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 3792458 (mod 8388608): B = 4368911698 (mod 9663676416), clock 30, endpoint 525454031 + 1162261467 z. -/
def route299 : Chain :=
  ⟨⟨4368911698, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4368911698 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 3792724 (mod 8388608): B = 4369218130 (mod 9663676416), clock 30, endpoint 525490886 + 1162261467 z. -/
def route300 : Chain :=
  ⟨⟨4369218130, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4369218130 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 3792816 (mod 8388608): B = 4369324114 (mod 9663676416), clock 30, endpoint 58389293 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨4369324114, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4369324114 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 3792939 (mod 8388608): B = 4369465810 (mod 9663676416), clock 30, endpoint 1576562024 + 3486784401 z. -/
def route302 : Chain :=
  ⟨⟨4369465810, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4369465810 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 3793327 (mod 8388608): B = 4369912786 (mod 9663676416), clock 30, endpoint 4730169899 + 10460353203 z. -/
def route303 : Chain :=
  ⟨⟨4369912786, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4369912786 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 3793532 (mod 8388608): B = 4370148946 (mod 9663676416), clock 30, endpoint 525602837 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨4370148946, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4370148946 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 3793812 (mod 8388608): B = 4370471506 (mod 9663676416), clock 30, endpoint 1576924892 + 3486784401 z. -/
def route305 : Chain :=
  ⟨⟨4370471506, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4370471506 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 3794131 (mod 8388608): B = 4370838994 (mod 9663676416), clock 30, endpoint 19469846 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨4370838994, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4370838994 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 3794265 (mod 8388608): B = 4370993362 (mod 9663676416), clock 30, endpoint 175234799 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨4370993362, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4370993362 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 3794526 (mod 8388608): B = 4371294034 (mod 9663676416), clock 30, endpoint 58415618 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨4371294034, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4371294034 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 3794804 (mod 8388608): B = 4371614290 (mod 9663676416), clock 30, endpoint 525779075 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨4371614290, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4371614290 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 3794982 (mod 8388608): B = 4371819346 (mod 9663676416), clock 30, endpoint 58422638 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨4371819346, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4371819346 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 3795001 (mod 8388608): B = 4371841234 (mod 9663676416), clock 30, endpoint 175268792 + 387420489 z. -/
def route311 : Chain :=
  ⟨⟨4371841234, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4371841234 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 3795051 (mod 8388608): B = 4371898834 (mod 9663676416), clock 30, endpoint 525813302 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨4371898834, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4371898834 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 3795103 (mod 8388608): B = 4371958738 (mod 9663676416), clock 30, endpoint 525820502 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨4371958738, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4371958738 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 3795177 (mod 8388608): B = 4372043986 (mod 9663676416), clock 30, endpoint 175276919 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨4372043986, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4372043986 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 3795987 (mod 8388608): B = 4372977106 (mod 9663676416), clock 30, endpoint 525942983 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨4372977106, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4372977106 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 3796411 (mod 8388608): B = 4373465554 (mod 9663676416), clock 30, endpoint 19481546 + 43046721 z. -/
def route316 : Chain :=
  ⟨⟨4373465554, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4373465554 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 3796431 (mod 8388608): B = 4373488594 (mod 9663676416), clock 30, endpoint 175334834 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨4373488594, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4373488594 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 3796659 (mod 8388608): B = 4373751250 (mod 9663676416), clock 30, endpoint 175345364 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨4373751250, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4373751250 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 3796922 (mod 8388608): B = 4374054226 (mod 9663676416), clock 30, endpoint 526072529 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨4374054226, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4374054226 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 3796977 (mod 8388608): B = 4374117586 (mod 9663676416), clock 30, endpoint 526080149 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨4374117586, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4374117586 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 3797107 (mod 8388608): B = 4374267346 (mod 9663676416), clock 30, endpoint 526098161 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨4374267346, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4374267346 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 3797127 (mod 8388608): B = 4374290386 (mod 9663676416), clock 30, endpoint 526100933 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨4374290386, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4374290386 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 3797161 (mod 8388608): B = 4374329554 (mod 9663676416), clock 30, endpoint 175368548 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨4374329554, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4374329554 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 3797302 (mod 8388608): B = 4374491986 (mod 9663676416), clock 30, endpoint 526125179 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨4374491986, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4374491986 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 3797343 (mod 8388608): B = 4374539218 (mod 9663676416), clock 30, endpoint 175376954 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨4374539218, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4374539218 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 3797618 (mod 8388608): B = 4374856018 (mod 9663676416), clock 30, endpoint 526168961 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨4374856018, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4374856018 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 3797655 (mod 8388608): B = 4374898642 (mod 9663676416), clock 30, endpoint 175391363 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨4374898642, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4374898642 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 3797925 (mod 8388608): B = 4375209682 (mod 9663676416), clock 30, endpoint 526211498 + 1162261467 z. -/
def route328 : Chain :=
  ⟨⟨4375209682, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4375209682 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 3798371 (mod 8388608): B = 4375723474 (mod 9663676416), clock 30, endpoint 58474811 + 129140163 z. -/
def route329 : Chain :=
  ⟨⟨4375723474, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4375723474 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 3798631 (mod 8388608): B = 4376022994 (mod 9663676416), clock 30, endpoint 1578927944 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨4376022994, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4376022994 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 3798805 (mod 8388608): B = 4376223442 (mod 9663676416), clock 30, endpoint 19493831 + 43046721 z. -/
def route331 : Chain :=
  ⟨⟨4376223442, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4376223442 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 3798894 (mod 8388608): B = 4376325970 (mod 9663676416), clock 30, endpoint 175448585 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨4376325970, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4376325970 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 3799160 (mod 8388608): B = 4376632402 (mod 9663676416), clock 30, endpoint 175460870 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨4376632402, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4376632402 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 3800583 (mod 8388608): B = 4378271698 (mod 9663676416), clock 30, endpoint 526579769 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨4378271698, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4378271698 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 3801137 (mod 8388608): B = 4378909906 (mod 9663676416), clock 30, endpoint 526656527 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨4378909906, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4378909906 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 3801193 (mod 8388608): B = 4378974418 (mod 9663676416), clock 30, endpoint 526664288 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨4378974418, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4378974418 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 3801280 (mod 8388608): B = 4379074642 (mod 9663676416), clock 30, endpoint 1580029019 + 3486784401 z. -/
def route337 : Chain :=
  ⟨⟨4379074642, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4379074642 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 3801435 (mod 8388608): B = 4379253202 (mod 9663676416), clock 30, endpoint 58521980 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨4379253202, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4379253202 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 3801877 (mod 8388608): B = 4379762386 (mod 9663676416), clock 30, endpoint 526759058 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨4379762386, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4379762386 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 3801991 (mod 8388608): B = 4379893714 (mod 9663676416), clock 30, endpoint 526774853 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨4379893714, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4379893714 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 3802118 (mod 8388608): B = 4380040018 (mod 9663676416), clock 30, endpoint 19510832 + 43046721 z. -/
def route341 : Chain :=
  ⟨⟨4380040018, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4380040018 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 3802580 (mod 8388608): B = 4380572242 (mod 9663676416), clock 30, endpoint 175618820 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨4380572242, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4380572242 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 3803378 (mod 8388608): B = 4381491538 (mod 9663676416), clock 30, endpoint 175655675 + 387420489 z. -/
def route343 : Chain :=
  ⟨⟨4381491538, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4381491538 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 3803438 (mod 8388608): B = 4381560658 (mod 9663676416), clock 30, endpoint 1580926007 + 3486784401 z. -/
def route344 : Chain :=
  ⟨⟨4381560658, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4381560658 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 3803508 (mod 8388608): B = 4381641298 (mod 9663676416), clock 30, endpoint 1580955104 + 3486784401 z. -/
def route345 : Chain :=
  ⟨⟨4381641298, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4381641298 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 3803960 (mod 8388608): B = 4382162002 (mod 9663676416), clock 30, endpoint 527047661 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨4382162002, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4382162002 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 3804178 (mod 8388608): B = 4382413138 (mod 9663676416), clock 30, endpoint 527077865 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨4382413138, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4382413138 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 3804207 (mod 8388608): B = 4382446546 (mod 9663676416), clock 30, endpoint 1581245651 + 3486784401 z. -/
def route348 : Chain :=
  ⟨⟨4382446546, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4382446546 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 3804282 (mod 8388608): B = 4382532946 (mod 9663676416), clock 30, endpoint 527092274 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨4382532946, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4382532946 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 3804549 (mod 8388608): B = 4382840530 (mod 9663676416), clock 30, endpoint 1581387806 + 3486784401 z. -/
def route350 : Chain :=
  ⟨⟨4382840530, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4382840530 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 3804733 (mod 8388608): B = 4383052498 (mod 9663676416), clock 30, endpoint 19524251 + 43046721 z. -/
def route351 : Chain :=
  ⟨⟨4383052498, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4383052498 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 3805463 (mod 8388608): B = 4383893458 (mod 9663676416), clock 30, endpoint 58583990 + 129140163 z. -/
def route352 : Chain :=
  ⟨⟨4383893458, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4383893458 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 3805742 (mod 8388608): B = 4384214866 (mod 9663676416), clock 30, endpoint 175764854 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨4384214866, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4384214866 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 3805959 (mod 8388608): B = 4384464850 (mod 9663676416), clock 30, endpoint 527324627 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨4384464850, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4384464850 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 3806147 (mod 8388608): B = 4384681426 (mod 9663676416), clock 30, endpoint 58594520 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨4384681426, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4384681426 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 3806350 (mod 8388608): B = 4384915282 (mod 9663676416), clock 30, endpoint 175792934 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨4384915282, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4384915282 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 3806567 (mod 8388608): B = 4385165266 (mod 9663676416), clock 30, endpoint 527408867 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨4385165266, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4385165266 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 3806899 (mod 8388608): B = 4385547730 (mod 9663676416), clock 30, endpoint 527454866 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨4385547730, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4385547730 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 3807283 (mod 8388608): B = 4385990098 (mod 9663676416), clock 30, endpoint 1582524209 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨4385990098, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4385990098 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 3807345 (mod 8388608): B = 4386061522 (mod 9663676416), clock 30, endpoint 527516660 + 1162261467 z. -/
def route360 : Chain :=
  ⟨⟨4386061522, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4386061522 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 3807654 (mod 8388608): B = 4386417490 (mod 9663676416), clock 30, endpoint 527559473 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨4386417490, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4386417490 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 3807687 (mod 8388608): B = 4386455506 (mod 9663676416), clock 30, endpoint 527564045 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨4386455506, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4386455506 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 3807834 (mod 8388608): B = 4386624850 (mod 9663676416), clock 30, endpoint 527584412 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨4386624850, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4386624850 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 3807882 (mod 8388608): B = 4386680146 (mod 9663676416), clock 30, endpoint 527591063 + 1162261467 z. -/
def route364 : Chain :=
  ⟨⟨4386680146, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4386680146 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 3808432 (mod 8388608): B = 4387313746 (mod 9663676416), clock 30, endpoint 175889090 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨4387313746, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4387313746 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 3808510 (mod 8388608): B = 4387403602 (mod 9663676416), clock 30, endpoint 58630898 + 129140163 z. -/
def route366 : Chain :=
  ⟨⟨4387403602, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4387403602 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 3808524 (mod 8388608): B = 4387419730 (mod 9663676416), clock 30, endpoint 175893338 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨4387419730, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4387419730 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 3808615 (mod 8388608): B = 4387524562 (mod 9663676416), clock 30, endpoint 175897541 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨4387524562, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4387524562 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 3808670 (mod 8388608): B = 4387587922 (mod 9663676416), clock 30, endpoint 527700242 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨4387587922, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4387587922 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 3808842 (mod 8388608): B = 4387786066 (mod 9663676416), clock 30, endpoint 1583172218 + 3486784401 z. -/
def route370 : Chain :=
  ⟨⟨4387786066, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4387786066 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 3809094 (mod 8388608): B = 4388076370 (mod 9663676416), clock 30, endpoint 58639889 + 129140163 z. -/
def route371 : Chain :=
  ⟨⟨4388076370, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4388076370 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 3809126 (mod 8388608): B = 4388113234 (mod 9663676416), clock 30, endpoint 527763422 + 1162261467 z. -/
def route372 : Chain :=
  ⟨⟨4388113234, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4388113234 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 3809890 (mod 8388608): B = 4388993362 (mod 9663676416), clock 30, endpoint 1583607827 + 3486784401 z. -/
def route373 : Chain :=
  ⟨⟨4388993362, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4388993362 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 3810142 (mod 8388608): B = 4389283666 (mod 9663676416), clock 30, endpoint 175968065 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨4389283666, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4389283666 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 3810783 (mod 8388608): B = 4390022098 (mod 9663676416), clock 30, endpoint 527993003 + 1162261467 z. -/
def route375 : Chain :=
  ⟨⟨4390022098, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4390022098 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 3811110 (mod 8388608): B = 4390398802 (mod 9663676416), clock 30, endpoint 19556975 + 43046721 z. -/
def route376 : Chain :=
  ⟨⟨4390398802, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4390398802 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 3811351 (mod 8388608): B = 4390676434 (mod 9663676416), clock 30, endpoint 176023901 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨4390676434, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4390676434 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 3812211 (mod 8388608): B = 4391667154 (mod 9663676416), clock 30, endpoint 528190856 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨4391667154, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4391667154 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 3812450 (mod 8388608): B = 4391942482 (mod 9663676416), clock 30, endpoint 528223970 + 1162261467 z. -/
def route379 : Chain :=
  ⟨⟨4391942482, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4391942482 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 3812472 (mod 8388608): B = 4391967826 (mod 9663676416), clock 30, endpoint 528227021 + 1162261467 z. -/
def route380 : Chain :=
  ⟨⟨4391967826, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4391967826 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 3812792 (mod 8388608): B = 4392336466 (mod 9663676416), clock 30, endpoint 528271355 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨4392336466, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4392336466 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 3812866 (mod 8388608): B = 4392421714 (mod 9663676416), clock 30, endpoint 58697957 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨4392421714, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4392421714 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 3813031 (mod 8388608): B = 4392611794 (mod 9663676416), clock 30, endpoint 176101490 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨4392611794, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4392611794 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 3813162 (mod 8388608): B = 4392762706 (mod 9663676416), clock 30, endpoint 528322619 + 1162261467 z. -/
def route384 : Chain :=
  ⟨⟨4392762706, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4392762706 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 3813286 (mod 8388608): B = 4392905554 (mod 9663676416), clock 30, endpoint 528339800 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨4392905554, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4392905554 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 3813289 (mod 8388608): B = 4392909010 (mod 9663676416), clock 30, endpoint 176113406 + 387420489 z. -/
def route386 : Chain :=
  ⟨⟨4392909010, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4392909010 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 3813362 (mod 8388608): B = 4392993106 (mod 9663676416), clock 30, endpoint 528350330 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨4392993106, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4392993106 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 3813943 (mod 8388608): B = 4393662418 (mod 9663676416), clock 30, endpoint 176143610 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨4393662418, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4393662418 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 3814004 (mod 8388608): B = 4393732690 (mod 9663676416), clock 30, endpoint 176146427 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨4393732690, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4393732690 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 3814530 (mod 8388608): B = 4394338642 (mod 9663676416), clock 30, endpoint 528512159 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨4394338642, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4394338642 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 3814551 (mod 8388608): B = 4394362834 (mod 9663676416), clock 30, endpoint 176171690 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨4394362834, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4394362834 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 3815657 (mod 8388608): B = 4395636946 (mod 9663676416), clock 30, endpoint 528668309 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨4395636946, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4395636946 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 3815726 (mod 8388608): B = 4395716434 (mod 9663676416), clock 30, endpoint 4758100805 + 10460353203 z. -/
def route393 : Chain :=
  ⟨⟨4395716434, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4395716434 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 3815823 (mod 8388608): B = 4395828178 (mod 9663676416), clock 30, endpoint 58743479 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨4395828178, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4395828178 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 3816246 (mod 8388608): B = 4396315474 (mod 9663676416), clock 30, endpoint 176249972 + 387420489 z. -/
def route395 : Chain :=
  ⟨⟨4396315474, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4396315474 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 3816415 (mod 8388608): B = 4396510162 (mod 9663676416), clock 30, endpoint 528773330 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨4396510162, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4396510162 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 3816871 (mod 8388608): B = 4397035474 (mod 9663676416), clock 30, endpoint 528836510 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨4397035474, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4397035474 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 3818991 (mod 8388608): B = 4399477714 (mod 9663676416), clock 30, endpoint 58792250 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨4399477714, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4399477714 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 3819471 (mod 8388608): B = 4400030674 (mod 9663676416), clock 30, endpoint 58799639 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨4400030674, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4400030674 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 3820266 (mod 8388608): B = 4400946514 (mod 9663676416), clock 30, endpoint 529306895 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨4400946514, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4400946514 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 3820502 (mod 8388608): B = 4401218386 (mod 9663676416), clock 30, endpoint 176446532 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨4401218386, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401218386 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 3820662 (mod 8388608): B = 4401402706 (mod 9663676416), clock 30, endpoint 176453921 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨4401402706, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401402706 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 3820869 (mod 8388608): B = 4401641170 (mod 9663676416), clock 30, endpoint 6535685 + 14348907 z. -/
def route403 : Chain :=
  ⟨⟨4401641170, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401641170 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 3820894 (mod 8388608): B = 4401669970 (mod 9663676416), clock 30, endpoint 529393907 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨4401669970, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401669970 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 3820965 (mod 8388608): B = 4401751762 (mod 9663676416), clock 30, endpoint 176467916 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨4401751762, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401751762 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 3821160 (mod 8388608): B = 4401976402 (mod 9663676416), clock 30, endpoint 529430762 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨4401976402, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401976402 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 3822175 (mod 8388608): B = 4403145682 (mod 9663676416), clock 30, endpoint 1588714175 + 3486784401 z. -/
def route407 : Chain :=
  ⟨⟨4403145682, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4403145682 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 3822675 (mod 8388608): B = 4403721682 (mod 9663676416), clock 30, endpoint 176546891 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨4403721682, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4403721682 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 3823155 (mod 8388608): B = 4404274642 (mod 9663676416), clock 30, endpoint 176569058 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨4404274642, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4404274642 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 3823239 (mod 8388608): B = 4404371410 (mod 9663676416), clock 30, endpoint 1589156435 + 3486784401 z. -/
def route410 : Chain :=
  ⟨⟨4404371410, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4404371410 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 3823301 (mod 8388608): B = 4404442834 (mod 9663676416), clock 30, endpoint 19619534 + 43046721 z. -/
def route411 : Chain :=
  ⟨⟨4404442834, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4404442834 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 3823910 (mod 8388608): B = 4405144402 (mod 9663676416), clock 30, endpoint 58867976 + 129140163 z. -/
def route412 : Chain :=
  ⟨⟨4405144402, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4405144402 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 3824546 (mod 8388608): B = 4405877074 (mod 9663676416), clock 30, endpoint 176633300 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨4405877074, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4405877074 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 3825290 (mod 8388608): B = 4406734162 (mod 9663676416), clock 30, endpoint 176667662 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨4406734162, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4406734162 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 3825447 (mod 8388608): B = 4406915026 (mod 9663676416), clock 30, endpoint 4770222617 + 10460353203 z. -/
def route415 : Chain :=
  ⟨⟨4406915026, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4406915026 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 3825572 (mod 8388608): B = 4407059026 (mod 9663676416), clock 30, endpoint 176680685 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨4407059026, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4407059026 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 3825909 (mod 8388608): B = 4407447250 (mod 9663676416), clock 30, endpoint 19632917 + 43046721 z. -/
def route417 : Chain :=
  ⟨⟨4407447250, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4407447250 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 3827342 (mod 8388608): B = 4409098066 (mod 9663676416), clock 30, endpoint 176762432 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨4409098066, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4409098066 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 3827442 (mod 8388608): B = 4409213266 (mod 9663676416), clock 30, endpoint 1590903443 + 3486784401 z. -/
def route419 : Chain :=
  ⟨⟨4409213266, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4409213266 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 3827639 (mod 8388608): B = 4409440210 (mod 9663676416), clock 30, endpoint 176776148 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨4409440210, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4409440210 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 3827768 (mod 8388608): B = 4409588818 (mod 9663676416), clock 30, endpoint 1591038944 + 3486784401 z. -/
def route421 : Chain :=
  ⟨⟨4409588818, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4409588818 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 3827879 (mod 8388608): B = 4409716690 (mod 9663676416), clock 30, endpoint 530361695 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨4409716690, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4409716690 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 3828318 (mod 8388608): B = 4410222418 (mod 9663676416), clock 30, endpoint 1591267556 + 3486784401 z. -/
def route423 : Chain :=
  ⟨⟨4410222418, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4410222418 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 3828483 (mod 8388608): B = 4410412498 (mod 9663676416), clock 30, endpoint 176815127 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨4410412498, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4410412498 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 3828738 (mod 8388608): B = 4410706258 (mod 9663676416), clock 30, endpoint 530480711 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨4410706258, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4410706258 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 3828814 (mod 8388608): B = 4410793810 (mod 9663676416), clock 30, endpoint 530491241 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨4410793810, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4410793810 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 3828999 (mod 8388608): B = 4411006930 (mod 9663676416), clock 30, endpoint 530516873 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨4411006930, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4411006930 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 3829080 (mod 8388608): B = 4411100242 (mod 9663676416), clock 30, endpoint 530528096 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨4411100242, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4411100242 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 3829194 (mod 8388608): B = 4411231570 (mod 9663676416), clock 30, endpoint 530543891 + 1162261467 z. -/
def route429 : Chain :=
  ⟨⟨4411231570, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4411231570 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 3829922 (mod 8388608): B = 4412070226 (mod 9663676416), clock 30, endpoint 58960529 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨4412070226, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4412070226 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 3830003 (mod 8388608): B = 4412163538 (mod 9663676416), clock 30, endpoint 176885327 + 387420489 z. -/
def route431 : Chain :=
  ⟨⟨4412163538, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4412163538 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 3830068 (mod 8388608): B = 4412238418 (mod 9663676416), clock 30, endpoint 530664986 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨4412238418, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4412238418 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 3830110 (mod 8388608): B = 4412286802 (mod 9663676416), clock 30, endpoint 1592012414 + 3486784401 z. -/
def route433 : Chain :=
  ⟨⟨4412286802, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4412286802 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 3830231 (mod 8388608): B = 4412426194 (mod 9663676416), clock 30, endpoint 176895857 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨4412426194, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4412426194 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 3830362 (mod 8388608): B = 4412577106 (mod 9663676416), clock 30, endpoint 530705720 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨4412577106, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4412577106 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 3831767 (mod 8388608): B = 4414195666 (mod 9663676416), clock 30, endpoint 14334310415 + 31381059609 z. -/
def route436 : Chain :=
  ⟨⟨4414195666, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4414195666 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 3832073 (mod 8388608): B = 4414548178 (mod 9663676416), clock 30, endpoint 58993643 + 129140163 z. -/
def route437 : Chain :=
  ⟨⟨4414548178, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4414548178 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 3832085 (mod 8388608): B = 4414562002 (mod 9663676416), clock 30, endpoint 176981483 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨4414562002, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4414562002 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 3832221 (mod 8388608): B = 4414718674 (mod 9663676416), clock 30, endpoint 19665308 + 43046721 z. -/
def route439 : Chain :=
  ⟨⟨4414718674, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4414718674 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 3832771 (mod 8388608): B = 4415352274 (mod 9663676416), clock 30, endpoint 59004389 + 129140163 z. -/
def route440 : Chain :=
  ⟨⟨4415352274, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4415352274 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 3833683 (mod 8388608): B = 4416402898 (mod 9663676416), clock 30, endpoint 59018429 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨4416402898, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4416402898 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 3834181 (mod 8388608): B = 4416976594 (mod 9663676416), clock 30, endpoint 59026097 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨4416976594, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4416976594 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 3834277 (mod 8388608): B = 4417087186 (mod 9663676416), clock 30, endpoint 59027573 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨4417087186, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4417087186 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 3835126 (mod 8388608): B = 4418065234 (mod 9663676416), clock 30, endpoint 177121928 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨4418065234, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4418065234 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 3835315 (mod 8388608): B = 4418282962 (mod 9663676416), clock 30, endpoint 177130658 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨4418282962, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4418282962 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 3835506 (mod 8388608): B = 4418502994 (mod 9663676416), clock 30, endpoint 177139478 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨4418502994, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4418502994 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 3835810 (mod 8388608): B = 4418853202 (mod 9663676416), clock 30, endpoint 177153518 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨4418853202, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4418853202 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 3835960 (mod 8388608): B = 4419026002 (mod 9663676416), clock 30, endpoint 1594444007 + 3486784401 z. -/
def route448 : Chain :=
  ⟨⟨4419026002, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4419026002 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 3835987 (mod 8388608): B = 4419057106 (mod 9663676416), clock 30, endpoint 59053898 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨4419057106, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4419057106 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 3836077 (mod 8388608): B = 4419160786 (mod 9663676416), clock 30, endpoint 59055284 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨4419160786, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4419160786 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 3836152 (mod 8388608): B = 4419247186 (mod 9663676416), clock 30, endpoint 177169313 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨4419247186, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4419247186 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 3836198 (mod 8388608): B = 4419300178 (mod 9663676416), clock 30, endpoint 1594542935 + 3486784401 z. -/
def route452 : Chain :=
  ⟨⟨4419300178, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4419300178 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 3836402 (mod 8388608): B = 4419535186 (mod 9663676416), clock 30, endpoint 531542576 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨4419535186, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4419535186 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 3836671 (mod 8388608): B = 4419845074 (mod 9663676416), clock 30, endpoint 59064428 + 129140163 z. -/
def route454 : Chain :=
  ⟨⟨4419845074, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4419845074 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 3836992 (mod 8388608): B = 4420214866 (mod 9663676416), clock 30, endpoint 531624323 + 1162261467 z. -/
def route455 : Chain :=
  ⟨⟨4420214866, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4420214866 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 3837428 (mod 8388608): B = 4420717138 (mod 9663676416), clock 30, endpoint 531684731 + 1162261467 z. -/
def route456 : Chain :=
  ⟨⟨4420717138, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4420717138 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 3838090 (mod 8388608): B = 4421479762 (mod 9663676416), clock 30, endpoint 177258818 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨4421479762, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4421479762 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 3839851 (mod 8388608): B = 4423508434 (mod 9663676416), clock 30, endpoint 177340148 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨4423508434, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4423508434 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 3839888 (mod 8388608): B = 4423551058 (mod 9663676416), clock 30, endpoint 532025570 + 1162261467 z. -/
def route459 : Chain :=
  ⟨⟨4423551058, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4423551058 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 3840312 (mod 8388608): B = 4424039506 (mod 9663676416), clock 30, endpoint 59120480 + 129140163 z. -/
def route460 : Chain :=
  ⟨⟨4424039506, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4424039506 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 3840334 (mod 8388608): B = 4424064850 (mod 9663676416), clock 30, endpoint 532087364 + 1162261467 z. -/
def route461 : Chain :=
  ⟨⟨4424064850, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4424064850 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 3840388 (mod 8388608): B = 4424127058 (mod 9663676416), clock 30, endpoint 59121650 + 129140163 z. -/
def route462 : Chain :=
  ⟨⟨4424127058, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4424127058 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 3840842 (mod 8388608): B = 4424650066 (mod 9663676416), clock 30, endpoint 1596473246 + 3486784401 z. -/
def route463 : Chain :=
  ⟨⟨4424650066, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4424650066 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 3841350 (mod 8388608): B = 4425235282 (mod 9663676416), clock 30, endpoint 177409379 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨4425235282, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425235282 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 3841371 (mod 8388608): B = 4425259474 (mod 9663676416), clock 30, endpoint 177410351 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨4425259474, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425259474 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 3841640 (mod 8388608): B = 4425569362 (mod 9663676416), clock 30, endpoint 1596804941 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨4425569362, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425569362 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 3841806 (mod 8388608): B = 4425760594 (mod 9663676416), clock 30, endpoint 177430439 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨4425760594, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425760594 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 3841858 (mod 8388608): B = 4425820498 (mod 9663676416), clock 30, endpoint 1596895553 + 3486784401 z. -/
def route468 : Chain :=
  ⟨⟨4425820498, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425820498 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 3842510 (mod 8388608): B = 4426571602 (mod 9663676416), clock 30, endpoint 1597166561 + 3486784401 z. -/
def route469 : Chain :=
  ⟨⟨4426571602, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4426571602 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 3842839 (mod 8388608): B = 4426950610 (mod 9663676416), clock 30, endpoint 177478148 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨4426950610, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4426950610 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 3843502 (mod 8388608): B = 4427714386 (mod 9663676416), clock 30, endpoint 1597578896 + 3486784401 z. -/
def route471 : Chain :=
  ⟨⟨4427714386, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4427714386 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 3843647 (mod 8388608): B = 4427881426 (mod 9663676416), clock 30, endpoint 532546388 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨4427881426, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4427881426 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 3844201 (mod 8388608): B = 4428519634 (mod 9663676416), clock 30, endpoint 177541049 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨4428519634, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4428519634 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 3844456 (mod 8388608): B = 4428813394 (mod 9663676416), clock 30, endpoint 532658477 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨4428813394, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4428813394 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 3844549 (mod 8388608): B = 4428920530 (mod 9663676416), clock 30, endpoint 177557123 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨4428920530, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4428920530 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 3844839 (mod 8388608): B = 4429254610 (mod 9663676416), clock 30, endpoint 177570515 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨4429254610, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4429254610 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 3845790 (mod 8388608): B = 4430350162 (mod 9663676416), clock 30, endpoint 1598529917 + 3486784401 z. -/
def route477 : Chain :=
  ⟨⟨4430350162, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4430350162 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 3845942 (mod 8388608): B = 4430525266 (mod 9663676416), clock 30, endpoint 1598593097 + 3486784401 z. -/
def route478 : Chain :=
  ⟨⟨4430525266, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4430525266 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 3846238 (mod 8388608): B = 4430866258 (mod 9663676416), clock 30, endpoint 1598716136 + 3486784401 z. -/
def route479 : Chain :=
  ⟨⟨4430866258, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4430866258 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 3846470 (mod 8388608): B = 4431133522 (mod 9663676416), clock 30, endpoint 532937522 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨4431133522, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4431133522 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 3847220 (mod 8388608): B = 4431997522 (mod 9663676416), clock 30, endpoint 533041436 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨4431997522, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4431997522 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 3847314 (mod 8388608): B = 4432105810 (mod 9663676416), clock 30, endpoint 43177411199 + 94143178827 z. -/
def route482 : Chain :=
  ⟨⟨4432105810, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4432105810 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 3848465 (mod 8388608): B = 4433431762 (mod 9663676416), clock 30, endpoint 177737978 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨4433431762, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4433431762 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 3848741 (mod 8388608): B = 4433749714 (mod 9663676416), clock 30, endpoint 59250242 + 129140163 z. -/
def route484 : Chain :=
  ⟨⟨4433749714, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4433749714 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 3848839 (mod 8388608): B = 4433862610 (mod 9663676416), clock 30, endpoint 533265752 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨4433862610, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4433862610 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 3848855 (mod 8388608): B = 4433881042 (mod 9663676416), clock 30, endpoint 59251997 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨4433881042, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4433881042 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 3849017 (mod 8388608): B = 4434067666 (mod 9663676416), clock 30, endpoint 177763472 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨4434067666, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4434067666 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 3849643 (mod 8388608): B = 4434788818 (mod 9663676416), clock 30, endpoint 177792383 + 387420489 z. -/
def route488 : Chain :=
  ⟨⟨4434788818, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4434788818 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 3849835 (mod 8388608): B = 4435010002 (mod 9663676416), clock 30, endpoint 19755695 + 43046721 z. -/
def route489 : Chain :=
  ⟨⟨4435010002, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4435010002 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 3849995 (mod 8388608): B = 4435194322 (mod 9663676416), clock 30, endpoint 59269547 + 129140163 z. -/
def route490 : Chain :=
  ⟨⟨4435194322, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4435194322 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 3850451 (mod 8388608): B = 4435719634 (mod 9663676416), clock 30, endpoint 59276567 + 129140163 z. -/
def route491 : Chain :=
  ⟨⟨4435719634, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4435719634 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 3850857 (mod 8388608): B = 4436187346 (mod 9663676416), clock 30, endpoint 1600636052 + 3486784401 z. -/
def route492 : Chain :=
  ⟨⟨4436187346, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4436187346 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 3850962 (mod 8388608): B = 4436308306 (mod 9663676416), clock 30, endpoint 533559899 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨4436308306, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4436308306 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 3851135 (mod 8388608): B = 4436507602 (mod 9663676416), clock 30, endpoint 59287097 + 129140163 z. -/
def route494 : Chain :=
  ⟨⟨4436507602, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4436507602 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 3851477 (mod 8388608): B = 4436901586 (mod 9663676416), clock 30, endpoint 59292362 + 129140163 z. -/
def route495 : Chain :=
  ⟨⟨4436901586, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4436901586 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 3851591 (mod 8388608): B = 4437032914 (mod 9663676416), clock 30, endpoint 59294117 + 129140163 z. -/
def route496 : Chain :=
  ⟨⟨4437032914, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4437032914 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 3851620 (mod 8388608): B = 4437066322 (mod 9663676416), clock 30, endpoint 533651066 + 1162261467 z. -/
def route497 : Chain :=
  ⟨⟨4437066322, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4437066322 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 3851703 (mod 8388608): B = 4437161938 (mod 9663676416), clock 30, endpoint 1600987700 + 3486784401 z. -/
def route498 : Chain :=
  ⟨⟨4437161938, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4437161938 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 3851786 (mod 8388608): B = 4437257554 (mod 9663676416), clock 30, endpoint 177891356 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨4437257554, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4437257554 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 3851874 (mod 8388608): B = 4437358930 (mod 9663676416), clock 30, endpoint 533686259 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨4437358930, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4437358930 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 3851909 (mod 8388608): B = 4437399250 (mod 9663676416), clock 30, endpoint 59299013 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨4437399250, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4437399250 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 3852210 (mod 8388608): B = 4437746002 (mod 9663676416), clock 30, endpoint 1601198435 + 3486784401 z. -/
def route502 : Chain :=
  ⟨⟨4437746002, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4437746002 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 3852234 (mod 8388608): B = 4437773650 (mod 9663676416), clock 30, endpoint 533736137 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨4437773650, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4437773650 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 3852326 (mod 8388608): B = 4437879634 (mod 9663676416), clock 30, endpoint 177916295 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨4437879634, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4437879634 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 3852565 (mod 8388608): B = 4438154962 (mod 9663676416), clock 30, endpoint 533782001 + 1162261467 z. -/
def route505 : Chain :=
  ⟨⟨4438154962, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4438154962 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 3852596 (mod 8388608): B = 4438190674 (mod 9663676416), clock 30, endpoint 533786294 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨4438190674, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4438190674 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 3852695 (mod 8388608): B = 4438304722 (mod 9663676416), clock 30, endpoint 533800010 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨4438304722, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4438304722 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 3853200 (mod 8388608): B = 4438886482 (mod 9663676416), clock 30, endpoint 177956660 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨4438886482, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4438886482 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 3855089 (mod 8388608): B = 4441062610 (mod 9663676416), clock 30, endpoint 534131705 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨4441062610, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4441062610 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 3855279 (mod 8388608): B = 4441281490 (mod 9663676416), clock 30, endpoint 534158030 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨4441281490, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4441281490 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 3855308 (mod 8388608): B = 4441314898 (mod 9663676416), clock 30, endpoint 59351339 + 129140163 z. -/
def route511 : Chain :=
  ⟨⟨4441314898, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4441314898 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 3855343 (mod 8388608): B = 4441355218 (mod 9663676416), clock 30, endpoint 59351879 + 129140163 z. -/
def route512 : Chain :=
  ⟨⟨4441355218, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4441355218 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 3855720 (mod 8388608): B = 4441789522 (mod 9663676416), clock 30, endpoint 534219131 + 1162261467 z. -/
def route513 : Chain :=
  ⟨⟨4441789522, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4441789522 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 3855762 (mod 8388608): B = 4441837906 (mod 9663676416), clock 30, endpoint 1602674849 + 3486784401 z. -/
def route514 : Chain :=
  ⟨⟨4441837906, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4441837906 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 3855992 (mod 8388608): B = 4442102866 (mod 9663676416), clock 30, endpoint 59361869 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨4442102866, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4442102866 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 3856408 (mod 8388608): B = 4442582098 (mod 9663676416), clock 30, endpoint 1602943364 + 3486784401 z. -/
def route516 : Chain :=
  ⟨⟨4442582098, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4442582098 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 3856622 (mod 8388608): B = 4442828626 (mod 9663676416), clock 30, endpoint 534344105 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨4442828626, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4442828626 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 3856788 (mod 8388608): B = 4443019858 (mod 9663676416), clock 30, endpoint 1603101314 + 3486784401 z. -/
def route518 : Chain :=
  ⟨⟨4443019858, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4443019858 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 3856942 (mod 8388608): B = 4443197266 (mod 9663676416), clock 30, endpoint 59376494 + 129140163 z. -/
def route519 : Chain :=
  ⟨⟨4443197266, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4443197266 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 3857386 (mod 8388608): B = 4443708754 (mod 9663676416), clock 30, endpoint 1603349876 + 3486784401 z. -/
def route520 : Chain :=
  ⟨⟨4443708754, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4443708754 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 3858260 (mod 8388608): B = 4444715602 (mod 9663676416), clock 30, endpoint 1603713161 + 3486784401 z. -/
def route521 : Chain :=
  ⟨⟨4444715602, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4444715602 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 3859055 (mod 8388608): B = 4445631442 (mod 9663676416), clock 30, endpoint 19803008 + 43046721 z. -/
def route522 : Chain :=
  ⟨⟨4445631442, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4445631442 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 3859495 (mod 8388608): B = 4446138322 (mod 9663676416), clock 30, endpoint 534742166 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨4446138322, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446138322 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 3859615 (mod 8388608): B = 4446276562 (mod 9663676416), clock 30, endpoint 178252931 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨4446276562, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446276562 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 3859647 (mod 8388608): B = 4446313426 (mod 9663676416), clock 30, endpoint 59418137 + 129140163 z. -/
def route525 : Chain :=
  ⟨⟨4446313426, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446313426 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 3859847 (mod 8388608): B = 4446543826 (mod 9663676416), clock 30, endpoint 4813118435 + 10460353203 z. -/
def route526 : Chain :=
  ⟨⟨4446543826, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446543826 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 3859853 (mod 8388608): B = 4446550738 (mod 9663676416), clock 30, endpoint 19807103 + 43046721 z. -/
def route527 : Chain :=
  ⟨⟨4446550738, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446550738 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 3860033 (mod 8388608): B = 4446758098 (mod 9663676416), clock 30, endpoint 178272236 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨4446758098, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446758098 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 3860195 (mod 8388608): B = 4446944722 (mod 9663676416), clock 30, endpoint 19808858 + 43046721 z. -/
def route529 : Chain :=
  ⟨⟨4446944722, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446944722 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 3860261 (mod 8388608): B = 4447020754 (mod 9663676416), clock 30, endpoint 178282766 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨4447020754, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447020754 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 3860288 (mod 8388608): B = 4447051858 (mod 9663676416), clock 30, endpoint 534852038 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨4447051858, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447051858 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 3860402 (mod 8388608): B = 4447183186 (mod 9663676416), clock 30, endpoint 534867833 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨4447183186, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447183186 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 3860459 (mod 8388608): B = 4447248850 (mod 9663676416), clock 30, endpoint 1604627192 + 3486784401 z. -/
def route533 : Chain :=
  ⟨⟨4447248850, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447248850 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 3860487 (mod 8388608): B = 4447281106 (mod 9663676416), clock 30, endpoint 1604638829 + 3486784401 z. -/
def route534 : Chain :=
  ⟨⟨4447281106, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447281106 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 3860537 (mod 8388608): B = 4447338706 (mod 9663676416), clock 30, endpoint 19810613 + 43046721 z. -/
def route535 : Chain :=
  ⟨⟨4447338706, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447338706 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 3860595 (mod 8388608): B = 4447405522 (mod 9663676416), clock 30, endpoint 178298192 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨4447405522, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447405522 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 3860639 (mod 8388608): B = 4447456210 (mod 9663676416), clock 30, endpoint 1604702009 + 3486784401 z. -/
def route537 : Chain :=
  ⟨⟨4447456210, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447456210 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 3860949 (mod 8388608): B = 4447813330 (mod 9663676416), clock 30, endpoint 534943622 + 1162261467 z. -/
def route538 : Chain :=
  ⟨⟨4447813330, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447813330 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 3861059 (mod 8388608): B = 4447940050 (mod 9663676416), clock 30, endpoint 178319621 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨4447940050, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447940050 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 3861363 (mod 8388608): B = 4448290258 (mod 9663676416), clock 30, endpoint 178333661 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨4448290258, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4448290258 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 3861542 (mod 8388608): B = 4448496466 (mod 9663676416), clock 30, endpoint 535025783 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨4448496466, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4448496466 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 3861618 (mod 8388608): B = 4448584018 (mod 9663676416), clock 30, endpoint 535036313 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨4448584018, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4448584018 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 3861652 (mod 8388608): B = 4448623186 (mod 9663676416), clock 30, endpoint 178347008 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨4448623186, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4448623186 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 3861849 (mod 8388608): B = 4448850130 (mod 9663676416), clock 30, endpoint 178356107 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨4448850130, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4448850130 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 3862146 (mod 8388608): B = 4449192274 (mod 9663676416), clock 30, endpoint 178369823 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨4449192274, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449192274 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 3862558 (mod 8388608): B = 4449666898 (mod 9663676416), clock 30, endpoint 535166552 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨4449666898, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449666898 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 3862611 (mod 8388608): B = 4449727954 (mod 9663676416), clock 30, endpoint 59463767 + 129140163 z. -/
def route547 : Chain :=
  ⟨⟨4449727954, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449727954 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 3862697 (mod 8388608): B = 4449827026 (mod 9663676416), clock 30, endpoint 535185812 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨4449827026, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449827026 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 3862725 (mod 8388608): B = 4449859282 (mod 9663676416), clock 30, endpoint 59465522 + 129140163 z. -/
def route549 : Chain :=
  ⟨⟨4449859282, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449859282 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 3862775 (mod 8388608): B = 4449916882 (mod 9663676416), clock 30, endpoint 178398875 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨4449916882, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449916882 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 3862883 (mod 8388608): B = 4450041298 (mod 9663676416), clock 30, endpoint 178403861 + 387420489 z. -/
def route551 : Chain :=
  ⟨⟨4450041298, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4450041298 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 3862959 (mod 8388608): B = 4450128850 (mod 9663676416), clock 30, endpoint 178407371 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨4450128850, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4450128850 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 3863622 (mod 8388608): B = 4450892626 (mod 9663676416), clock 30, endpoint 535313972 + 1162261467 z. -/
def route553 : Chain :=
  ⟨⟨4450892626, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4450892626 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 3863661 (mod 8388608): B = 4450937554 (mod 9663676416), clock 30, endpoint 59479931 + 129140163 z. -/
def route554 : Chain :=
  ⟨⟨4450937554, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4450937554 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 3863807 (mod 8388608): B = 4451105746 (mod 9663676416), clock 30, endpoint 535339604 + 1162261467 z. -/
def route555 : Chain :=
  ⟨⟨4451105746, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4451105746 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 3864003 (mod 8388608): B = 4451331538 (mod 9663676416), clock 30, endpoint 59485196 + 129140163 z. -/
def route556 : Chain :=
  ⟨⟨4451331538, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4451331538 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 3864357 (mod 8388608): B = 4451739346 (mod 9663676416), clock 30, endpoint 178471937 + 387420489 z. -/
def route557 : Chain :=
  ⟨⟨4451739346, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4451739346 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 3864421 (mod 8388608): B = 4451813074 (mod 9663676416), clock 30, endpoint 59491631 + 129140163 z. -/
def route558 : Chain :=
  ⟨⟨4451813074, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4451813074 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 3864443 (mod 8388608): B = 4451838418 (mod 9663676416), clock 30, endpoint 59491970 + 129140163 z. -/
def route559 : Chain :=
  ⟨⟨4451838418, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4451838418 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 3865319 (mod 8388608): B = 4452847570 (mod 9663676416), clock 30, endpoint 535549097 + 1162261467 z. -/
def route560 : Chain :=
  ⟨⟨4452847570, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4452847570 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 3865447 (mod 8388608): B = 4452995026 (mod 9663676416), clock 30, endpoint 59507426 + 129140163 z. -/
def route561 : Chain :=
  ⟨⟨4452995026, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4452995026 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 3865599 (mod 8388608): B = 4453170130 (mod 9663676416), clock 30, endpoint 59509766 + 129140163 z. -/
def route562 : Chain :=
  ⟨⟨4453170130, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4453170130 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 3865827 (mod 8388608): B = 4453432786 (mod 9663676416), clock 30, endpoint 59513276 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨4453432786, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4453432786 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 3865941 (mod 8388608): B = 4453564114 (mod 9663676416), clock 30, endpoint 59515031 + 129140163 z. -/
def route564 : Chain :=
  ⟨⟨4453564114, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4453564114 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 3866119 (mod 8388608): B = 4453769170 (mod 9663676416), clock 30, endpoint 1606979810 + 3486784401 z. -/
def route565 : Chain :=
  ⟨⟨4453769170, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4453769170 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 3866131 (mod 8388608): B = 4453782994 (mod 9663676416), clock 30, endpoint 59517956 + 129140163 z. -/
def route566 : Chain :=
  ⟨⟨4453782994, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4453782994 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 3866744 (mod 8388608): B = 4454489170 (mod 9663676416), clock 30, endpoint 178582178 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨4454489170, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4454489170 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 3866891 (mod 8388608): B = 4454658514 (mod 9663676416), clock 30, endpoint 59529656 + 129140163 z. -/
def route568 : Chain :=
  ⟨⟨4454658514, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4454658514 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 3866967 (mod 8388608): B = 4454746066 (mod 9663676416), clock 30, endpoint 59530826 + 129140163 z. -/
def route569 : Chain :=
  ⟨⟨4454746066, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4454746066 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 3867093 (mod 8388608): B = 4454891218 (mod 9663676416), clock 30, endpoint 178598297 + 387420489 z. -/
def route570 : Chain :=
  ⟨⟨4454891218, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4454891218 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 3867263 (mod 8388608): B = 4455087058 (mod 9663676416), clock 30, endpoint 19845128 + 43046721 z. -/
def route571 : Chain :=
  ⟨⟨4455087058, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4455087058 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 3867288 (mod 8388608): B = 4455115858 (mod 9663676416), clock 30, endpoint 535821905 + 1162261467 z. -/
def route572 : Chain :=
  ⟨⟨4455115858, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4455115858 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 3867702 (mod 8388608): B = 4455592786 (mod 9663676416), clock 30, endpoint 178626422 + 387420489 z. -/
def route573 : Chain :=
  ⟨⟨4455592786, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4455592786 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 3867877 (mod 8388608): B = 4455794386 (mod 9663676416), clock 30, endpoint 1607710538 + 3486784401 z. -/
def route574 : Chain :=
  ⟨⟨4455794386, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4455794386 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 3868005 (mod 8388608): B = 4455941842 (mod 9663676416), clock 30, endpoint 178640417 + 387420489 z. -/
def route575 : Chain :=
  ⟨⟨4455941842, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4455941842 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 3868042 (mod 8388608): B = 4455984466 (mod 9663676416), clock 30, endpoint 1607779118 + 3486784401 z. -/
def route576 : Chain :=
  ⟨⟨4455984466, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4455984466 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 3868086 (mod 8388608): B = 4456035154 (mod 9663676416), clock 30, endpoint 535932470 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨4456035154, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4456035154 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 3868126 (mod 8388608): B = 4456081234 (mod 9663676416), clock 30, endpoint 178646006 + 387420489 z. -/
def route578 : Chain :=
  ⟨⟨4456081234, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4456081234 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 3868142 (mod 8388608): B = 4456099666 (mod 9663676416), clock 30, endpoint 535940228 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨4456099666, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4456099666 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 3868626 (mod 8388608): B = 4456657234 (mod 9663676416), clock 30, endpoint 4824065585 + 10460353203 z. -/
def route580 : Chain :=
  ⟨⟨4456657234, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4456657234 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 3868994 (mod 8388608): B = 4457081170 (mod 9663676416), clock 30, endpoint 178686092 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨4457081170, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4457081170 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 3869070 (mod 8388608): B = 4457168722 (mod 9663676416), clock 30, endpoint 178689602 + 387420489 z. -/
def route582 : Chain :=
  ⟨⟨4457168722, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4457168722 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 3869222 (mod 8388608): B = 4457343826 (mod 9663676416), clock 30, endpoint 178696622 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨4457343826, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4457343826 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 3869487 (mod 8388608): B = 4457649106 (mod 9663676416), clock 30, endpoint 178708862 + 387420489 z. -/
def route584 : Chain :=
  ⟨⟨4457649106, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4457649106 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 3870313 (mod 8388608): B = 4458600658 (mod 9663676416), clock 30, endpoint 536241026 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨4458600658, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4458600658 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 3871552 (mod 8388608): B = 4460027986 (mod 9663676416), clock 30, endpoint 536412692 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨4460027986, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460027986 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 3871694 (mod 8388608): B = 4460191570 (mod 9663676416), clock 30, endpoint 536432366 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨4460191570, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460191570 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 3871808 (mod 8388608): B = 4460322898 (mod 9663676416), clock 30, endpoint 536448161 + 1162261467 z. -/
def route588 : Chain :=
  ⟨⟨4460322898, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460322898 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 3872041 (mod 8388608): B = 4460591314 (mod 9663676416), clock 30, endpoint 536480444 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨4460591314, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460591314 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 3872052 (mod 8388608): B = 4460603986 (mod 9663676416), clock 30, endpoint 59609108 + 129140163 z. -/
def route590 : Chain :=
  ⟨⟨4460603986, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460603986 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 3872074 (mod 8388608): B = 4460629330 (mod 9663676416), clock 30, endpoint 536485016 + 1162261467 z. -/
def route591 : Chain :=
  ⟨⟨4460629330, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460629330 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 3872088 (mod 8388608): B = 4460645458 (mod 9663676416), clock 30, endpoint 14485147805 + 31381059609 z. -/
def route592 : Chain :=
  ⟨⟨4460645458, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460645458 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 3872394 (mod 8388608): B = 4460997970 (mod 9663676416), clock 30, endpoint 59614373 + 129140163 z. -/
def route593 : Chain :=
  ⟨⟨4460997970, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460997970 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 3874254 (mod 8388608): B = 4463140690 (mod 9663676416), clock 30, endpoint 1610361182 + 3486784401 z. -/
def route594 : Chain :=
  ⟨⟨4463140690, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4463140690 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 3874866 (mod 8388608): B = 4463845714 (mod 9663676416), clock 30, endpoint 536871854 + 1162261467 z. -/
def route595 : Chain :=
  ⟨⟨4463845714, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4463845714 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 3875135 (mod 8388608): B = 4464155602 (mod 9663676416), clock 30, endpoint 178969709 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨4464155602, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4464155602 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 3875173 (mod 8388608): B = 4464199378 (mod 9663676416), clock 30, endpoint 178971464 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨4464199378, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4464199378 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 3875365 (mod 8388608): B = 4464420562 (mod 9663676416), clock 30, endpoint 59660111 + 129140163 z. -/
def route598 : Chain :=
  ⟨⟨4464420562, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4464420562 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 3875374 (mod 8388608): B = 4464430930 (mod 9663676416), clock 30, endpoint 1610826716 + 3486784401 z. -/
def route599 : Chain :=
  ⟨⟨4464430930, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4464430930 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 3876131 (mod 8388608): B = 4465302994 (mod 9663676416), clock 30, endpoint 179015708 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨4465302994, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4465302994 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 3876287 (mod 8388608): B = 4465482706 (mod 9663676416), clock 30, endpoint 537068738 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨4465482706, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4465482706 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 3876462 (mod 8388608): B = 4465684306 (mod 9663676416), clock 30, endpoint 537092984 + 1162261467 z. -/
def route602 : Chain :=
  ⟨⟨4465684306, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4465684306 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 3876500 (mod 8388608): B = 4465728082 (mod 9663676416), clock 30, endpoint 537098249 + 1162261467 z. -/
def route603 : Chain :=
  ⟨⟨4465728082, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4465728082 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 3876505 (mod 8388608): B = 4465733842 (mod 9663676416), clock 30, endpoint 59677661 + 129140163 z. -/
def route604 : Chain :=
  ⟨⟨4465733842, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4465733842 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 3876597 (mod 8388608): B = 4465839826 (mod 9663676416), clock 30, endpoint 19893026 + 43046721 z. -/
def route605 : Chain :=
  ⟨⟨4465839826, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4465839826 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 3876794 (mod 8388608): B = 4466066770 (mod 9663676416), clock 30, endpoint 537138983 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨4466066770, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4466066770 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 3876880 (mod 8388608): B = 4466165842 (mod 9663676416), clock 30, endpoint 537150899 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨4466165842, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4466165842 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 3876994 (mod 8388608): B = 4466297170 (mod 9663676416), clock 30, endpoint 537166694 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨4466297170, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4466297170 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 3877075 (mod 8388608): B = 4466390482 (mod 9663676416), clock 30, endpoint 59686436 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨4466390482, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4466390482 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 3877423 (mod 8388608): B = 4466791378 (mod 9663676416), clock 30, endpoint 179075378 + 387420489 z. -/
def route610 : Chain :=
  ⟨⟨4466791378, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4466791378 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 3877623 (mod 8388608): B = 4467021778 (mod 9663676416), clock 30, endpoint 19898291 + 43046721 z. -/
def route611 : Chain :=
  ⟨⟨4467021778, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4467021778 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 3877982 (mod 8388608): B = 4467435346 (mod 9663676416), clock 30, endpoint 537303584 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨4467435346, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4467435346 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 3878054 (mod 8388608): B = 4467518290 (mod 9663676416), clock 30, endpoint 179104520 + 387420489 z. -/
def route613 : Chain :=
  ⟨⟨4467518290, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4467518290 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 3878649 (mod 8388608): B = 4468203730 (mod 9663676416), clock 30, endpoint 19903556 + 43046721 z. -/
def route614 : Chain :=
  ⟨⟨4468203730, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4468203730 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 3878931 (mod 8388608): B = 4468528594 (mod 9663676416), clock 30, endpoint 1612305209 + 3486784401 z. -/
def route615 : Chain :=
  ⟨⟨4468528594, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4468528594 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 3879455 (mod 8388608): B = 4469132242 (mod 9663676416), clock 30, endpoint 59723075 + 129140163 z. -/
def route616 : Chain :=
  ⟨⟨4469132242, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4469132242 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 3879825 (mod 8388608): B = 4469558482 (mod 9663676416), clock 30, endpoint 59728772 + 129140163 z. -/
def route617 : Chain :=
  ⟨⟨4469558482, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4469558482 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 3879890 (mod 8388608): B = 4469633362 (mod 9663676416), clock 30, endpoint 4838111471 + 10460353203 z. -/
def route618 : Chain :=
  ⟨⟨4469633362, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4469633362 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 3880574 (mod 8388608): B = 4470421330 (mod 9663676416), clock 30, endpoint 4838964401 + 10460353203 z. -/
def route619 : Chain :=
  ⟨⟨4470421330, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4470421330 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 3880873 (mod 8388608): B = 4470765778 (mod 9663676416), clock 30, endpoint 179234714 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨4470765778, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4470765778 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 3880883 (mod 8388608): B = 4470777298 (mod 9663676416), clock 30, endpoint 537705524 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨4470777298, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4470777298 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 3881215 (mod 8388608): B = 4471159762 (mod 9663676416), clock 30, endpoint 179250509 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨4471159762, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4471159762 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 3881391 (mod 8388608): B = 4471362514 (mod 9663676416), clock 30, endpoint 1613327726 + 3486784401 z. -/
def route623 : Chain :=
  ⟨⟨4471362514, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4471362514 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 3881490 (mod 8388608): B = 4471476562 (mod 9663676416), clock 30, endpoint 14520319868 + 31381059609 z. -/
def route624 : Chain :=
  ⟨⟨4471476562, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4471476562 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 3881564 (mod 8388608): B = 4471561810 (mod 9663676416), clock 30, endpoint 179266628 + 387420489 z. -/
def route625 : Chain :=
  ⟨⟨4471561810, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4471561810 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 3881619 (mod 8388608): B = 4471625170 (mod 9663676416), clock 30, endpoint 1613422496 + 3486784401 z. -/
def route626 : Chain :=
  ⟨⟨4471625170, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4471625170 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 3881951 (mod 8388608): B = 4472007634 (mod 9663676416), clock 30, endpoint 1613560493 + 3486784401 z. -/
def route627 : Chain :=
  ⟨⟨4472007634, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4472007634 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 3881966 (mod 8388608): B = 4472024914 (mod 9663676416), clock 30, endpoint 1613566727 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨4472024914, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4472024914 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 3882799 (mod 8388608): B = 4472984530 (mod 9663676416), clock 30, endpoint 59774555 + 129140163 z. -/
def route629 : Chain :=
  ⟨⟨4472984530, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4472984530 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 3883146 (mod 8388608): B = 4473384274 (mod 9663676416), clock 30, endpoint 179339690 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨4473384274, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4473384274 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 3883367 (mod 8388608): B = 4473638866 (mod 9663676416), clock 30, endpoint 1614149066 + 3486784401 z. -/
def route631 : Chain :=
  ⟨⟨4473638866, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4473638866 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 3883495 (mod 8388608): B = 4473786322 (mod 9663676416), clock 30, endpoint 179355809 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨4473786322, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4473786322 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 3883830 (mod 8388608): B = 4474172242 (mod 9663676416), clock 30, endpoint 179371280 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨4474172242, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4474172242 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 3884051 (mod 8388608): B = 4474426834 (mod 9663676416), clock 30, endpoint 1614433376 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨4474426834, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4474426834 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 3884613 (mod 8388608): B = 4475074258 (mod 9663676416), clock 30, endpoint 59802482 + 129140163 z. -/
def route635 : Chain :=
  ⟨⟨4475074258, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4475074258 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 3884944 (mod 8388608): B = 4475455570 (mod 9663676416), clock 30, endpoint 538268186 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨4475455570, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4475455570 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 3885172 (mod 8388608): B = 4475718226 (mod 9663676416), clock 30, endpoint 538299776 + 1162261467 z. -/
def route637 : Chain :=
  ⟨⟨4475718226, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4475718226 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 3885400 (mod 8388608): B = 4475980882 (mod 9663676416), clock 30, endpoint 538331366 + 1162261467 z. -/
def route638 : Chain :=
  ⟨⟨4475980882, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4475980882 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 3886259 (mod 8388608): B = 4476970450 (mod 9663676416), clock 30, endpoint 538450382 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨4476970450, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4476970450 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 3886961 (mod 8388608): B = 4477779154 (mod 9663676416), clock 30, endpoint 538547645 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨4477779154, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4477779154 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 3887122 (mod 8388608): B = 4477964626 (mod 9663676416), clock 30, endpoint 14541388697 + 31381059609 z. -/
def route641 : Chain :=
  ⟨⟨4477964626, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4477964626 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 3887124 (mod 8388608): B = 4477966930 (mod 9663676416), clock 30, endpoint 59841137 + 129140163 z. -/
def route642 : Chain :=
  ⟨⟨4477966930, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4477966930 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 3887706 (mod 8388608): B = 4478637394 (mod 9663676416), clock 30, endpoint 4847857796 + 10460353203 z. -/
def route643 : Chain :=
  ⟨⟨4478637394, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4478637394 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 3887711 (mod 8388608): B = 4478643154 (mod 9663676416), clock 30, endpoint 4847864033 + 10460353203 z. -/
def route644 : Chain :=
  ⟨⟨4478643154, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4478643154 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 3887982 (mod 8388608): B = 4478955346 (mod 9663676416), clock 30, endpoint 538689107 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨4478955346, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4478955346 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 3888306 (mod 8388608): B = 4479328594 (mod 9663676416), clock 30, endpoint 1616201993 + 3486784401 z. -/
def route646 : Chain :=
  ⟨⟨4479328594, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4479328594 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 3888756 (mod 8388608): B = 4479846994 (mod 9663676416), clock 30, endpoint 1616389040 + 3486784401 z. -/
def route647 : Chain :=
  ⟨⟨4479846994, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4479846994 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 3888782 (mod 8388608): B = 4479876946 (mod 9663676416), clock 30, endpoint 538799951 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨4479876946, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4479876946 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 3888984 (mod 8388608): B = 4480109650 (mod 9663676416), clock 30, endpoint 1616483810 + 3486784401 z. -/
def route649 : Chain :=
  ⟨⟨4480109650, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4480109650 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 3889257 (mod 8388608): B = 4480424146 (mod 9663676416), clock 30, endpoint 179621921 + 387420489 z. -/
def route650 : Chain :=
  ⟨⟨4480424146, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4480424146 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 3889568 (mod 8388608): B = 4480782418 (mod 9663676416), clock 30, endpoint 538908851 + 1162261467 z. -/
def route651 : Chain :=
  ⟨⟨4480782418, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4480782418 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 3890158 (mod 8388608): B = 4481462098 (mod 9663676416), clock 30, endpoint 1616971790 + 3486784401 z. -/
def route652 : Chain :=
  ⟨⟨4481462098, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4481462098 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 3890207 (mod 8388608): B = 4481518546 (mod 9663676416), clock 30, endpoint 179665796 + 387420489 z. -/
def route653 : Chain :=
  ⟨⟨4481518546, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4481518546 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 3890954 (mod 8388608): B = 4482379090 (mod 9663676416), clock 30, endpoint 19966700 + 43046721 z. -/
def route654 : Chain :=
  ⟨⟨4482379090, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4482379090 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 3891347 (mod 8388608): B = 4482831826 (mod 9663676416), clock 30, endpoint 179718446 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨4482831826, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4482831826 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 3891537 (mod 8388608): B = 4483050706 (mod 9663676416), clock 30, endpoint 179727221 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨4483050706, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4483050706 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 3891667 (mod 8388608): B = 4483200466 (mod 9663676416), clock 30, endpoint 1617599018 + 3486784401 z. -/
def route657 : Chain :=
  ⟨⟨4483200466, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4483200466 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 3892095 (mod 8388608): B = 4483693522 (mod 9663676416), clock 30, endpoint 539258978 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨4483693522, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4483693522 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 3892563 (mod 8388608): B = 4484232658 (mod 9663676416), clock 30, endpoint 179774606 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨4484232658, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4484232658 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 3892609 (mod 8388608): B = 4484285650 (mod 9663676416), clock 30, endpoint 179776730 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨4484285650, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4484285650 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 3892647 (mod 8388608): B = 4484329426 (mod 9663676416), clock 30, endpoint 179778485 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨4484329426, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4484329426 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 3892754 (mod 8388608): B = 4484452690 (mod 9663676416), clock 30, endpoint 1618050836 + 3486784401 z. -/
def route662 : Chain :=
  ⟨⟨4484452690, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4484452690 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 3893206 (mod 8388608): B = 4484973394 (mod 9663676416), clock 30, endpoint 539412905 + 1162261467 z. -/
def route663 : Chain :=
  ⟨⟨4484973394, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4484973394 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 3893315 (mod 8388608): B = 4485098962 (mod 9663676416), clock 30, endpoint 539428007 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨4485098962, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4485098962 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 3893620 (mod 8388608): B = 4485450322 (mod 9663676416), clock 30, endpoint 179823422 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨4485450322, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4485450322 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 3893634 (mod 8388608): B = 4485466450 (mod 9663676416), clock 30, endpoint 1618416614 + 3486784401 z. -/
def route666 : Chain :=
  ⟨⟨4485466450, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4485466450 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 3893662 (mod 8388608): B = 4485498706 (mod 9663676416), clock 30, endpoint 539476085 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨4485498706, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4485498706 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 3893810 (mod 8388608): B = 4485669202 (mod 9663676416), clock 30, endpoint 179832197 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨4485669202, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4485669202 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 3894015 (mod 8388608): B = 4485905362 (mod 9663676416), clock 30, endpoint 179841665 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨4485905362, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4485905362 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 3894078 (mod 8388608): B = 4485977938 (mod 9663676416), clock 30, endpoint 59948192 + 129140163 z. -/
def route670 : Chain :=
  ⟨⟨4485977938, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4485977938 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 3894170 (mod 8388608): B = 4486083922 (mod 9663676416), clock 30, endpoint 1618639406 + 3486784401 z. -/
def route671 : Chain :=
  ⟨⟨4486083922, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4486083922 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 3894228 (mod 8388608): B = 4486150738 (mod 9663676416), clock 30, endpoint 179851502 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨4486150738, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4486150738 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 3894530 (mod 8388608): B = 4486498642 (mod 9663676416), clock 30, endpoint 1618789043 + 3486784401 z. -/
def route673 : Chain :=
  ⟨⟨4486498642, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4486498642 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 3894623 (mod 8388608): B = 4486605778 (mod 9663676416), clock 30, endpoint 179869745 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨4486605778, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4486605778 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 3894779 (mod 8388608): B = 4486785490 (mod 9663676416), clock 30, endpoint 539630849 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨4486785490, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4486785490 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 3894959 (mod 8388608): B = 4486992850 (mod 9663676416), clock 30, endpoint 59961755 + 129140163 z. -/
def route676 : Chain :=
  ⟨⟨4486992850, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4486992850 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 3895269 (mod 8388608): B = 4487349970 (mod 9663676416), clock 30, endpoint 179899580 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨4487349970, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4487349970 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 3895406 (mod 8388608): B = 4487507794 (mod 9663676416), clock 30, endpoint 179905907 + 387420489 z. -/
def route678 : Chain :=
  ⟨⟨4487507794, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4487507794 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 3895667 (mod 8388608): B = 4487808466 (mod 9663676416), clock 30, endpoint 59972654 + 129140163 z. -/
def route679 : Chain :=
  ⟨⟨4487808466, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4487808466 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 3895843 (mod 8388608): B = 4488011218 (mod 9663676416), clock 30, endpoint 539778269 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨4488011218, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4488011218 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 3896520 (mod 8388608): B = 4488791122 (mod 9663676416), clock 30, endpoint 4858848605 + 10460353203 z. -/
def route681 : Chain :=
  ⟨⟨4488791122, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4488791122 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 3896983 (mod 8388608): B = 4489324498 (mod 9663676416), clock 30, endpoint 539936219 + 1162261467 z. -/
def route682 : Chain :=
  ⟨⟨4489324498, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4489324498 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 3897775 (mod 8388608): B = 4490236882 (mod 9663676416), clock 30, endpoint 4860413552 + 10460353203 z. -/
def route683 : Chain :=
  ⟨⟨4490236882, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4490236882 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 3898242 (mod 8388608): B = 4490774866 (mod 9663676416), clock 30, endpoint 540110654 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨4490774866, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4490774866 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 3898403 (mod 8388608): B = 4490960338 (mod 9663676416), clock 30, endpoint 60014774 + 129140163 z. -/
def route685 : Chain :=
  ⟨⟨4490960338, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4490960338 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 3898712 (mod 8388608): B = 4491316306 (mod 9663676416), clock 30, endpoint 180058592 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨4491316306, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4491316306 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 3898757 (mod 8388608): B = 4491368146 (mod 9663676416), clock 30, endpoint 180060671 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨4491368146, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4491368146 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 3898985 (mod 8388608): B = 4491630802 (mod 9663676416), clock 30, endpoint 180071201 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨4491630802, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4491630802 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 3899003 (mod 8388608): B = 4491651538 (mod 9663676416), clock 30, endpoint 6669335 + 14348907 z. -/
def route689 : Chain :=
  ⟨⟨4491651538, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4491651538 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 3899598 (mod 8388608): B = 4492336978 (mod 9663676416), clock 30, endpoint 540298532 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨4492336978, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4492336978 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 3899719 (mod 8388608): B = 4492476370 (mod 9663676416), clock 30, endpoint 540315299 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨4492476370, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4492476370 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 3899783 (mod 8388608): B = 4492550098 (mod 9663676416), clock 30, endpoint 180108056 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨4492550098, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4492550098 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 3900088 (mod 8388608): B = 4492901458 (mod 9663676416), clock 30, endpoint 180122141 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨4492901458, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4492901458 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 3900586 (mod 8388608): B = 4493475154 (mod 9663676416), clock 30, endpoint 1621306262 + 3486784401 z. -/
def route694 : Chain :=
  ⟨⟨4493475154, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4493475154 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 3900658 (mod 8388608): B = 4493558098 (mod 9663676416), clock 30, endpoint 180148466 + 387420489 z. -/
def route695 : Chain :=
  ⟨⟨4493558098, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4493558098 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 3900756 (mod 8388608): B = 4493670994 (mod 9663676416), clock 30, endpoint 540458975 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨4493670994, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4493670994 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 3901791 (mod 8388608): B = 4494863314 (mod 9663676416), clock 30, endpoint 1621807130 + 3486784401 z. -/
def route697 : Chain :=
  ⟨⟨4494863314, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4494863314 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 3901878 (mod 8388608): B = 4494963538 (mod 9663676416), clock 30, endpoint 540614432 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨4494963538, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4494963538 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 3902386 (mod 8388608): B = 4495548754 (mod 9663676416), clock 30, endpoint 60076091 + 129140163 z. -/
def route699 : Chain :=
  ⟨⟨4495548754, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4495548754 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 3903588 (mod 8388608): B = 4496933458 (mod 9663676416), clock 30, endpoint 540851357 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨4496933458, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4496933458 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 3904124 (mod 8388608): B = 4497550930 (mod 9663676416), clock 30, endpoint 180308540 + 387420489 z. -/
def route701 : Chain :=
  ⟨⟨4497550930, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4497550930 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 3904366 (mod 8388608): B = 4497829714 (mod 9663676416), clock 30, endpoint 1622877446 + 3486784401 z. -/
def route702 : Chain :=
  ⟨⟨4497829714, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4497829714 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 3904514 (mod 8388608): B = 4498000210 (mod 9663676416), clock 30, endpoint 60108851 + 129140163 z. -/
def route703 : Chain :=
  ⟨⟨4498000210, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4498000210 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 3906907 (mod 8388608): B = 4500756946 (mod 9663676416), clock 30, endpoint 20048564 + 43046721 z. -/
def route704 : Chain :=
  ⟨⟨4500756946, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4500756946 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 3906962 (mod 8388608): B = 4500820306 (mod 9663676416), clock 30, endpoint 1623956492 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨4500820306, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4500820306 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 3907630 (mod 8388608): B = 4501589842 (mod 9663676416), clock 30, endpoint 1624234151 + 3486784401 z. -/
def route706 : Chain :=
  ⟨⟨4501589842, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4501589842 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 3907635 (mod 8388608): B = 4501595602 (mod 9663676416), clock 30, endpoint 180470693 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨4501595602, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4501595602 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 3907825 (mod 8388608): B = 4501814482 (mod 9663676416), clock 30, endpoint 180479468 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨4501814482, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4501814482 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 3907939 (mod 8388608): B = 4501945810 (mod 9663676416), clock 30, endpoint 180484733 + 387420489 z. -/
def route709 : Chain :=
  ⟨⟨4501945810, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4501945810 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 3908053 (mod 8388608): B = 4502077138 (mod 9663676416), clock 30, endpoint 180489998 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨4502077138, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4502077138 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 3908375 (mod 8388608): B = 4502448082 (mod 9663676416), clock 30, endpoint 20056097 + 43046721 z. -/
def route711 : Chain :=
  ⟨⟨4502448082, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4502448082 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 3908397 (mod 8388608): B = 4502473426 (mod 9663676416), clock 30, endpoint 60168629 + 129140163 z. -/
def route712 : Chain :=
  ⟨⟨4502473426, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4502473426 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 3908430 (mod 8388608): B = 4502511442 (mod 9663676416), clock 30, endpoint 541522226 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨4502511442, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4502511442 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 3908615 (mod 8388608): B = 4502724562 (mod 9663676416), clock 30, endpoint 541547858 + 1162261467 z. -/
def route714 : Chain :=
  ⟨⟨4502724562, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4502724562 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 3908658 (mod 8388608): B = 4502774098 (mod 9663676416), clock 30, endpoint 541553816 + 1162261467 z. -/
def route715 : Chain :=
  ⟨⟨4502774098, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4502774098 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 3908696 (mod 8388608): B = 4502817874 (mod 9663676416), clock 30, endpoint 541559081 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨4502817874, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4502817874 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 3909371 (mod 8388608): B = 4503595474 (mod 9663676416), clock 30, endpoint 20061209 + 43046721 z. -/
def route717 : Chain :=
  ⟨⟨4503595474, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4503595474 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 3909422 (mod 8388608): B = 4503654226 (mod 9663676416), clock 30, endpoint 1624979009 + 3486784401 z. -/
def route718 : Chain :=
  ⟨⟨4503654226, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4503654226 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 3909467 (mod 8388608): B = 4503706066 (mod 9663676416), clock 30, endpoint 180555302 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨4503706066, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4503706066 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 3909832 (mod 8388608): B = 4504126546 (mod 9663676416), clock 30, endpoint 180572159 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨4504126546, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504126546 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 3909879 (mod 8388608): B = 4504180690 (mod 9663676416), clock 30, endpoint 60191444 + 129140163 z. -/
def route721 : Chain :=
  ⟨⟨4504180690, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504180690 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 3910085 (mod 8388608): B = 4504418002 (mod 9663676416), clock 30, endpoint 20064872 + 43046721 z. -/
def route722 : Chain :=
  ⟨⟨4504418002, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504418002 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 3910211 (mod 8388608): B = 4504563154 (mod 9663676416), clock 30, endpoint 541768988 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨4504563154, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504563154 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 3910459 (mod 8388608): B = 4504848850 (mod 9663676416), clock 30, endpoint 2229644 + 4782969 z. -/
def route724 : Chain :=
  ⟨⟨4504848850, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504848850 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 3911858 (mod 8388608): B = 4506460498 (mod 9663676416), clock 30, endpoint 541997183 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨4506460498, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4506460498 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 3912238 (mod 8388608): B = 4506898258 (mod 9663676416), clock 30, endpoint 4878448499 + 10460353203 z. -/
def route726 : Chain :=
  ⟨⟨4506898258, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4506898258 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 3912365 (mod 8388608): B = 4507044562 (mod 9663676416), clock 30, endpoint 20076572 + 43046721 z. -/
def route727 : Chain :=
  ⟨⟨4507044562, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507044562 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 3912507 (mod 8388608): B = 4507208146 (mod 9663676416), clock 30, endpoint 20077301 + 43046721 z. -/
def route728 : Chain :=
  ⟨⟨4507208146, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507208146 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 3912851 (mod 8388608): B = 4507604434 (mod 9663676416), clock 30, endpoint 542134766 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨4507604434, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507604434 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 3913043 (mod 8388608): B = 4507825618 (mod 9663676416), clock 30, endpoint 542161370 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨4507825618, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507825618 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 3913055 (mod 8388608): B = 4507839442 (mod 9663676416), clock 30, endpoint 1626489092 + 3486784401 z. -/
def route731 : Chain :=
  ⟨⟨4507839442, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507839442 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 3913095 (mod 8388608): B = 4507885522 (mod 9663676416), clock 30, endpoint 60240953 + 129140163 z. -/
def route732 : Chain :=
  ⟨⟨4507885522, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507885522 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 3913207 (mod 8388608): B = 4508014546 (mod 9663676416), clock 30, endpoint 14638970450 + 31381059609 z. -/
def route733 : Chain :=
  ⟨⟨4508014546, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4508014546 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 3913467 (mod 8388608): B = 4508314066 (mod 9663676416), clock 30, endpoint 6694076 + 14348907 z. -/
def route734 : Chain :=
  ⟨⟨4508314066, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4508314066 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 3913869 (mod 8388608): B = 4508777170 (mod 9663676416), clock 30, endpoint 60252869 + 129140163 z. -/
def route735 : Chain :=
  ⟨⟨4508777170, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4508777170 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 3913969 (mod 8388608): B = 4508892370 (mod 9663676416), clock 30, endpoint 60254408 + 129140163 z. -/
def route736 : Chain :=
  ⟨⟨4508892370, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4508892370 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 3914356 (mod 8388608): B = 4509338194 (mod 9663676416), clock 30, endpoint 542343287 + 1162261467 z. -/
def route737 : Chain :=
  ⟨⟨4509338194, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4509338194 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 3914862 (mod 8388608): B = 4509921106 (mod 9663676416), clock 30, endpoint 4881720548 + 10460353203 z. -/
def route738 : Chain :=
  ⟨⟨4509921106, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4509921106 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 3914901 (mod 8388608): B = 4509966034 (mod 9663676416), clock 30, endpoint 20089586 + 43046721 z. -/
def route739 : Chain :=
  ⟨⟨4509966034, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4509966034 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 3915031 (mod 8388608): B = 4510115794 (mod 9663676416), clock 30, endpoint 1627310432 + 3486784401 z. -/
def route740 : Chain :=
  ⟨⟨4510115794, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4510115794 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 3916327 (mod 8388608): B = 4511608786 (mod 9663676416), clock 30, endpoint 542616374 + 1162261467 z. -/
def route741 : Chain :=
  ⟨⟨4511608786, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4511608786 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 3916935 (mod 8388608): B = 4512309202 (mod 9663676416), clock 30, endpoint 542700614 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨4512309202, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4512309202 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 3916938 (mod 8388608): B = 4512312658 (mod 9663676416), clock 30, endpoint 180900344 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨4512312658, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4512312658 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 3917919 (mod 8388608): B = 4513442770 (mod 9663676416), clock 30, endpoint 180945650 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨4513442770, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4513442770 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 3917973 (mod 8388608): B = 4513504978 (mod 9663676416), clock 30, endpoint 60316049 + 129140163 z. -/
def route745 : Chain :=
  ⟨⟨4513504978, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4513504978 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 3918231 (mod 8388608): B = 4513802194 (mod 9663676416), clock 30, endpoint 1628640533 + 3486784401 z. -/
def route746 : Chain :=
  ⟨⟨4513802194, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4513802194 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 3918736 (mod 8388608): B = 4514383954 (mod 9663676416), clock 30, endpoint 542950148 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨4514383954, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4514383954 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 3919016 (mod 8388608): B = 4514706514 (mod 9663676416), clock 30, endpoint 60332105 + 129140163 z. -/
def route748 : Chain :=
  ⟨⟨4514706514, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4514706514 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 3919439 (mod 8388608): B = 4515193810 (mod 9663676416), clock 30, endpoint 181015850 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨4515193810, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4515193810 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 3919667 (mod 8388608): B = 4515456466 (mod 9663676416), clock 30, endpoint 181026380 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨4515456466, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4515456466 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 3920344 (mod 8388608): B = 4516236370 (mod 9663676416), clock 30, endpoint 1629518816 + 3486784401 z. -/
def route751 : Chain :=
  ⟨⟨4516236370, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4516236370 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 3920648 (mod 8388608): B = 4516586578 (mod 9663676416), clock 30, endpoint 1629645176 + 3486784401 z. -/
def route752 : Chain :=
  ⟨⟨4516586578, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4516586578 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 3921080 (mod 8388608): B = 4517084242 (mod 9663676416), clock 30, endpoint 543274913 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨4517084242, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4517084242 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 3921129 (mod 8388608): B = 4517140690 (mod 9663676416), clock 30, endpoint 20121545 + 43046721 z. -/
def route754 : Chain :=
  ⟨⟨4517140690, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4517140690 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 3921272 (mod 8388608): B = 4517305426 (mod 9663676416), clock 30, endpoint 60366836 + 129140163 z. -/
def route755 : Chain :=
  ⟨⟨4517305426, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4517305426 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 3922434 (mod 8388608): B = 4518644050 (mod 9663676416), clock 30, endpoint 1630387541 + 3486784401 z. -/
def route756 : Chain :=
  ⟨⟨4518644050, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4518644050 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 3922683 (mod 8388608): B = 4518930898 (mod 9663676416), clock 30, endpoint 181165673 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨4518930898, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4518930898 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 3922839 (mod 8388608): B = 4519110610 (mod 9663676416), clock 30, endpoint 20130320 + 43046721 z. -/
def route758 : Chain :=
  ⟨⟨4519110610, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4519110610 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 3923103 (mod 8388608): B = 4519414738 (mod 9663676416), clock 30, endpoint 1630665614 + 3486784401 z. -/
def route759 : Chain :=
  ⟨⟨4519414738, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4519414738 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 3923619 (mod 8388608): B = 4520009170 (mod 9663676416), clock 30, endpoint 181208900 + 387420489 z. -/
def route760 : Chain :=
  ⟨⟨4520009170, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4520009170 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 3923627 (mod 8388608): B = 4520018386 (mod 9663676416), clock 30, endpoint 181209269 + 387420489 z. -/
def route761 : Chain :=
  ⟨⟨4520018386, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4520018386 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 3924001 (mod 8388608): B = 4520449234 (mod 9663676416), clock 30, endpoint 60408848 + 129140163 z. -/
def route762 : Chain :=
  ⟨⟨4520449234, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4520449234 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 3924051 (mod 8388608): B = 4520506834 (mod 9663676416), clock 30, endpoint 181228853 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨4520506834, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4520506834 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 3924571 (mod 8388608): B = 4521105874 (mod 9663676416), clock 30, endpoint 60417623 + 129140163 z. -/
def route764 : Chain :=
  ⟨⟨4521105874, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4521105874 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 3924698 (mod 8388608): B = 4521252178 (mod 9663676416), clock 30, endpoint 4893985757 + 10460353203 z. -/
def route765 : Chain :=
  ⟨⟨4521252178, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4521252178 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 3924760 (mod 8388608): B = 4521323602 (mod 9663676416), clock 30, endpoint 1631354357 + 3486784401 z. -/
def route766 : Chain :=
  ⟨⟨4521323602, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4521323602 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 3925223 (mod 8388608): B = 4521856978 (mod 9663676416), clock 30, endpoint 181282979 + 387420489 z. -/
def route767 : Chain :=
  ⟨⟨4521856978, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4521856978 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 3925413 (mod 8388608): B = 4522075858 (mod 9663676416), clock 30, endpoint 181291754 + 387420489 z. -/
def route768 : Chain :=
  ⟨⟨4522075858, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4522075858 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 3925592 (mod 8388608): B = 4522282066 (mod 9663676416), clock 30, endpoint 543900062 + 1162261467 z. -/
def route769 : Chain :=
  ⟨⟨4522282066, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4522282066 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 3925831 (mod 8388608): B = 4522557394 (mod 9663676416), clock 30, endpoint 181311059 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨4522557394, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4522557394 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 3926120 (mod 8388608): B = 4522890322 (mod 9663676416), clock 30, endpoint 181324406 + 387420489 z. -/
def route771 : Chain :=
  ⟨⟨4522890322, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4522890322 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 3926158 (mod 8388608): B = 4522934098 (mod 9663676416), clock 30, endpoint 181326161 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨4522934098, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4522934098 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 3926951 (mod 8388608): B = 4523847634 (mod 9663676416), clock 30, endpoint 60454262 + 129140163 z. -/
def route773 : Chain :=
  ⟨⟨4523847634, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4523847634 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 3926971 (mod 8388608): B = 4523870674 (mod 9663676416), clock 30, endpoint 20151524 + 43046721 z. -/
def route774 : Chain :=
  ⟨⟨4523870674, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4523870674 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 3927070 (mod 8388608): B = 4523984722 (mod 9663676416), clock 30, endpoint 181368281 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨4523984722, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4523984722 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 3927237 (mod 8388608): B = 4524177106 (mod 9663676416), clock 30, endpoint 181375994 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨4524177106, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4524177106 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 3927792 (mod 8388608): B = 4524816466 (mod 9663676416), clock 30, endpoint 1632614636 + 3486784401 z. -/
def route777 : Chain :=
  ⟨⟨4524816466, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4524816466 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 3927813 (mod 8388608): B = 4524840658 (mod 9663676416), clock 30, endpoint 181402598 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨4524840658, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4524840658 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 3927977 (mod 8388608): B = 4525029586 (mod 9663676416), clock 30, endpoint 60470057 + 129140163 z. -/
def route779 : Chain :=
  ⟨⟨4525029586, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4525029586 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 3928311 (mod 8388608): B = 4525414354 (mod 9663676416), clock 30, endpoint 20158400 + 43046721 z. -/
def route780 : Chain :=
  ⟨⟨4525414354, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4525414354 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 3928419 (mod 8388608): B = 4525538770 (mod 9663676416), clock 30, endpoint 544291751 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨4525538770, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4525538770 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 3928533 (mod 8388608): B = 4525670098 (mod 9663676416), clock 30, endpoint 544307546 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨4525670098, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4525670098 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 3928921 (mod 8388608): B = 4526117074 (mod 9663676416), clock 30, endpoint 544361303 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨4526117074, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4526117074 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 3929585 (mod 8388608): B = 4526882002 (mod 9663676416), clock 30, endpoint 544453301 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨4526882002, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4526882002 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 3929947 (mod 8388608): B = 4527299026 (mod 9663676416), clock 30, endpoint 544503458 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨4527299026, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4527299026 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 3929958 (mod 8388608): B = 4527311698 (mod 9663676416), clock 30, endpoint 181501661 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨4527311698, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4527311698 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 3929961 (mod 8388608): B = 4527315154 (mod 9663676416), clock 30, endpoint 1633516190 + 3486784401 z. -/
def route787 : Chain :=
  ⟨⟨4527315154, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4527315154 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 3930019 (mod 8388608): B = 4527381970 (mod 9663676416), clock 30, endpoint 181504478 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨4527381970, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4527381970 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 3930074 (mod 8388608): B = 4527445330 (mod 9663676416), clock 30, endpoint 544521053 + 1162261467 z. -/
def route789 : Chain :=
  ⟨⟨4527445330, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4527445330 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 3930915 (mod 8388608): B = 4528414162 (mod 9663676416), clock 30, endpoint 544637576 + 1162261467 z. -/
def route790 : Chain :=
  ⟨⟨4528414162, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4528414162 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 3930954 (mod 8388608): B = 4528459090 (mod 9663676416), clock 30, endpoint 181547660 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨4528459090, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4528459090 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 3931220 (mod 8388608): B = 4528765522 (mod 9663676416), clock 30, endpoint 181559945 + 387420489 z. -/
def route792 : Chain :=
  ⟨⟨4528765522, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4528765522 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 3931402 (mod 8388608): B = 4528975186 (mod 9663676416), clock 30, endpoint 181568351 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨4528975186, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4528975186 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 3931546 (mod 8388608): B = 4529141074 (mod 9663676416), clock 30, endpoint 544725002 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨4529141074, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4529141074 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 3931790 (mod 8388608): B = 4529422162 (mod 9663676416), clock 30, endpoint 181586270 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨4529422162, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4529422162 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 3932005 (mod 8388608): B = 4529669842 (mod 9663676416), clock 30, endpoint 60532067 + 129140163 z. -/
def route796 : Chain :=
  ⟨⟨4529669842, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4529669842 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 3932212 (mod 8388608): B = 4529908306 (mod 9663676416), clock 30, endpoint 544817279 + 1162261467 z. -/
def route797 : Chain :=
  ⟨⟨4529908306, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4529908306 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 3932326 (mod 8388608): B = 4530039634 (mod 9663676416), clock 30, endpoint 544833074 + 1162261467 z. -/
def route798 : Chain :=
  ⟨⟨4530039634, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4530039634 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 3932626 (mod 8388608): B = 4530385234 (mod 9663676416), clock 30, endpoint 181624880 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨4530385234, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4530385234 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 3932751 (mod 8388608): B = 4530529234 (mod 9663676416), clock 30, endpoint 544891961 + 1162261467 z. -/
def route800 : Chain :=
  ⟨⟨4530529234, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4530529234 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 3932998 (mod 8388608): B = 4530813778 (mod 9663676416), clock 30, endpoint 181642061 + 387420489 z. -/
def route801 : Chain :=
  ⟨⟨4530813778, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4530813778 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 3933097 (mod 8388608): B = 4530927826 (mod 9663676416), clock 30, endpoint 181646633 + 387420489 z. -/
def route802 : Chain :=
  ⟨⟨4530927826, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4530927826 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 3933223 (mod 8388608): B = 4531072978 (mod 9663676416), clock 30, endpoint 544957355 + 1162261467 z. -/
def route803 : Chain :=
  ⟨⟨4531072978, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4531072978 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 3933299 (mod 8388608): B = 4531160530 (mod 9663676416), clock 30, endpoint 544967885 + 1162261467 z. -/
def route804 : Chain :=
  ⟨⟨4531160530, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4531160530 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 3933662 (mod 8388608): B = 4531578706 (mod 9663676416), clock 30, endpoint 20185859 + 43046721 z. -/
def route805 : Chain :=
  ⟨⟨4531578706, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4531578706 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 3933829 (mod 8388608): B = 4531771090 (mod 9663676416), clock 30, endpoint 60560147 + 129140163 z. -/
def route806 : Chain :=
  ⟨⟨4531771090, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4531771090 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 3934880 (mod 8388608): B = 4532981842 (mod 9663676416), clock 30, endpoint 545186936 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨4532981842, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4532981842 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 3935575 (mod 8388608): B = 4533782482 (mod 9663676416), clock 30, endpoint 181761077 + 387420489 z. -/
def route808 : Chain :=
  ⟨⟨4533782482, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4533782482 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 3935630 (mod 8388608): B = 4533845842 (mod 9663676416), clock 30, endpoint 545290850 + 1162261467 z. -/
def route809 : Chain :=
  ⟨⟨4533845842, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4533845842 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 3935750 (mod 8388608): B = 4533984082 (mod 9663676416), clock 30, endpoint 60589721 + 129140163 z. -/
def route810 : Chain :=
  ⟨⟨4533984082, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4533984082 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 3935995 (mod 8388608): B = 4534266322 (mod 9663676416), clock 30, endpoint 60593492 + 129140163 z. -/
def route811 : Chain :=
  ⟨⟨4534266322, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4534266322 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 3937230 (mod 8388608): B = 4535689042 (mod 9663676416), clock 30, endpoint 1636537601 + 3486784401 z. -/
def route812 : Chain :=
  ⟨⟨4535689042, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4535689042 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 3937344 (mod 8388608): B = 4535820370 (mod 9663676416), clock 30, endpoint 1636584986 + 3486784401 z. -/
def route813 : Chain :=
  ⟨⟨4535820370, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4535820370 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 3937470 (mod 8388608): B = 4535965522 (mod 9663676416), clock 30, endpoint 60616199 + 129140163 z. -/
def route814 : Chain :=
  ⟨⟨4535965522, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4535965522 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 3937741 (mod 8388608): B = 4536277714 (mod 9663676416), clock 30, endpoint 181861112 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨4536277714, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4536277714 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 3938166 (mod 8388608): B = 4536767314 (mod 9663676416), clock 30, endpoint 181880741 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨4536767314, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4536767314 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 3938515 (mod 8388608): B = 4537169362 (mod 9663676416), clock 30, endpoint 181896860 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨4537169362, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4537169362 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 3938968 (mod 8388608): B = 4537691218 (mod 9663676416), clock 30, endpoint 1637260013 + 3486784401 z. -/
def route818 : Chain :=
  ⟨⟨4537691218, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4537691218 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 3939123 (mod 8388608): B = 4537869778 (mod 9663676416), clock 30, endpoint 4911973319 + 10460353203 z. -/
def route819 : Chain :=
  ⟨⟨4537869778, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4537869778 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 3939541 (mod 8388608): B = 4538351314 (mod 9663676416), clock 30, endpoint 181944245 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨4538351314, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4538351314 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 3939627 (mod 8388608): B = 4538450386 (mod 9663676416), clock 30, endpoint 545844644 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨4538450386, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4538450386 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 3939831 (mod 8388608): B = 4538685394 (mod 9663676416), clock 30, endpoint 181957637 + 387420489 z. -/
def route822 : Chain :=
  ⟨⟨4538685394, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4538685394 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 3940250 (mod 8388608): B = 4539168082 (mod 9663676416), clock 30, endpoint 1637792885 + 3486784401 z. -/
def route823 : Chain :=
  ⟨⟨4539168082, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539168082 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 3940485 (mod 8388608): B = 4539438802 (mod 9663676416), clock 30, endpoint 181987841 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨4539438802, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539438802 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 3940654 (mod 8388608): B = 4539633490 (mod 9663676416), clock 30, endpoint 545986937 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨4539633490, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539633490 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 3940743 (mod 8388608): B = 4539736018 (mod 9663676416), clock 30, endpoint 181999757 + 387420489 z. -/
def route826 : Chain :=
  ⟨⟨4539736018, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539736018 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 3940882 (mod 8388608): B = 4539896146 (mod 9663676416), clock 30, endpoint 546018527 + 1162261467 z. -/
def route827 : Chain :=
  ⟨⟨4539896146, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539896146 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 3941006 (mod 8388608): B = 4540038994 (mod 9663676416), clock 30, endpoint 546035708 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨4540038994, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4540038994 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 3941574 (mod 8388608): B = 4540693330 (mod 9663676416), clock 30, endpoint 60679379 + 129140163 z. -/
def route829 : Chain :=
  ⟨⟨4540693330, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4540693330 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 3941785 (mod 8388608): B = 4540936402 (mod 9663676416), clock 30, endpoint 60682628 + 129140163 z. -/
def route830 : Chain :=
  ⟨⟨4540936402, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4540936402 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 3942206 (mod 8388608): B = 4541421394 (mod 9663676416), clock 30, endpoint 546201974 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨4541421394, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4541421394 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 3942769 (mod 8388608): B = 4542069970 (mod 9663676416), clock 30, endpoint 546279977 + 1162261467 z. -/
def route832 : Chain :=
  ⟨⟨4542069970, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4542069970 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 3942772 (mod 8388608): B = 4542073426 (mod 9663676416), clock 30, endpoint 546280391 + 1162261467 z. -/
def route833 : Chain :=
  ⟨⟨4542073426, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4542073426 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 3943829 (mod 8388608): B = 4543291090 (mod 9663676416), clock 30, endpoint 20238032 + 43046721 z. -/
def route834 : Chain :=
  ⟨⟨4543291090, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4543291090 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 3944075 (mod 8388608): B = 4543574482 (mod 9663676416), clock 30, endpoint 60717881 + 129140163 z. -/
def route835 : Chain :=
  ⟨⟨4543574482, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4543574482 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 3945227 (mod 8388608): B = 4544901586 (mod 9663676416), clock 30, endpoint 182206847 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨4544901586, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4544901586 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 3945232 (mod 8388608): B = 4544907346 (mod 9663676416), clock 30, endpoint 546621230 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨4544907346, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4544907346 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 3945410 (mod 8388608): B = 4545112402 (mod 9663676416), clock 30, endpoint 182215298 + 387420489 z. -/
def route838 : Chain :=
  ⟨⟨4545112402, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4545112402 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 3945647 (mod 8388608): B = 4545385426 (mod 9663676416), clock 30, endpoint 60742082 + 129140163 z. -/
def route839 : Chain :=
  ⟨⟨4545385426, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4545385426 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 3945899 (mod 8388608): B = 4545675730 (mod 9663676416), clock 30, endpoint 60745961 + 129140163 z. -/
def route840 : Chain :=
  ⟨⟨4545675730, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4545675730 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 3946286 (mod 8388608): B = 4546121554 (mod 9663676416), clock 30, endpoint 546767264 + 1162261467 z. -/
def route841 : Chain :=
  ⟨⟨4546121554, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4546121554 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 3946458 (mod 8388608): B = 4546319698 (mod 9663676416), clock 30, endpoint 1640373284 + 3486784401 z. -/
def route842 : Chain :=
  ⟨⟨4546319698, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4546319698 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 3946543 (mod 8388608): B = 4546417618 (mod 9663676416), clock 30, endpoint 1640408618 + 3486784401 z. -/
def route843 : Chain :=
  ⟨⟨4546417618, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4546417618 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 3947100 (mod 8388608): B = 4547059282 (mod 9663676416), clock 30, endpoint 20254817 + 43046721 z. -/
def route844 : Chain :=
  ⟨⟨4547059282, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4547059282 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 3947280 (mod 8388608): B = 4547266642 (mod 9663676416), clock 30, endpoint 182301662 + 387420489 z. -/
def route845 : Chain :=
  ⟨⟨4547266642, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4547266642 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 3947606 (mod 8388608): B = 4547642194 (mod 9663676416), clock 30, endpoint 546950153 + 1162261467 z. -/
def route846 : Chain :=
  ⟨⟨4547642194, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4547642194 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 3947622 (mod 8388608): B = 4547660626 (mod 9663676416), clock 30, endpoint 182317457 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨4547660626, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4547660626 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 3947720 (mod 8388608): B = 4547773522 (mod 9663676416), clock 30, endpoint 546965948 + 1162261467 z. -/
def route848 : Chain :=
  ⟨⟨4547773522, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4547773522 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 3947842 (mod 8388608): B = 4547914066 (mod 9663676416), clock 30, endpoint 182327618 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨4547914066, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4547914066 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 3947951 (mod 8388608): B = 4548039634 (mod 9663676416), clock 30, endpoint 60777551 + 129140163 z. -/
def route850 : Chain :=
  ⟨⟨4548039634, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4548039634 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 3947963 (mod 8388608): B = 4548053458 (mod 9663676416), clock 30, endpoint 182333207 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨4548053458, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4548053458 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 3948024 (mod 8388608): B = 4548123730 (mod 9663676416), clock 30, endpoint 547008068 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨4548123730, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4548123730 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 3948040 (mod 8388608): B = 4548142162 (mod 9663676416), clock 30, endpoint 182336762 + 387420489 z. -/
def route853 : Chain :=
  ⟨⟨4548142162, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4548142162 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 3948690 (mod 8388608): B = 4548890962 (mod 9663676416), clock 30, endpoint 547100345 + 1162261467 z. -/
def route854 : Chain :=
  ⟨⟨4548890962, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4548890962 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 3948830 (mod 8388608): B = 4549052242 (mod 9663676416), clock 30, endpoint 182373248 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨4549052242, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4549052242 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 3949632 (mod 8388608): B = 4549976146 (mod 9663676416), clock 30, endpoint 547230860 + 1162261467 z. -/
def route856 : Chain :=
  ⟨⟨4549976146, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4549976146 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 3949811 (mod 8388608): B = 4550182354 (mod 9663676416), clock 30, endpoint 182418554 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨4550182354, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4550182354 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 3950195 (mod 8388608): B = 4550624722 (mod 9663676416), clock 30, endpoint 547308866 + 1162261467 z. -/
def route858 : Chain :=
  ⟨⟨4550624722, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4550624722 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 3950214 (mod 8388608): B = 4550646610 (mod 9663676416), clock 30, endpoint 60812390 + 129140163 z. -/
def route859 : Chain :=
  ⟨⟨4550646610, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4550646610 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 3950376 (mod 8388608): B = 4550833234 (mod 9663676416), clock 30, endpoint 60814883 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨4550833234, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4550833234 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 3950641 (mod 8388608): B = 4551138514 (mod 9663676416), clock 30, endpoint 547370660 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨4551138514, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4551138514 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 3950826 (mod 8388608): B = 4551351634 (mod 9663676416), clock 30, endpoint 547396292 + 1162261467 z. -/
def route862 : Chain :=
  ⟨⟨4551351634, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4551351634 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 3950886 (mod 8388608): B = 4551420754 (mod 9663676416), clock 30, endpoint 547404605 + 1162261467 z. -/
def route863 : Chain :=
  ⟨⟨4551420754, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4551420754 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 3951426 (mod 8388608): B = 4552042834 (mod 9663676416), clock 30, endpoint 547479425 + 1162261467 z. -/
def route864 : Chain :=
  ⟨⟨4552042834, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4552042834 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 3951576 (mod 8388608): B = 4552215634 (mod 9663676416), clock 30, endpoint 547500206 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨4552215634, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4552215634 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 3952054 (mod 8388608): B = 4552766290 (mod 9663676416), clock 30, endpoint 547566434 + 1162261467 z. -/
def route866 : Chain :=
  ⟨⟨4552766290, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4552766290 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 3952471 (mod 8388608): B = 4553246674 (mod 9663676416), clock 30, endpoint 182541404 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨4553246674, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4553246674 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 3953064 (mod 8388608): B = 4553929810 (mod 9663676416), clock 30, endpoint 182568791 + 387420489 z. -/
def route868 : Chain :=
  ⟨⟨4553929810, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4553929810 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 3953424 (mod 8388608): B = 4554344530 (mod 9663676416), clock 30, endpoint 1643268752 + 3486784401 z. -/
def route869 : Chain :=
  ⟨⟨4554344530, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4554344530 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 3953986 (mod 8388608): B = 4554991954 (mod 9663676416), clock 30, endpoint 60870458 + 129140163 z. -/
def route870 : Chain :=
  ⟨⟨4554991954, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4554991954 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 3954310 (mod 8388608): B = 4555365202 (mod 9663676416), clock 30, endpoint 20291816 + 43046721 z. -/
def route871 : Chain :=
  ⟨⟨4555365202, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4555365202 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 3954409 (mod 8388608): B = 4555479250 (mod 9663676416), clock 30, endpoint 182630909 + 387420489 z. -/
def route872 : Chain :=
  ⟨⟨4555479250, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4555479250 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 3954523 (mod 8388608): B = 4555610578 (mod 9663676416), clock 30, endpoint 182636174 + 387420489 z. -/
def route873 : Chain :=
  ⟨⟨4555610578, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4555610578 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 3954911 (mod 8388608): B = 4556057554 (mod 9663676416), clock 30, endpoint 182654093 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨4556057554, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4556057554 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 3955459 (mod 8388608): B = 4556688850 (mod 9663676416), clock 30, endpoint 548038205 + 1162261467 z. -/
def route875 : Chain :=
  ⟨⟨4556688850, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4556688850 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 3955757 (mod 8388608): B = 4557032146 (mod 9663676416), clock 30, endpoint 20299241 + 43046721 z. -/
def route876 : Chain :=
  ⟨⟨4557032146, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557032146 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 3955807 (mod 8388608): B = 4557089746 (mod 9663676416), clock 30, endpoint 548086421 + 1162261467 z. -/
def route877 : Chain :=
  ⟨⟨4557089746, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557089746 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 3955926 (mod 8388608): B = 4557226834 (mod 9663676416), clock 30, endpoint 548102909 + 1162261467 z. -/
def route878 : Chain :=
  ⟨⟨4557226834, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557226834 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 3956038 (mod 8388608): B = 4557355858 (mod 9663676416), clock 30, endpoint 60902048 + 129140163 z. -/
def route879 : Chain :=
  ⟨⟨4557355858, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557355858 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 3956051 (mod 8388608): B = 4557370834 (mod 9663676416), clock 30, endpoint 182706743 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨4557370834, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557370834 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 3956078 (mod 8388608): B = 4557401938 (mod 9663676416), clock 30, endpoint 548123969 + 1162261467 z. -/
def route881 : Chain :=
  ⟨⟨4557401938, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557401938 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 3956127 (mod 8388608): B = 4557458386 (mod 9663676416), clock 30, endpoint 182710253 + 387420489 z. -/
def route882 : Chain :=
  ⟨⟨4557458386, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557458386 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 3956306 (mod 8388608): B = 4557664594 (mod 9663676416), clock 30, endpoint 548155559 + 1162261467 z. -/
def route883 : Chain :=
  ⟨⟨4557664594, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557664594 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 3956399 (mod 8388608): B = 4557771730 (mod 9663676416), clock 30, endpoint 182722817 + 387420489 z. -/
def route884 : Chain :=
  ⟨⟨4557771730, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557771730 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 3956720 (mod 8388608): B = 4558141522 (mod 9663676416), clock 30, endpoint 1644638762 + 3486784401 z. -/
def route885 : Chain :=
  ⟨⟨4558141522, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4558141522 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 3956846 (mod 8388608): B = 4558286674 (mod 9663676416), clock 30, endpoint 1644691130 + 3486784401 z. -/
def route886 : Chain :=
  ⟨⟨4558286674, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4558286674 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 3957062 (mod 8388608): B = 4558535506 (mod 9663676416), clock 30, endpoint 1644780917 + 3486784401 z. -/
def route887 : Chain :=
  ⟨⟨4558535506, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4558535506 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 3957343 (mod 8388608): B = 4558859218 (mod 9663676416), clock 30, endpoint 182766413 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨4558859218, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4558859218 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 3957375 (mod 8388608): B = 4558896082 (mod 9663676416), clock 30, endpoint 60922631 + 129140163 z. -/
def route889 : Chain :=
  ⟨⟨4558896082, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4558896082 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 3957550 (mod 8388608): B = 4559097682 (mod 9663676416), clock 30, endpoint 548327918 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨4559097682, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4559097682 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 3957670 (mod 8388608): B = 4559235922 (mod 9663676416), clock 30, endpoint 182781515 + 387420489 z. -/
def route891 : Chain :=
  ⟨⟨4559235922, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4559235922 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 3957715 (mod 8388608): B = 4559287762 (mod 9663676416), clock 30, endpoint 182783594 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨4559287762, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4559287762 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 3957959 (mod 8388608): B = 4559568850 (mod 9663676416), clock 30, endpoint 60931622 + 129140163 z. -/
def route893 : Chain :=
  ⟨⟨4559568850, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4559568850 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 3958145 (mod 8388608): B = 4559783122 (mod 9663676416), clock 30, endpoint 548410358 + 1162261467 z. -/
def route894 : Chain :=
  ⟨⟨4559783122, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4559783122 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 3958200 (mod 8388608): B = 4559846482 (mod 9663676416), clock 30, endpoint 1645253930 + 3486784401 z. -/
def route895 : Chain :=
  ⟨⟨4559846482, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4559846482 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 3958235 (mod 8388608): B = 4559886802 (mod 9663676416), clock 30, endpoint 60935870 + 129140163 z. -/
def route896 : Chain :=
  ⟨⟨4559886802, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4559886802 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 3959335 (mod 8388608): B = 4561154002 (mod 9663676416), clock 30, endpoint 14811531311 + 31381059609 z. -/
def route897 : Chain :=
  ⟨⟨4561154002, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4561154002 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 3959641 (mod 8388608): B = 4561506514 (mod 9663676416), clock 30, endpoint 60957515 + 129140163 z. -/
def route898 : Chain :=
  ⟨⟨4561506514, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4561506514 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 3959855 (mod 8388608): B = 4561753042 (mod 9663676416), clock 30, endpoint 548647283 + 1162261467 z. -/
def route899 : Chain :=
  ⟨⟨4561753042, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4561753042 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 3960197 (mod 8388608): B = 4562147026 (mod 9663676416), clock 30, endpoint 548694668 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨4562147026, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4562147026 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 3960311 (mod 8388608): B = 4562278354 (mod 9663676416), clock 30, endpoint 548710463 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨4562278354, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4562278354 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 3960453 (mod 8388608): B = 4562441938 (mod 9663676416), clock 30, endpoint 60970016 + 129140163 z. -/
def route902 : Chain :=
  ⟨⟨4562441938, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4562441938 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 3960477 (mod 8388608): B = 4562469586 (mod 9663676416), clock 30, endpoint 60970385 + 129140163 z. -/
def route903 : Chain :=
  ⟨⟨4562469586, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4562469586 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 3960585 (mod 8388608): B = 4562594002 (mod 9663676416), clock 30, endpoint 548748425 + 1162261467 z. -/
def route904 : Chain :=
  ⟨⟨4562594002, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4562594002 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 3960880 (mod 8388608): B = 4562933842 (mod 9663676416), clock 30, endpoint 20325530 + 43046721 z. -/
def route905 : Chain :=
  ⟨⟨4562933842, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4562933842 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 3961037 (mod 8388608): B = 4563114706 (mod 9663676416), clock 30, endpoint 182937017 + 387420489 z. -/
def route906 : Chain :=
  ⟨⟨4563114706, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4563114706 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 3961698 (mod 8388608): B = 4563876178 (mod 9663676416), clock 30, endpoint 182967545 + 387420489 z. -/
def route907 : Chain :=
  ⟨⟨4563876178, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4563876178 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 3961959 (mod 8388608): B = 4564176850 (mod 9663676416), clock 30, endpoint 60993200 + 129140163 z. -/
def route908 : Chain :=
  ⟨⟨4564176850, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4564176850 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 3962527 (mod 8388608): B = 4564831186 (mod 9663676416), clock 30, endpoint 1647052481 + 3486784401 z. -/
def route909 : Chain :=
  ⟨⟨4564831186, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4564831186 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 3962579 (mod 8388608): B = 4564891090 (mod 9663676416), clock 30, endpoint 549024698 + 1162261467 z. -/
def route910 : Chain :=
  ⟨⟨4564891090, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4564891090 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 3962670 (mod 8388608): B = 4564995922 (mod 9663676416), clock 30, endpoint 1647111917 + 3486784401 z. -/
def route911 : Chain :=
  ⟨⟨4564995922, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4564995922 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 3963128 (mod 8388608): B = 4565523538 (mod 9663676416), clock 30, endpoint 549100763 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨4565523538, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4565523538 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 3963534 (mod 8388608): B = 4565991250 (mod 9663676416), clock 30, endpoint 549157016 + 1162261467 z. -/
def route913 : Chain :=
  ⟨⟨4565991250, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4565991250 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 3963859 (mod 8388608): B = 4566365650 (mod 9663676416), clock 30, endpoint 61022450 + 129140163 z. -/
def route914 : Chain :=
  ⟨⟨4566365650, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4566365650 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 3964214 (mod 8388608): B = 4566774610 (mod 9663676416), clock 30, endpoint 183083744 + 387420489 z. -/
def route915 : Chain :=
  ⟨⟨4566774610, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4566774610 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 3964302 (mod 8388608): B = 4566875986 (mod 9663676416), clock 30, endpoint 4943370809 + 10460353203 z. -/
def route916 : Chain :=
  ⟨⟨4566875986, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4566875986 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 3964583 (mod 8388608): B = 4567199698 (mod 9663676416), clock 30, endpoint 549302357 + 1162261467 z. -/
def route917 : Chain :=
  ⟨⟨4567199698, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4567199698 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 3964695 (mod 8388608): B = 4567328722 (mod 9663676416), clock 30, endpoint 61035320 + 129140163 z. -/
def route918 : Chain :=
  ⟨⟨4567328722, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4567328722 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 3965039 (mod 8388608): B = 4567725010 (mod 9663676416), clock 30, endpoint 549365537 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨4567725010, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4567725010 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 3966131 (mod 8388608): B = 4568982994 (mod 9663676416), clock 30, endpoint 549516836 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨4568982994, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4568982994 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 3966435 (mod 8388608): B = 4569333202 (mod 9663676416), clock 30, endpoint 6784679 + 14348907 z. -/
def route921 : Chain :=
  ⟨⟨4569333202, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569333202 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 3966843 (mod 8388608): B = 4569803218 (mod 9663676416), clock 30, endpoint 20356130 + 43046721 z. -/
def route922 : Chain :=
  ⟨⟨4569803218, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569803218 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 3966854 (mod 8388608): B = 4569815890 (mod 9663676416), clock 30, endpoint 61068557 + 129140163 z. -/
def route923 : Chain :=
  ⟨⟨4569815890, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569815890 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 3966886 (mod 8388608): B = 4569852754 (mod 9663676416), clock 30, endpoint 549621443 + 1162261467 z. -/
def route924 : Chain :=
  ⟨⟨4569852754, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569852754 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 3967942 (mod 8388608): B = 4571069266 (mod 9663676416), clock 30, endpoint 549767756 + 1162261467 z. -/
def route925 : Chain :=
  ⟨⟨4571069266, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4571069266 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 3968972 (mod 8388608): B = 4572255826 (mod 9663676416), clock 30, endpoint 183303488 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨4572255826, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4572255826 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 3969256 (mod 8388608): B = 4572582994 (mod 9663676416), clock 30, endpoint 1649849435 + 3486784401 z. -/
def route927 : Chain :=
  ⟨⟨4572582994, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4572582994 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 3969778 (mod 8388608): B = 4573184338 (mod 9663676416), clock 30, endpoint 1650066410 + 3486784401 z. -/
def route928 : Chain :=
  ⟨⟨4573184338, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4573184338 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 3969982 (mod 8388608): B = 4573419346 (mod 9663676416), clock 30, endpoint 550050401 + 1162261467 z. -/
def route929 : Chain :=
  ⟨⟨4573419346, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4573419346 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 3970469 (mod 8388608): B = 4573980370 (mod 9663676416), clock 30, endpoint 183372626 + 387420489 z. -/
def route930 : Chain :=
  ⟨⟨4573980370, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4573980370 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 3970599 (mod 8388608): B = 4574130130 (mod 9663676416), clock 30, endpoint 1650407663 + 3486784401 z. -/
def route931 : Chain :=
  ⟨⟨4574130130, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4574130130 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 3970699 (mod 8388608): B = 4574245330 (mod 9663676416), clock 30, endpoint 61127750 + 129140163 z. -/
def route932 : Chain :=
  ⟨⟨4574245330, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4574245330 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 3971117 (mod 8388608): B = 4574726866 (mod 9663676416), clock 30, endpoint 61134185 + 129140163 z. -/
def route933 : Chain :=
  ⟨⟨4574726866, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4574726866 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 3971541 (mod 8388608): B = 4575215314 (mod 9663676416), clock 30, endpoint 183422135 + 387420489 z. -/
def route934 : Chain :=
  ⟨⟨4575215314, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4575215314 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 3971720 (mod 8388608): B = 4575421522 (mod 9663676416), clock 30, endpoint 550291205 + 1162261467 z. -/
def route935 : Chain :=
  ⟨⟨4575421522, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4575421522 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 3972005 (mod 8388608): B = 4575749842 (mod 9663676416), clock 30, endpoint 1650992078 + 3486784401 z. -/
def route936 : Chain :=
  ⟨⟨4575749842, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4575749842 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 3972138 (mod 8388608): B = 4575903058 (mod 9663676416), clock 30, endpoint 550349120 + 1162261467 z. -/
def route937 : Chain :=
  ⟨⟨4575903058, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4575903058 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 3972263 (mod 8388608): B = 4576047058 (mod 9663676416), clock 30, endpoint 183455480 + 387420489 z. -/
def route938 : Chain :=
  ⟨⟨4576047058, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576047058 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 3972293 (mod 8388608): B = 4576081618 (mod 9663676416), clock 30, endpoint 183456866 + 387420489 z. -/
def route939 : Chain :=
  ⟨⟨4576081618, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576081618 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 3972594 (mod 8388608): B = 4576428370 (mod 9663676416), clock 30, endpoint 550412300 + 1162261467 z. -/
def route940 : Chain :=
  ⟨⟨4576428370, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576428370 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 3972647 (mod 8388608): B = 4576489426 (mod 9663676416), clock 30, endpoint 550419644 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨4576489426, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576489426 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 3972871 (mod 8388608): B = 4576747474 (mod 9663676416), clock 30, endpoint 183483560 + 387420489 z. -/
def route942 : Chain :=
  ⟨⟨4576747474, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576747474 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 3972951 (mod 8388608): B = 4576839634 (mod 9663676416), clock 30, endpoint 550461764 + 1162261467 z. -/
def route943 : Chain :=
  ⟨⟨4576839634, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576839634 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 3972969 (mod 8388608): B = 4576860370 (mod 9663676416), clock 30, endpoint 550464257 + 1162261467 z. -/
def route944 : Chain :=
  ⟨⟨4576860370, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576860370 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 3973194 (mod 8388608): B = 4577119570 (mod 9663676416), clock 30, endpoint 1651486292 + 3486784401 z. -/
def route945 : Chain :=
  ⟨⟨4577119570, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4577119570 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 3973238 (mod 8388608): B = 4577170258 (mod 9663676416), clock 30, endpoint 61166837 + 129140163 z. -/
def route946 : Chain :=
  ⟨⟨4577170258, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4577170258 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 3973549 (mod 8388608): B = 4577528530 (mod 9663676416), clock 30, endpoint 61171625 + 129140163 z. -/
def route947 : Chain :=
  ⟨⟨4577528530, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4577528530 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 3973762 (mod 8388608): B = 4577773906 (mod 9663676416), clock 30, endpoint 550574129 + 1162261467 z. -/
def route948 : Chain :=
  ⟨⟨4577773906, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4577773906 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 3974150 (mod 8388608): B = 4578220882 (mod 9663676416), clock 30, endpoint 61180877 + 129140163 z. -/
def route949 : Chain :=
  ⟨⟨4578220882, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4578220882 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 3974208 (mod 8388608): B = 4578287698 (mod 9663676416), clock 30, endpoint 550635923 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨4578287698, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4578287698 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 3974457 (mod 8388608): B = 4578574546 (mod 9663676416), clock 30, endpoint 183556808 + 387420489 z. -/
def route951 : Chain :=
  ⟨⟨4578574546, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4578574546 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 3974565 (mod 8388608): B = 4578698962 (mod 9663676416), clock 30, endpoint 550685387 + 1162261467 z. -/
def route952 : Chain :=
  ⟨⟨4578698962, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4578698962 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 3974958 (mod 8388608): B = 4579151698 (mod 9663676416), clock 30, endpoint 4956658535 + 10460353203 z. -/
def route953 : Chain :=
  ⟨⟨4579151698, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4579151698 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 3975003 (mod 8388608): B = 4579203538 (mod 9663676416), clock 30, endpoint 550746074 + 1162261467 z. -/
def route954 : Chain :=
  ⟨⟨4579203538, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4579203538 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 3975022 (mod 8388608): B = 4579225426 (mod 9663676416), clock 30, endpoint 183582902 + 387420489 z. -/
def route955 : Chain :=
  ⟨⟨4579225426, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4579225426 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 3975309 (mod 8388608): B = 4579556050 (mod 9663676416), clock 30, endpoint 183596159 + 387420489 z. -/
def route956 : Chain :=
  ⟨⟨4579556050, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4579556050 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 3975430 (mod 8388608): B = 4579695442 (mod 9663676416), clock 30, endpoint 183601748 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨4579695442, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4579695442 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 3975566 (mod 8388608): B = 4579852114 (mod 9663676416), clock 30, endpoint 4957416695 + 10460353203 z. -/
def route958 : Chain :=
  ⟨⟨4579852114, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4579852114 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 3977173 (mod 8388608): B = 4581703378 (mod 9663676416), clock 30, endpoint 183682244 + 387420489 z. -/
def route959 : Chain :=
  ⟨⟨4581703378, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4581703378 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 3977449 (mod 8388608): B = 4582021330 (mod 9663676416), clock 30, endpoint 61231664 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨4582021330, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4582021330 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 3978026 (mod 8388608): B = 4582686034 (mod 9663676416), clock 30, endpoint 551164916 + 1162261467 z. -/
def route961 : Chain :=
  ⟨⟨4582686034, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4582686034 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 3978259 (mod 8388608): B = 4582954450 (mod 9663676416), clock 30, endpoint 183732401 + 387420489 z. -/
def route962 : Chain :=
  ⟨⟨4582954450, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4582954450 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 3978487 (mod 8388608): B = 4583217106 (mod 9663676416), clock 30, endpoint 183742931 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨4583217106, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4583217106 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 3978784 (mod 8388608): B = 4583559250 (mod 9663676416), clock 30, endpoint 183756647 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨4583559250, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4583559250 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 3979007 (mod 8388608): B = 4583816146 (mod 9663676416), clock 30, endpoint 61255649 + 129140163 z. -/
def route965 : Chain :=
  ⟨⟨4583816146, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4583816146 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 3979138 (mod 8388608): B = 4583967058 (mod 9663676416), clock 30, endpoint 551318987 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨4583967058, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4583967058 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 3979159 (mod 8388608): B = 4583991250 (mod 9663676416), clock 30, endpoint 61257989 + 129140163 z. -/
def route967 : Chain :=
  ⟨⟨4583991250, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4583991250 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 3979214 (mod 8388608): B = 4584054610 (mod 9663676416), clock 30, endpoint 551329517 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨4584054610, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4584054610 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 3979285 (mod 8388608): B = 4584136402 (mod 9663676416), clock 30, endpoint 183779786 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨4584136402, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4584136402 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 3979302 (mod 8388608): B = 4584155986 (mod 9663676416), clock 30, endpoint 551341709 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨4584155986, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4584155986 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 3979552 (mod 8388608): B = 4584443986 (mod 9663676416), clock 30, endpoint 183792116 + 387420489 z. -/
def route971 : Chain :=
  ⟨⟨4584443986, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4584443986 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 3979582 (mod 8388608): B = 4584478546 (mod 9663676416), clock 30, endpoint 183793502 + 387420489 z. -/
def route972 : Chain :=
  ⟨⟨4584478546, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4584478546 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 3979855 (mod 8388608): B = 4584793042 (mod 9663676416), clock 30, endpoint 183806111 + 387420489 z. -/
def route973 : Chain :=
  ⟨⟨4584793042, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4584793042 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 3979892 (mod 8388608): B = 4584835666 (mod 9663676416), clock 30, endpoint 1654270364 + 3486784401 z. -/
def route974 : Chain :=
  ⟨⟨4584835666, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4584835666 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 3980084 (mod 8388608): B = 4585056850 (mod 9663676416), clock 30, endpoint 183816686 + 387420489 z. -/
def route975 : Chain :=
  ⟨⟨4585056850, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4585056850 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 3980286 (mod 8388608): B = 4585289554 (mod 9663676416), clock 30, endpoint 4963302398 + 10460353203 z. -/
def route976 : Chain :=
  ⟨⟨4585289554, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4585289554 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 3980339 (mod 8388608): B = 4585350610 (mod 9663676416), clock 30, endpoint 551485388 + 1162261467 z. -/
def route977 : Chain :=
  ⟨⟨4585350610, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4585350610 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 3980380 (mod 8388608): B = 4585397842 (mod 9663676416), clock 30, endpoint 183830357 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨4585397842, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4585397842 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 3980838 (mod 8388608): B = 4585925458 (mod 9663676416), clock 30, endpoint 61283837 + 129140163 z. -/
def route979 : Chain :=
  ⟨⟨4585925458, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4585925458 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 3980920 (mod 8388608): B = 4586019922 (mod 9663676416), clock 30, endpoint 183855296 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨4586019922, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4586019922 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 3981667 (mod 8388608): B = 4586880466 (mod 9663676416), clock 30, endpoint 61296599 + 129140163 z. -/
def route981 : Chain :=
  ⟨⟨4586880466, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4586880466 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 3981779 (mod 8388608): B = 4587009490 (mod 9663676416), clock 30, endpoint 183894968 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨4587009490, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4587009490 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 3981934 (mod 8388608): B = 4587188050 (mod 9663676416), clock 30, endpoint 1655119136 + 3486784401 z. -/
def route983 : Chain :=
  ⟨⟨4587188050, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4587188050 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 3982167 (mod 8388608): B = 4587456466 (mod 9663676416), clock 30, endpoint 1655215985 + 3486784401 z. -/
def route984 : Chain :=
  ⟨⟨4587456466, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4587456466 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 3982798 (mod 8388608): B = 4588183378 (mod 9663676416), clock 30, endpoint 14899304369 + 31381059609 z. -/
def route985 : Chain :=
  ⟨⟨4588183378, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4588183378 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 3983090 (mod 8388608): B = 4588519762 (mod 9663676416), clock 30, endpoint 551866547 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨4588519762, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4588519762 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 3983142 (mod 8388608): B = 4588579666 (mod 9663676416), clock 30, endpoint 61319306 + 129140163 z. -/
def route987 : Chain :=
  ⟨⟨4588579666, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4588579666 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 3983365 (mod 8388608): B = 4588836562 (mod 9663676416), clock 30, endpoint 183968216 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨4588836562, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4588836562 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 3983490 (mod 8388608): B = 4588980562 (mod 9663676416), clock 30, endpoint 551921966 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨4588980562, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4588980562 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 3983717 (mod 8388608): B = 4589242066 (mod 9663676416), clock 30, endpoint 1655860259 + 3486784401 z. -/
def route990 : Chain :=
  ⟨⟨4589242066, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4589242066 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 3983786 (mod 8388608): B = 4589321554 (mod 9663676416), clock 30, endpoint 1655888933 + 3486784401 z. -/
def route991 : Chain :=
  ⟨⟨4589321554, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4589321554 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 3984135 (mod 8388608): B = 4589723602 (mod 9663676416), clock 30, endpoint 184003778 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨4589723602, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4589723602 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 3984180 (mod 8388608): B = 4589775442 (mod 9663676416), clock 30, endpoint 184005857 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨4589775442, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4589775442 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 3984510 (mod 8388608): B = 4590155602 (mod 9663676416), clock 30, endpoint 61340366 + 129140163 z. -/
def route994 : Chain :=
  ⟨⟨4590155602, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4590155602 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 3984679 (mod 8388608): B = 4590350290 (mod 9663676416), clock 30, endpoint 4968780347 + 10460353203 z. -/
def route995 : Chain :=
  ⟨⟨4590350290, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4590350290 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 3985726 (mod 8388608): B = 4591556434 (mod 9663676416), clock 30, endpoint 61359086 + 129140163 z. -/
def route996 : Chain :=
  ⟨⟨4591556434, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4591556434 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 3985731 (mod 8388608): B = 4591562194 (mod 9663676416), clock 30, endpoint 184077488 + 387420489 z. -/
def route997 : Chain :=
  ⟨⟨4591562194, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4591562194 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 3985787 (mod 8388608): B = 4591626706 (mod 9663676416), clock 30, endpoint 6817781 + 14348907 z. -/
def route998 : Chain :=
  ⟨⟨4591626706, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4591626706 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 3986011 (mod 8388608): B = 4591884754 (mod 9663676416), clock 30, endpoint 184090421 + 387420489 z. -/
def route999 : Chain :=
  ⟨⟨4591884754, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4591884754 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 3986232 (mod 8388608): B = 4592139346 (mod 9663676416), clock 30, endpoint 184100627 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨4592139346, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4592139346 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 3986296 (mod 8388608): B = 4592213074 (mod 9663676416), clock 30, endpoint 61367861 + 129140163 z. -/
def route1001 : Chain :=
  ⟨⟨4592213074, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4592213074 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 3986819 (mod 8388608): B = 4592815570 (mod 9663676416), clock 30, endpoint 552383207 + 1162261467 z. -/
def route1002 : Chain :=
  ⟨⟨4592815570, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4592815570 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 3986921 (mod 8388608): B = 4592933074 (mod 9663676416), clock 30, endpoint 552397340 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨4592933074, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4592933074 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 3987023 (mod 8388608): B = 4593050578 (mod 9663676416), clock 30, endpoint 184137158 + 387420489 z. -/
def route1004 : Chain :=
  ⟨⟨4593050578, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4593050578 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 3987479 (mod 8388608): B = 4593575890 (mod 9663676416), clock 30, endpoint 184158218 + 387420489 z. -/
def route1005 : Chain :=
  ⟨⟨4593575890, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4593575890 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 3987666 (mod 8388608): B = 4593791314 (mod 9663676416), clock 30, endpoint 552500561 + 1162261467 z. -/
def route1006 : Chain :=
  ⟨⟨4593791314, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4593791314 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 3987685 (mod 8388608): B = 4593813202 (mod 9663676416), clock 30, endpoint 1657509581 + 3486784401 z. -/
def route1007 : Chain :=
  ⟨⟨4593813202, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4593813202 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 3987715 (mod 8388608): B = 4593847762 (mod 9663676416), clock 30, endpoint 184169117 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨4593847762, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4593847762 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 3988095 (mod 8388608): B = 4594285522 (mod 9663676416), clock 30, endpoint 184186667 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨4594285522, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4594285522 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 3988171 (mod 8388608): B = 4594373074 (mod 9663676416), clock 30, endpoint 184190177 + 387420489 z. -/
def route1010 : Chain :=
  ⟨⟨4594373074, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4594373074 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 3988426 (mod 8388608): B = 4594666834 (mod 9663676416), clock 30, endpoint 552605861 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨4594666834, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4594666834 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 3988593 (mod 8388608): B = 4594859218 (mod 9663676416), clock 30, endpoint 1657886996 + 3486784401 z. -/
def route1012 : Chain :=
  ⟨⟨4594859218, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4594859218 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 3988935 (mod 8388608): B = 4595253202 (mod 9663676416), clock 30, endpoint 552676385 + 1162261467 z. -/
def route1013 : Chain :=
  ⟨⟨4595253202, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595253202 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 3988992 (mod 8388608): B = 4595318866 (mod 9663676416), clock 30, endpoint 184228094 + 387420489 z. -/
def route1014 : Chain :=
  ⟨⟨4595318866, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595318866 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 3989334 (mod 8388608): B = 4595712850 (mod 9663676416), clock 30, endpoint 184243889 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨4595712850, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595712850 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 3989339 (mod 8388608): B = 4595718610 (mod 9663676416), clock 30, endpoint 184244120 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨4595718610, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595718610 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 3989587 (mod 8388608): B = 4596004306 (mod 9663676416), clock 30, endpoint 20472842 + 43046721 z. -/
def route1017 : Chain :=
  ⟨⟨4596004306, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4596004306 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 3989898 (mod 8388608): B = 4596362578 (mod 9663676416), clock 30, endpoint 552809810 + 1162261467 z. -/
def route1018 : Chain :=
  ⟨⟨4596362578, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4596362578 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 3990136 (mod 8388608): B = 4596636754 (mod 9663676416), clock 30, endpoint 552842786 + 1162261467 z. -/
def route1019 : Chain :=
  ⟨⟨4596636754, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4596636754 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 3990293 (mod 8388608): B = 4596817618 (mod 9663676416), clock 30, endpoint 61429394 + 129140163 z. -/
def route1020 : Chain :=
  ⟨⟨4596817618, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4596817618 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 3990392 (mod 8388608): B = 4596931666 (mod 9663676416), clock 30, endpoint 20476973 + 43046721 z. -/
def route1021 : Chain :=
  ⟨⟨4596931666, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4596931666 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 3990499 (mod 8388608): B = 4597054930 (mod 9663676416), clock 30, endpoint 20477522 + 43046721 z. -/
def route1022 : Chain :=
  ⟨⟨4597054930, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4597054930 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 3990683 (mod 8388608): B = 4597266898 (mod 9663676416), clock 30, endpoint 552918575 + 1162261467 z. -/
def route1023 : Chain :=
  ⟨⟨4597266898, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4597266898 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 3990873 (mod 8388608): B = 4597485778 (mod 9663676416), clock 30, endpoint 552944900 + 1162261467 z. -/
def route1024 : Chain :=
  ⟨⟨4597485778, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4597485778 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 3991305 (mod 8388608): B = 4597983442 (mod 9663676416), clock 30, endpoint 61444973 + 129140163 z. -/
def route1025 : Chain :=
  ⟨⟨4597983442, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4597983442 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 3991322 (mod 8388608): B = 4598003026 (mod 9663676416), clock 30, endpoint 553007108 + 1162261467 z. -/
def route1026 : Chain :=
  ⟨⟨4598003026, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4598003026 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 3991661 (mod 8388608): B = 4598393554 (mod 9663676416), clock 30, endpoint 61450454 + 129140163 z. -/
def route1027 : Chain :=
  ⟨⟨4598393554, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4598393554 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 3991831 (mod 8388608): B = 4598589394 (mod 9663676416), clock 30, endpoint 553077632 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨4598589394, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4598589394 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 3991982 (mod 8388608): B = 4598763346 (mod 9663676416), clock 30, endpoint 1659295658 + 3486784401 z. -/
def route1029 : Chain :=
  ⟨⟨4598763346, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4598763346 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 3992483 (mod 8388608): B = 4599340498 (mod 9663676416), clock 30, endpoint 61463108 + 129140163 z. -/
def route1030 : Chain :=
  ⟨⟨4599340498, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4599340498 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 3992773 (mod 8388608): B = 4599674578 (mod 9663676416), clock 30, endpoint 553208150 + 1162261467 z. -/
def route1031 : Chain :=
  ⟨⟨4599674578, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4599674578 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 3993349 (mod 8388608): B = 4600338130 (mod 9663676416), clock 30, endpoint 20492147 + 43046721 z. -/
def route1032 : Chain :=
  ⟨⟨4600338130, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4600338130 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 3993986 (mod 8388608): B = 4601071954 (mod 9663676416), clock 30, endpoint 1660128635 + 3486784401 z. -/
def route1033 : Chain :=
  ⟨⟨4601071954, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4601071954 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 3994070 (mod 8388608): B = 4601168722 (mod 9663676416), clock 30, endpoint 553387850 + 1162261467 z. -/
def route1034 : Chain :=
  ⟨⟨4601168722, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4601168722 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 3994160 (mod 8388608): B = 4601272402 (mod 9663676416), clock 30, endpoint 184466774 + 387420489 z. -/
def route1035 : Chain :=
  ⟨⟨4601272402, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4601272402 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 3994200 (mod 8388608): B = 4601318482 (mod 9663676416), clock 30, endpoint 553405862 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨4601318482, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4601318482 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 3994373 (mod 8388608): B = 4601517778 (mod 9663676416), clock 30, endpoint 184476611 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨4601517778, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4601517778 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 3994518 (mod 8388608): B = 4601684818 (mod 9663676416), clock 30, endpoint 1660349765 + 3486784401 z. -/
def route1038 : Chain :=
  ⟨⟨4601684818, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4601684818 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 3994533 (mod 8388608): B = 4601702098 (mod 9663676416), clock 30, endpoint 1660356002 + 3486784401 z. -/
def route1039 : Chain :=
  ⟨⟨4601702098, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4601702098 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 3994882 (mod 8388608): B = 4602104146 (mod 9663676416), clock 30, endpoint 184500119 + 387420489 z. -/
def route1040 : Chain :=
  ⟨⟨4602104146, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4602104146 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 3994991 (mod 8388608): B = 4602229714 (mod 9663676416), clock 30, endpoint 61501718 + 129140163 z. -/
def route1041 : Chain :=
  ⟨⟨4602229714, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4602229714 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 3995224 (mod 8388608): B = 4602498130 (mod 9663676416), clock 30, endpoint 184515914 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨4602498130, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4602498130 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 3995376 (mod 8388608): B = 4602673234 (mod 9663676416), clock 30, endpoint 184522934 + 387420489 z. -/
def route1043 : Chain :=
  ⟨⟨4602673234, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4602673234 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 3995483 (mod 8388608): B = 4602796498 (mod 9663676416), clock 30, endpoint 1660750877 + 3486784401 z. -/
def route1044 : Chain :=
  ⟨⟨4602796498, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4602796498 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 3995502 (mod 8388608): B = 4602818386 (mod 9663676416), clock 30, endpoint 553586258 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨4602818386, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4602818386 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 3995768 (mod 8388608): B = 4603124818 (mod 9663676416), clock 30, endpoint 553623113 + 1162261467 z. -/
def route1046 : Chain :=
  ⟨⟨4603124818, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4603124818 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 3995789 (mod 8388608): B = 4603149010 (mod 9663676416), clock 30, endpoint 61514003 + 129140163 z. -/
def route1047 : Chain :=
  ⟨⟨4603149010, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4603149010 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 3996019 (mod 8388608): B = 4603413970 (mod 9663676416), clock 30, endpoint 553657889 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨4603413970, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4603413970 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 3996118 (mod 8388608): B = 4603528018 (mod 9663676416), clock 30, endpoint 4983044447 + 10460353203 z. -/
def route1049 : Chain :=
  ⟨⟨4603528018, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4603528018 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 3996473 (mod 8388608): B = 4603936978 (mod 9663676416), clock 30, endpoint 61524533 + 129140163 z. -/
def route1050 : Chain :=
  ⟨⟨4603936978, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4603936978 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 3996542 (mod 8388608): B = 4604016466 (mod 9663676416), clock 30, endpoint 553730357 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨4604016466, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4604016466 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 3996855 (mod 8388608): B = 4604377042 (mod 9663676416), clock 30, endpoint 4983963464 + 10460353203 z. -/
def route1052 : Chain :=
  ⟨⟨4604377042, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4604377042 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 3997022 (mod 8388608): B = 4604569426 (mod 9663676416), clock 30, endpoint 553796858 + 1162261467 z. -/
def route1053 : Chain :=
  ⟨⟨4604569426, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4604569426 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 3997842 (mod 8388608): B = 4605514066 (mod 9663676416), clock 30, endpoint 1661731409 + 3486784401 z. -/
def route1054 : Chain :=
  ⟨⟨4605514066, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4605514066 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 3998183 (mod 8388608): B = 4605906898 (mod 9663676416), clock 30, endpoint 61550858 + 129140163 z. -/
def route1055 : Chain :=
  ⟨⟨4605906898, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4605906898 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 3999234 (mod 8388608): B = 4607117650 (mod 9663676416), clock 30, endpoint 554103335 + 1162261467 z. -/
def route1056 : Chain :=
  ⟨⟨4607117650, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4607117650 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 3999283 (mod 8388608): B = 4607174098 (mod 9663676416), clock 30, endpoint 184703375 + 387420489 z. -/
def route1057 : Chain :=
  ⟨⟨4607174098, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4607174098 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 3999556 (mod 8388608): B = 4607488594 (mod 9663676416), clock 30, endpoint 184715984 + 387420489 z. -/
def route1058 : Chain :=
  ⟨⟨4607488594, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4607488594 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 3999670 (mod 8388608): B = 4607619922 (mod 9663676416), clock 30, endpoint 184721249 + 387420489 z. -/
def route1059 : Chain :=
  ⟨⟨4607619922, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4607619922 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 3999893 (mod 8388608): B = 4607876818 (mod 9663676416), clock 30, endpoint 61577183 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨4607876818, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4607876818 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 4000074 (mod 8388608): B = 4608085330 (mod 9663676416), clock 30, endpoint 1662659156 + 3486784401 z. -/
def route1061 : Chain :=
  ⟨⟨4608085330, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4608085330 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 4000150 (mod 8388608): B = 4608172882 (mod 9663676416), clock 30, endpoint 1662690746 + 3486784401 z. -/
def route1062 : Chain :=
  ⟨⟨4608172882, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4608172882 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 4000302 (mod 8388608): B = 4608347986 (mod 9663676416), clock 30, endpoint 1662753926 + 3486784401 z. -/
def route1063 : Chain :=
  ⟨⟨4608347986, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4608347986 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 4000774 (mod 8388608): B = 4608891730 (mod 9663676416), clock 30, endpoint 61590746 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨4608891730, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4608891730 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 4000872 (mod 8388608): B = 4609004626 (mod 9663676416), clock 30, endpoint 1662990851 + 3486784401 z. -/
def route1065 : Chain :=
  ⟨⟨4609004626, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4609004626 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 4001107 (mod 8388608): B = 4609275346 (mod 9663676416), clock 30, endpoint 184787615 + 387420489 z. -/
def route1066 : Chain :=
  ⟨⟨4609275346, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4609275346 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 4001557 (mod 8388608): B = 4609793746 (mod 9663676416), clock 30, endpoint 20534267 + 43046721 z. -/
def route1067 : Chain :=
  ⟨⟨4609793746, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4609793746 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 4001563 (mod 8388608): B = 4609800658 (mod 9663676416), clock 30, endpoint 184808675 + 387420489 z. -/
def route1068 : Chain :=
  ⟨⟨4609800658, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4609800658 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 4001776 (mod 8388608): B = 4610046034 (mod 9663676416), clock 30, endpoint 184818512 + 387420489 z. -/
def route1069 : Chain :=
  ⟨⟨4610046034, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4610046034 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 4002487 (mod 8388608): B = 4610865106 (mod 9663676416), clock 30, endpoint 554554046 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨4610865106, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4610865106 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 4002787 (mod 8388608): B = 4611210706 (mod 9663676416), clock 30, endpoint 6846860 + 14348907 z. -/
def route1071 : Chain :=
  ⟨⟨4611210706, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4611210706 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 4003107 (mod 8388608): B = 4611579346 (mod 9663676416), clock 30, endpoint 554639948 + 1162261467 z. -/
def route1072 : Chain :=
  ⟨⟨4611579346, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4611579346 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 4003585 (mod 8388608): B = 4612130002 (mod 9663676416), clock 30, endpoint 184902059 + 387420489 z. -/
def route1073 : Chain :=
  ⟨⟨4612130002, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612130002 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 4003726 (mod 8388608): B = 4612292434 (mod 9663676416), clock 30, endpoint 554725712 + 1162261467 z. -/
def route1074 : Chain :=
  ⟨⟨4612292434, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612292434 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 4003813 (mod 8388608): B = 4612392658 (mod 9663676416), clock 30, endpoint 184912589 + 387420489 z. -/
def route1075 : Chain :=
  ⟨⟨4612392658, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612392658 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 4003840 (mod 8388608): B = 4612423762 (mod 9663676416), clock 30, endpoint 554741507 + 1162261467 z. -/
def route1076 : Chain :=
  ⟨⟨4612423762, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612423762 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 4003973 (mod 8388608): B = 4612576978 (mod 9663676416), clock 30, endpoint 1664279804 + 3486784401 z. -/
def route1077 : Chain :=
  ⟨⟨4612576978, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612576978 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 4003992 (mod 8388608): B = 4612598866 (mod 9663676416), clock 30, endpoint 554762567 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨4612598866, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612598866 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 4004051 (mod 8388608): B = 4612666834 (mod 9663676416), clock 30, endpoint 20547065 + 43046721 z. -/
def route1079 : Chain :=
  ⟨⟨4612666834, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612666834 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 4004073 (mod 8388608): B = 4612692178 (mod 9663676416), clock 30, endpoint 61641533 + 129140163 z. -/
def route1080 : Chain :=
  ⟨⟨4612692178, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612692178 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 4004083 (mod 8388608): B = 4612703698 (mod 9663676416), clock 30, endpoint 554775176 + 1162261467 z. -/
def route1081 : Chain :=
  ⟨⟨4612703698, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612703698 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 4004187 (mod 8388608): B = 4612823506 (mod 9663676416), clock 30, endpoint 61643288 + 129140163 z. -/
def route1082 : Chain :=
  ⟨⟨4612823506, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612823506 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 4004307 (mod 8388608): B = 4612961746 (mod 9663676416), clock 30, endpoint 184935404 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨4612961746, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612961746 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 4004463 (mod 8388608): B = 4613141458 (mod 9663676416), clock 30, endpoint 554827826 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨4613141458, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4613141458 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 4004649 (mod 8388608): B = 4613355730 (mod 9663676416), clock 30, endpoint 184951199 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨4613355730, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4613355730 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 4005077 (mod 8388608): B = 4613848786 (mod 9663676416), clock 30, endpoint 20552330 + 43046721 z. -/
def route1086 : Chain :=
  ⟨⟨4613848786, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4613848786 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 4005523 (mod 8388608): B = 4614362578 (mod 9663676416), clock 30, endpoint 184991564 + 387420489 z. -/
def route1087 : Chain :=
  ⟨⟨4614362578, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4614362578 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 4005598 (mod 8388608): B = 4614448978 (mod 9663676416), clock 30, endpoint 184995029 + 387420489 z. -/
def route1088 : Chain :=
  ⟨⟨4614448978, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4614448978 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 4005658 (mod 8388608): B = 4614518098 (mod 9663676416), clock 30, endpoint 1664980184 + 3486784401 z. -/
def route1089 : Chain :=
  ⟨⟨4614518098, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4614518098 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 4005736 (mod 8388608): B = 4614607954 (mod 9663676416), clock 30, endpoint 185001401 + 387420489 z. -/
def route1090 : Chain :=
  ⟨⟨4614607954, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4614607954 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 4005769 (mod 8388608): B = 4614645970 (mod 9663676416), clock 30, endpoint 61667642 + 129140163 z. -/
def route1091 : Chain :=
  ⟨⟨4614645970, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4614645970 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 4006110 (mod 8388608): B = 4615038802 (mod 9663676416), clock 30, endpoint 555056021 + 1162261467 z. -/
def route1092 : Chain :=
  ⟨⟨4615038802, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4615038802 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 4006139 (mod 8388608): B = 4615072210 (mod 9663676416), clock 30, endpoint 61673339 + 129140163 z. -/
def route1093 : Chain :=
  ⟨⟨4615072210, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4615072210 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 4006318 (mod 8388608): B = 4615278418 (mod 9663676416), clock 30, endpoint 44961871979 + 94143178827 z. -/
def route1094 : Chain :=
  ⟨⟨4615278418, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4615278418 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 4006605 (mod 8388608): B = 4615609042 (mod 9663676416), clock 30, endpoint 61680512 + 129140163 z. -/
def route1095 : Chain :=
  ⟨⟨4615609042, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4615609042 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 4006610 (mod 8388608): B = 4615614802 (mod 9663676416), clock 30, endpoint 185041766 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨4615614802, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4615614802 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 4006914 (mod 8388608): B = 4615965010 (mod 9663676416), clock 30, endpoint 185055806 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨4615965010, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4615965010 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 4006979 (mod 8388608): B = 4616039890 (mod 9663676416), clock 30, endpoint 555176423 + 1162261467 z. -/
def route1098 : Chain :=
  ⟨⟨4616039890, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4616039890 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 4007007 (mod 8388608): B = 4616072146 (mod 9663676416), clock 30, endpoint 555180302 + 1162261467 z. -/
def route1099 : Chain :=
  ⟨⟨4616072146, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4616072146 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 4007151 (mod 8388608): B = 4616238034 (mod 9663676416), clock 30, endpoint 61688918 + 129140163 z. -/
def route1100 : Chain :=
  ⟨⟨4616238034, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4616238034 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 4007175 (mod 8388608): B = 4616265682 (mod 9663676416), clock 30, endpoint 61689287 + 129140163 z. -/
def route1101 : Chain :=
  ⟨⟨4616265682, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4616265682 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 4007663 (mod 8388608): B = 4616827858 (mod 9663676416), clock 30, endpoint 555271193 + 1162261467 z. -/
def route1102 : Chain :=
  ⟨⟨4616827858, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4616827858 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 4008718 (mod 8388608): B = 4618043218 (mod 9663676416), clock 30, endpoint 20571014 + 43046721 z. -/
def route1103 : Chain :=
  ⟨⟨4618043218, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4618043218 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 4010235 (mod 8388608): B = 4619790802 (mod 9663676416), clock 30, endpoint 20578799 + 43046721 z. -/
def route1104 : Chain :=
  ⟨⟨4619790802, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4619790802 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 4010526 (mod 8388608): B = 4620126034 (mod 9663676416), clock 30, endpoint 555667868 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨4620126034, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4620126034 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 4010607 (mod 8388608): B = 4620219346 (mod 9663676416), clock 30, endpoint 185226365 + 387420489 z. -/
def route1106 : Chain :=
  ⟨⟨4620219346, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4620219346 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 4010836 (mod 8388608): B = 4620483154 (mod 9663676416), clock 30, endpoint 185236940 + 387420489 z. -/
def route1107 : Chain :=
  ⟨⟨4620483154, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4620483154 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 4010949 (mod 8388608): B = 4620613330 (mod 9663676416), clock 30, endpoint 185242160 + 387420489 z. -/
def route1108 : Chain :=
  ⟨⟨4620613330, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4620613330 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 4011013 (mod 8388608): B = 4620687058 (mod 9663676416), clock 30, endpoint 61748372 + 129140163 z. -/
def route1109 : Chain :=
  ⟨⟨4620687058, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4620687058 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 4011200 (mod 8388608): B = 4620902482 (mod 9663676416), clock 30, endpoint 555761252 + 1162261467 z. -/
def route1110 : Chain :=
  ⟨⟨4620902482, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4620902482 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 4011246 (mod 8388608): B = 4620955474 (mod 9663676416), clock 30, endpoint 185255876 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨4620955474, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4620955474 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 4011330 (mod 8388608): B = 4621052242 (mod 9663676416), clock 30, endpoint 185259755 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨4621052242, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4621052242 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 4011474 (mod 8388608): B = 4621218130 (mod 9663676416), clock 30, endpoint 185266406 + 387420489 z. -/
def route1113 : Chain :=
  ⟨⟨4621218130, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4621218130 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 4011575 (mod 8388608): B = 4621334482 (mod 9663676416), clock 30, endpoint 20585675 + 43046721 z. -/
def route1114 : Chain :=
  ⟨⟨4621334482, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4621334482 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 4012170 (mod 8388608): B = 4622019922 (mod 9663676416), clock 30, endpoint 555895649 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨4622019922, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4622019922 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 4012383 (mod 8388608): B = 4622265298 (mod 9663676416), clock 30, endpoint 555925160 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨4622265298, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4622265298 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 4012595 (mod 8388608): B = 4622509522 (mod 9663676416), clock 30, endpoint 555954536 + 1162261467 z. -/
def route1117 : Chain :=
  ⟨⟨4622509522, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4622509522 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 4012614 (mod 8388608): B = 4622531410 (mod 9663676416), clock 30, endpoint 185319056 + 387420489 z. -/
def route1118 : Chain :=
  ⟨⟨4622531410, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4622531410 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 4012649 (mod 8388608): B = 4622571730 (mod 9663676416), clock 30, endpoint 555962015 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨4622571730, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4622571730 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 4013215 (mod 8388608): B = 4623223762 (mod 9663676416), clock 30, endpoint 185346812 + 387420489 z. -/
def route1120 : Chain :=
  ⟨⟨4623223762, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4623223762 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 4014184 (mod 8388608): B = 4624340050 (mod 9663676416), clock 30, endpoint 556174694 + 1162261467 z. -/
def route1121 : Chain :=
  ⟨⟨4624340050, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4624340050 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 4014526 (mod 8388608): B = 4624734034 (mod 9663676416), clock 30, endpoint 556222079 + 1162261467 z. -/
def route1122 : Chain :=
  ⟨⟨4624734034, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4624734034 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 4014806 (mod 8388608): B = 4625056594 (mod 9663676416), clock 30, endpoint 61806764 + 129140163 z. -/
def route1123 : Chain :=
  ⟨⟨4625056594, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4625056594 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 4014995 (mod 8388608): B = 4625274322 (mod 9663676416), clock 30, endpoint 556287059 + 1162261467 z. -/
def route1124 : Chain :=
  ⟨⟨4625274322, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4625274322 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 4015208 (mod 8388608): B = 4625519698 (mod 9663676416), clock 30, endpoint 556316570 + 1162261467 z. -/
def route1125 : Chain :=
  ⟨⟨4625519698, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4625519698 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 4015238 (mod 8388608): B = 4625554258 (mod 9663676416), clock 30, endpoint 61813415 + 129140163 z. -/
def route1126 : Chain :=
  ⟨⟨4625554258, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4625554258 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 4015352 (mod 8388608): B = 4625685586 (mod 9663676416), clock 30, endpoint 61815170 + 129140163 z. -/
def route1127 : Chain :=
  ⟨⟨4625685586, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4625685586 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 4015461 (mod 8388608): B = 4625811154 (mod 9663676416), clock 30, endpoint 556351625 + 1162261467 z. -/
def route1128 : Chain :=
  ⟨⟨4625811154, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4625811154 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 4016516 (mod 8388608): B = 4627026514 (mod 9663676416), clock 30, endpoint 61833089 + 129140163 z. -/
def route1129 : Chain :=
  ⟨⟨4627026514, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4627026514 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 4016606 (mod 8388608): B = 4627130194 (mod 9663676416), clock 30, endpoint 61834475 + 129140163 z. -/
def route1130 : Chain :=
  ⟨⟨4627130194, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4627130194 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 4016805 (mod 8388608): B = 4627359442 (mod 9663676416), clock 30, endpoint 20612513 + 43046721 z. -/
def route1131 : Chain :=
  ⟨⟨4627359442, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4627359442 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 4016984 (mod 8388608): B = 4627565650 (mod 9663676416), clock 30, endpoint 185520881 + 387420489 z. -/
def route1132 : Chain :=
  ⟨⟨4627565650, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4627565650 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 4017509 (mod 8388608): B = 4628170450 (mod 9663676416), clock 30, endpoint 185545127 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨4628170450, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4628170450 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 4017542 (mod 8388608): B = 4628208466 (mod 9663676416), clock 30, endpoint 61848884 + 129140163 z. -/
def route1134 : Chain :=
  ⟨⟨4628208466, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4628208466 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 4017768 (mod 8388608): B = 4628468818 (mod 9663676416), clock 30, endpoint 1670013794 + 3486784401 z. -/
def route1135 : Chain :=
  ⟨⟨4628468818, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4628468818 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 4018271 (mod 8388608): B = 4629048274 (mod 9663676416), clock 30, endpoint 556740956 + 1162261467 z. -/
def route1136 : Chain :=
  ⟨⟨4629048274, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4629048274 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 4018535 (mod 8388608): B = 4629352402 (mod 9663676416), clock 30, endpoint 185592512 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨4629352402, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4629352402 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 4018537 (mod 8388608): B = 4629354706 (mod 9663676416), clock 30, endpoint 61864202 + 129140163 z. -/
def route1138 : Chain :=
  ⟨⟨4629354706, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4629354706 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 4018923 (mod 8388608): B = 4629799378 (mod 9663676416), clock 30, endpoint 185610431 + 387420489 z. -/
def route1139 : Chain :=
  ⟨⟨4629799378, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4629799378 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 4019206 (mod 8388608): B = 4630125394 (mod 9663676416), clock 30, endpoint 20624834 + 43046721 z. -/
def route1140 : Chain :=
  ⟨⟨4630125394, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630125394 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 4019265 (mod 8388608): B = 4630193362 (mod 9663676416), clock 30, endpoint 185626226 + 387420489 z. -/
def route1141 : Chain :=
  ⟨⟨4630193362, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630193362 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 4019660 (mod 8388608): B = 4630648402 (mod 9663676416), clock 30, endpoint 185644469 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨4630648402, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630648402 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 4019672 (mod 8388608): B = 4630662226 (mod 9663676416), clock 30, endpoint 556935068 + 1162261467 z. -/
def route1143 : Chain :=
  ⟨⟨4630662226, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630662226 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 4019759 (mod 8388608): B = 4630762450 (mod 9663676416), clock 30, endpoint 185649041 + 387420489 z. -/
def route1144 : Chain :=
  ⟨⟨4630762450, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630762450 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 4019763 (mod 8388608): B = 4630767058 (mod 9663676416), clock 30, endpoint 556947677 + 1162261467 z. -/
def route1145 : Chain :=
  ⟨⟨4630767058, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630767058 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 4019813 (mod 8388608): B = 4630824658 (mod 9663676416), clock 30, endpoint 556954604 + 1162261467 z. -/
def route1146 : Chain :=
  ⟨⟨4630824658, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4630824658 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 4019976 (mod 8388608): B = 4631012434 (mod 9663676416), clock 30, endpoint 556977188 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨4631012434, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4631012434 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 4020062 (mod 8388608): B = 4631111506 (mod 9663676416), clock 30, endpoint 185663036 + 387420489 z. -/
def route1148 : Chain :=
  ⟨⟨4631111506, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4631111506 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 4020131 (mod 8388608): B = 4631190994 (mod 9663676416), clock 30, endpoint 185666222 + 387420489 z. -/
def route1149 : Chain :=
  ⟨⟨4631190994, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4631190994 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 4020626 (mod 8388608): B = 4631761234 (mod 9663676416), clock 30, endpoint 1671201740 + 3486784401 z. -/
def route1150 : Chain :=
  ⟨⟨4631761234, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4631761234 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 4020653 (mod 8388608): B = 4631792338 (mod 9663676416), clock 30, endpoint 185690333 + 387420489 z. -/
def route1151 : Chain :=
  ⟨⟨4631792338, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4631792338 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 4020774 (mod 8388608): B = 4631931730 (mod 9663676416), clock 30, endpoint 557087753 + 1162261467 z. -/
def route1152 : Chain :=
  ⟨⟨4631931730, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4631931730 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 4020922 (mod 8388608): B = 4632102226 (mod 9663676416), clock 30, endpoint 185702753 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨4632102226, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4632102226 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 4020975 (mod 8388608): B = 4632163282 (mod 9663676416), clock 30, endpoint 185705201 + 387420489 z. -/
def route1154 : Chain :=
  ⟨⟨4632163282, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4632163282 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 4021378 (mod 8388608): B = 4632627538 (mod 9663676416), clock 30, endpoint 185723813 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨4632627538, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4632627538 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 4021454 (mod 8388608): B = 4632715090 (mod 9663676416), clock 30, endpoint 185727323 + 387420489 z. -/
def route1156 : Chain :=
  ⟨⟨4632715090, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4632715090 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 4021568 (mod 8388608): B = 4632846418 (mod 9663676416), clock 30, endpoint 185732588 + 387420489 z. -/
def route1157 : Chain :=
  ⟨⟨4632846418, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4632846418 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 4021651 (mod 8388608): B = 4632942034 (mod 9663676416), clock 30, endpoint 185736422 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨4632942034, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4632942034 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 4021714 (mod 8388608): B = 4633014610 (mod 9663676416), clock 30, endpoint 557217992 + 1162261467 z. -/
def route1159 : Chain :=
  ⟨⟨4633014610, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4633014610 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 4021790 (mod 8388608): B = 4633102162 (mod 9663676416), clock 30, endpoint 557228522 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨4633102162, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4633102162 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 4021935 (mod 8388608): B = 4633269202 (mod 9663676416), clock 30, endpoint 20638838 + 43046721 z. -/
def route1161 : Chain :=
  ⟨⟨4633269202, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4633269202 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 4022133 (mod 8388608): B = 4633497298 (mod 9663676416), clock 30, endpoint 61919561 + 129140163 z. -/
def route1162 : Chain :=
  ⟨⟨4633497298, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4633497298 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 4022547 (mod 8388608): B = 4633974226 (mod 9663676416), clock 30, endpoint 20641979 + 43046721 z. -/
def route1163 : Chain :=
  ⟨⟨4633974226, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4633974226 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 4022670 (mod 8388608): B = 4634115922 (mod 9663676416), clock 30, endpoint 185783483 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨4634115922, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4634115922 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 4022682 (mod 8388608): B = 4634129746 (mod 9663676416), clock 30, endpoint 5016168992 + 10460353203 z. -/
def route1165 : Chain :=
  ⟨⟨4634129746, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4634129746 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 4022741 (mod 8388608): B = 4634197714 (mod 9663676416), clock 30, endpoint 61928921 + 129140163 z. -/
def route1166 : Chain :=
  ⟨⟨4634197714, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4634197714 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 4022779 (mod 8388608): B = 4634241490 (mod 9663676416), clock 30, endpoint 61929506 + 129140163 z. -/
def route1167 : Chain :=
  ⟨⟨4634241490, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4634241490 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 4023639 (mod 8388608): B = 4635232210 (mod 9663676416), clock 30, endpoint 557484707 + 1162261467 z. -/
def route1168 : Chain :=
  ⟨⟨4635232210, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4635232210 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 4024566 (mod 8388608): B = 4636300114 (mod 9663676416), clock 30, endpoint 557613143 + 1162261467 z. -/
def route1169 : Chain :=
  ⟨⟨4636300114, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4636300114 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 4025235 (mod 8388608): B = 4637070802 (mod 9663676416), clock 30, endpoint 557705837 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨4637070802, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4637070802 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 4025287 (mod 8388608): B = 4637130706 (mod 9663676416), clock 30, endpoint 61968116 + 129140163 z. -/
def route1171 : Chain :=
  ⟨⟨4637130706, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4637130706 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 4025299 (mod 8388608): B = 4637144530 (mod 9663676416), clock 30, endpoint 185904902 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨4637144530, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4637144530 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 4025710 (mod 8388608): B = 4637618002 (mod 9663676416), clock 30, endpoint 185923883 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨4637618002, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4637618002 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 4026439 (mod 8388608): B = 4638457810 (mod 9663676416), clock 30, endpoint 185957552 + 387420489 z. -/
def route1174 : Chain :=
  ⟨⟨4638457810, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4638457810 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 4026751 (mod 8388608): B = 4638817234 (mod 9663676416), clock 30, endpoint 20663552 + 43046721 z. -/
def route1175 : Chain :=
  ⟨⟨4638817234, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4638817234 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 4027222 (mod 8388608): B = 4639359826 (mod 9663676416), clock 30, endpoint 557981138 + 1162261467 z. -/
def route1176 : Chain :=
  ⟨⟨4639359826, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4639359826 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 4027390 (mod 8388608): B = 4639553362 (mod 9663676416), clock 30, endpoint 186001472 + 387420489 z. -/
def route1177 : Chain :=
  ⟨⟨4639553362, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4639553362 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 4027432 (mod 8388608): B = 4639601746 (mod 9663676416), clock 30, endpoint 558010235 + 1162261467 z. -/
def route1178 : Chain :=
  ⟨⟨4639601746, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4639601746 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 4027771 (mod 8388608): B = 4639992274 (mod 9663676416), clock 30, endpoint 62006357 + 129140163 z. -/
def route1179 : Chain :=
  ⟨⟨4639992274, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4639992274 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 4027795 (mod 8388608): B = 4640019922 (mod 9663676416), clock 30, endpoint 62006726 + 129140163 z. -/
def route1180 : Chain :=
  ⟨⟨4640019922, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640019922 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 4028002 (mod 8388608): B = 4640258386 (mod 9663676416), clock 30, endpoint 558089210 + 1162261467 z. -/
def route1181 : Chain :=
  ⟨⟨4640258386, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640258386 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 4028438 (mod 8388608): B = 4640760658 (mod 9663676416), clock 30, endpoint 558149618 + 1162261467 z. -/
def route1182 : Chain :=
  ⟨⟨4640760658, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640760658 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 4028446 (mod 8388608): B = 4640769874 (mod 9663676416), clock 30, endpoint 186050243 + 387420489 z. -/
def route1183 : Chain :=
  ⟨⟨4640769874, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640769874 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 4028454 (mod 8388608): B = 4640779090 (mod 9663676416), clock 30, endpoint 186050612 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨4640779090, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640779090 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 4028469 (mod 8388608): B = 4640796370 (mod 9663676416), clock 30, endpoint 62017103 + 129140163 z. -/
def route1185 : Chain :=
  ⟨⟨4640796370, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640796370 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 4029823 (mod 8388608): B = 4642356178 (mod 9663676416), clock 30, endpoint 62037947 + 129140163 z. -/
def route1186 : Chain :=
  ⟨⟨4642356178, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4642356178 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 4030201 (mod 8388608): B = 4642791634 (mod 9663676416), clock 30, endpoint 186131297 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨4642791634, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4642791634 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 4030372 (mod 8388608): B = 4642988626 (mod 9663676416), clock 30, endpoint 62046398 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨4642988626, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4642988626 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 4030789 (mod 8388608): B = 4643469010 (mod 9663676416), clock 30, endpoint 6894758 + 14348907 z. -/
def route1189 : Chain :=
  ⟨⟨4643469010, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4643469010 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 4030926 (mod 8388608): B = 4643626834 (mod 9663676416), clock 30, endpoint 558494336 + 1162261467 z. -/
def route1190 : Chain :=
  ⟨⟨4643626834, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4643626834 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 4031270 (mod 8388608): B = 4644023122 (mod 9663676416), clock 30, endpoint 558542000 + 1162261467 z. -/
def route1191 : Chain :=
  ⟨⟨4644023122, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4644023122 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 4031397 (mod 8388608): B = 4644169426 (mod 9663676416), clock 30, endpoint 558559595 + 1162261467 z. -/
def route1192 : Chain :=
  ⟨⟨4644169426, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4644169426 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 4031800 (mod 8388608): B = 4644633682 (mod 9663676416), clock 30, endpoint 558615431 + 1162261467 z. -/
def route1193 : Chain :=
  ⟨⟨4644633682, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4644633682 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 4031838 (mod 8388608): B = 4644677458 (mod 9663676416), clock 30, endpoint 558620696 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨4644677458, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4644677458 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 4032650 (mod 8388608): B = 4645612882 (mod 9663676416), clock 30, endpoint 1676199602 + 3486784401 z. -/
def route1195 : Chain :=
  ⟨⟨4645612882, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4645612882 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 4033600 (mod 8388608): B = 4646707282 (mod 9663676416), clock 30, endpoint 1676594477 + 3486784401 z. -/
def route1196 : Chain :=
  ⟨⟨4646707282, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4646707282 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 4033849 (mod 8388608): B = 4646994130 (mod 9663676416), clock 30, endpoint 186299777 + 387420489 z. -/
def route1197 : Chain :=
  ⟨⟨4646994130, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4646994130 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 4034597 (mod 8388608): B = 4647855826 (mod 9663676416), clock 30, endpoint 62111441 + 129140163 z. -/
def route1198 : Chain :=
  ⟨⟨4647855826, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4647855826 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 4034610 (mod 8388608): B = 4647870802 (mod 9663676416), clock 30, endpoint 1677014288 + 3486784401 z. -/
def route1199 : Chain :=
  ⟨⟨4647870802, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4647870802 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 4034823 (mod 8388608): B = 4648116178 (mod 9663676416), clock 30, endpoint 186344759 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨4648116178, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4648116178 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 4035290 (mod 8388608): B = 4648654162 (mod 9663676416), clock 30, endpoint 5031890804 + 10460353203 z. -/
def route1201 : Chain :=
  ⟨⟨4648654162, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4648654162 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 4035507 (mod 8388608): B = 4648904146 (mod 9663676416), clock 30, endpoint 186376349 + 387420489 z. -/
def route1202 : Chain :=
  ⟨⟨4648904146, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4648904146 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 4035509 (mod 8388608): B = 4648906450 (mod 9663676416), clock 30, endpoint 62125481 + 129140163 z. -/
def route1203 : Chain :=
  ⟨⟨4648906450, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4648906450 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 4035591 (mod 8388608): B = 4649000914 (mod 9663676416), clock 30, endpoint 186380228 + 387420489 z. -/
def route1204 : Chain :=
  ⟨⟨4649000914, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649000914 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 4035633 (mod 8388608): B = 4649049298 (mod 9663676416), clock 30, endpoint 559146503 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨4649049298, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649049298 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 4035735 (mod 8388608): B = 4649166802 (mod 9663676416), clock 30, endpoint 186386879 + 387420489 z. -/
def route1206 : Chain :=
  ⟨⟨4649166802, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649166802 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 4035743 (mod 8388608): B = 4649176018 (mod 9663676416), clock 30, endpoint 186387248 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨4649176018, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649176018 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 4035825 (mod 8388608): B = 4649270482 (mod 9663676416), clock 30, endpoint 559173104 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨4649270482, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649270482 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 4035971 (mod 8388608): B = 4649438674 (mod 9663676416), clock 30, endpoint 186397778 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨4649438674, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649438674 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 4035998 (mod 8388608): B = 4649469778 (mod 9663676416), clock 30, endpoint 559197074 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨4649469778, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649469778 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 4036199 (mod 8388608): B = 4649701330 (mod 9663676416), clock 30, endpoint 186408308 + 387420489 z. -/
def route1211 : Chain :=
  ⟨⟨4649701330, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649701330 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 4036306 (mod 8388608): B = 4649824594 (mod 9663676416), clock 30, endpoint 1677719243 + 3486784401 z. -/
def route1212 : Chain :=
  ⟨⟨4649824594, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649824594 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 4036454 (mod 8388608): B = 4649995090 (mod 9663676416), clock 30, endpoint 559260254 + 1162261467 z. -/
def route1213 : Chain :=
  ⟨⟨4649995090, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649995090 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 4036485 (mod 8388608): B = 4650030802 (mod 9663676416), clock 30, endpoint 186421520 + 387420489 z. -/
def route1214 : Chain :=
  ⟨⟨4650030802, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4650030802 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 4036677 (mod 8388608): B = 4650251986 (mod 9663676416), clock 30, endpoint 62143463 + 129140163 z. -/
def route1215 : Chain :=
  ⟨⟨4650251986, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4650251986 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 4036952 (mod 8388608): B = 4650568786 (mod 9663676416), clock 30, endpoint 1677987758 + 3486784401 z. -/
def route1216 : Chain :=
  ⟨⟨4650568786, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4650568786 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 4037134 (mod 8388608): B = 4650778450 (mod 9663676416), clock 30, endpoint 186451490 + 387420489 z. -/
def route1217 : Chain :=
  ⟨⟨4650778450, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4650778450 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 4037323 (mod 8388608): B = 4650996178 (mod 9663676416), clock 30, endpoint 559380656 + 1162261467 z. -/
def route1218 : Chain :=
  ⟨⟨4650996178, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4650996178 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 4037774 (mod 8388608): B = 4651515730 (mod 9663676416), clock 30, endpoint 559443143 + 1162261467 z. -/
def route1219 : Chain :=
  ⟨⟨4651515730, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4651515730 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 4037785 (mod 8388608): B = 4651528402 (mod 9663676416), clock 30, endpoint 186481556 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨4651528402, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4651528402 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 4038099 (mod 8388608): B = 4651890130 (mod 9663676416), clock 30, endpoint 186496058 + 387420489 z. -/
def route1221 : Chain :=
  ⟨⟨4651890130, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4651890130 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 4039015 (mod 8388608): B = 4652945362 (mod 9663676416), clock 30, endpoint 559615088 + 1162261467 z. -/
def route1222 : Chain :=
  ⟨⟨4652945362, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4652945362 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 4039122 (mod 8388608): B = 4653068626 (mod 9663676416), clock 30, endpoint 5036669201 + 10460353203 z. -/
def route1223 : Chain :=
  ⟨⟨4653068626, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4653068626 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 4039663 (mod 8388608): B = 4653691858 (mod 9663676416), clock 30, endpoint 186568292 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨4653691858, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4653691858 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 4040027 (mod 8388608): B = 4654111186 (mod 9663676416), clock 30, endpoint 186585101 + 387420489 z. -/
def route1225 : Chain :=
  ⟨⟨4654111186, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4654111186 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 4040093 (mod 8388608): B = 4654187218 (mod 9663676416), clock 30, endpoint 62196050 + 129140163 z. -/
def route1226 : Chain :=
  ⟨⟨4654187218, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4654187218 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 4040845 (mod 8388608): B = 4655053522 (mod 9663676416), clock 30, endpoint 20735876 + 43046721 z. -/
def route1227 : Chain :=
  ⟨⟨4655053522, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4655053522 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 4040966 (mod 8388608): B = 4655192914 (mod 9663676416), clock 30, endpoint 20736497 + 43046721 z. -/
def route1228 : Chain :=
  ⟨⟨4655192914, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4655192914 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 4041086 (mod 8388608): B = 4655331154 (mod 9663676416), clock 30, endpoint 186634010 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨4655331154, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4655331154 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 4041535 (mod 8388608): B = 4655848402 (mod 9663676416), clock 30, endpoint 1679892716 + 3486784401 z. -/
def route1230 : Chain :=
  ⟨⟨4655848402, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4655848402 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 4041551 (mod 8388608): B = 4655866834 (mod 9663676416), clock 30, endpoint 62218496 + 129140163 z. -/
def route1231 : Chain :=
  ⟨⟨4655866834, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4655866834 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 4042190 (mod 8388608): B = 4656602962 (mod 9663676416), clock 30, endpoint 560054990 + 1162261467 z. -/
def route1232 : Chain :=
  ⟨⟨4656602962, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4656602962 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 4042356 (mod 8388608): B = 4656794194 (mod 9663676416), clock 30, endpoint 1680233969 + 3486784401 z. -/
def route1233 : Chain :=
  ⟨⟨4656794194, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4656794194 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 4042555 (mod 8388608): B = 4657023442 (mod 9663676416), clock 30, endpoint 20744651 + 43046721 z. -/
def route1234 : Chain :=
  ⟨⟨4657023442, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657023442 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 4042798 (mod 8388608): B = 4657303378 (mod 9663676416), clock 30, endpoint 560139230 + 1162261467 z. -/
def route1235 : Chain :=
  ⟨⟨4657303378, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657303378 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 4042802 (mod 8388608): B = 4657307986 (mod 9663676416), clock 30, endpoint 1680419351 + 3486784401 z. -/
def route1236 : Chain :=
  ⟨⟨4657307986, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657307986 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 4042994 (mod 8388608): B = 4657529170 (mod 9663676416), clock 30, endpoint 186722129 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨4657529170, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657529170 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 4043048 (mod 8388608): B = 4657591378 (mod 9663676416), clock 30, endpoint 560173868 + 1162261467 z. -/
def route1238 : Chain :=
  ⟨⟨4657591378, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657591378 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 4043062 (mod 8388608): B = 4657607506 (mod 9663676416), clock 30, endpoint 186725270 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨4657607506, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657607506 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 4043222 (mod 8388608): B = 4657791826 (mod 9663676416), clock 30, endpoint 186732659 + 387420489 z. -/
def route1240 : Chain :=
  ⟨⟨4657791826, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657791826 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 4043518 (mod 8388608): B = 4658132818 (mod 9663676416), clock 30, endpoint 186746330 + 387420489 z. -/
def route1241 : Chain :=
  ⟨⟨4658132818, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4658132818 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 4043530 (mod 8388608): B = 4658146642 (mod 9663676416), clock 30, endpoint 560240651 + 1162261467 z. -/
def route1242 : Chain :=
  ⟨⟨4658146642, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4658146642 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 4043603 (mod 8388608): B = 4658230738 (mod 9663676416), clock 30, endpoint 62250086 + 129140163 z. -/
def route1243 : Chain :=
  ⟨⟨4658230738, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4658230738 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 4043627 (mod 8388608): B = 4658258386 (mod 9663676416), clock 30, endpoint 62250455 + 129140163 z. -/
def route1244 : Chain :=
  ⟨⟨4658258386, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4658258386 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 4043678 (mod 8388608): B = 4658317138 (mod 9663676416), clock 30, endpoint 186753719 + 387420489 z. -/
def route1245 : Chain :=
  ⟨⟨4658317138, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4658317138 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 4043824 (mod 8388608): B = 4658485330 (mod 9663676416), clock 30, endpoint 62253488 + 129140163 z. -/
def route1246 : Chain :=
  ⟨⟨4658485330, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4658485330 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 4043830 (mod 8388608): B = 4658492242 (mod 9663676416), clock 30, endpoint 186760739 + 387420489 z. -/
def route1247 : Chain :=
  ⟨⟨4658492242, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4658492242 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 4044601 (mod 8388608): B = 4659380434 (mod 9663676416), clock 30, endpoint 560389043 + 1162261467 z. -/
def route1248 : Chain :=
  ⟨⟨4659380434, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4659380434 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 4044655 (mod 8388608): B = 4659442642 (mod 9663676416), clock 30, endpoint 560396522 + 1162261467 z. -/
def route1249 : Chain :=
  ⟨⟨4659442642, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4659442642 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 4044688 (mod 8388608): B = 4659480658 (mod 9663676416), clock 30, endpoint 560401094 + 1162261467 z. -/
def route1250 : Chain :=
  ⟨⟨4659480658, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4659480658 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 4044742 (mod 8388608): B = 4659542866 (mod 9663676416), clock 30, endpoint 186802859 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨4659542866, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4659542866 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 4044807 (mod 8388608): B = 4659617746 (mod 9663676416), clock 30, endpoint 560417582 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨4659617746, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4659617746 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 4044818 (mod 8388608): B = 4659630418 (mod 9663676416), clock 30, endpoint 186806369 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨4659630418, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4659630418 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 4044949 (mod 8388608): B = 4659781330 (mod 9663676416), clock 30, endpoint 20756936 + 43046721 z. -/
def route1254 : Chain :=
  ⟨⟨4659781330, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4659781330 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 4044995 (mod 8388608): B = 4659834322 (mod 9663676416), clock 30, endpoint 62271515 + 129140163 z. -/
def route1255 : Chain :=
  ⟨⟨4659834322, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4659834322 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 4045236 (mod 8388608): B = 4660111954 (mod 9663676416), clock 30, endpoint 186825674 + 387420489 z. -/
def route1256 : Chain :=
  ⟨⟨4660111954, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4660111954 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 4045415 (mod 8388608): B = 4660318162 (mod 9663676416), clock 30, endpoint 560501822 + 1162261467 z. -/
def route1257 : Chain :=
  ⟨⟨4660318162, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4660318162 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 4045907 (mod 8388608): B = 4660884946 (mod 9663676416), clock 30, endpoint 62285555 + 129140163 z. -/
def route1258 : Chain :=
  ⟨⟨4660884946, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4660884946 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 4046021 (mod 8388608): B = 4661016274 (mod 9663676416), clock 30, endpoint 62287310 + 129140163 z. -/
def route1259 : Chain :=
  ⟨⟨4661016274, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4661016274 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 4046193 (mod 8388608): B = 4661214418 (mod 9663676416), clock 30, endpoint 560609615 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨4661214418, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4661214418 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 4046224 (mod 8388608): B = 4661250130 (mod 9663676416), clock 30, endpoint 20763479 + 43046721 z. -/
def route1261 : Chain :=
  ⟨⟨4661250130, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4661250130 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 4046441 (mod 8388608): B = 4661500114 (mod 9663676416), clock 30, endpoint 560643977 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨4661500114, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4661500114 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 4046943 (mod 8388608): B = 4662078418 (mod 9663676416), clock 30, endpoint 5046421763 + 10460353203 z. -/
def route1263 : Chain :=
  ⟨⟨4662078418, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4662078418 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 4047386 (mod 8388608): B = 4662588754 (mod 9663676416), clock 30, endpoint 1682324723 + 3486784401 z. -/
def route1264 : Chain :=
  ⟨⟨4662588754, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4662588754 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 4047502 (mod 8388608): B = 4662722386 (mod 9663676416), clock 30, endpoint 560790980 + 1162261467 z. -/
def route1265 : Chain :=
  ⟨⟨4662722386, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4662722386 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 4047600 (mod 8388608): B = 4662835282 (mod 9663676416), clock 30, endpoint 62311619 + 129140163 z. -/
def route1266 : Chain :=
  ⟨⟨4662835282, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4662835282 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 4047703 (mod 8388608): B = 4662953938 (mod 9663676416), clock 30, endpoint 5047369463 + 10460353203 z. -/
def route1267 : Chain :=
  ⟨⟨4662953938, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4662953938 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 4047988 (mod 8388608): B = 4663282258 (mod 9663676416), clock 30, endpoint 1682574950 + 3486784401 z. -/
def route1268 : Chain :=
  ⟨⟨4663282258, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4663282258 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 4048026 (mod 8388608): B = 4663326034 (mod 9663676416), clock 30, endpoint 1682590745 + 3486784401 z. -/
def route1269 : Chain :=
  ⟨⟨4663326034, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4663326034 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 4048222 (mod 8388608): B = 4663551826 (mod 9663676416), clock 30, endpoint 1682672213 + 3486784401 z. -/
def route1270 : Chain :=
  ⟨⟨4663551826, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4663551826 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 4048306 (mod 8388608): B = 4663648594 (mod 9663676416), clock 30, endpoint 560902376 + 1162261467 z. -/
def route1271 : Chain :=
  ⟨⟨4663648594, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4663648594 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 4048489 (mod 8388608): B = 4663859410 (mod 9663676416), clock 30, endpoint 186975911 + 387420489 z. -/
def route1272 : Chain :=
  ⟨⟨4663859410, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4663859410 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 4048522 (mod 8388608): B = 4663897426 (mod 9663676416), clock 30, endpoint 62325812 + 129140163 z. -/
def route1273 : Chain :=
  ⟨⟨4663897426, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4663897426 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 4048858 (mod 8388608): B = 4664284498 (mod 9663676416), clock 30, endpoint 1682936570 + 3486784401 z. -/
def route1274 : Chain :=
  ⟨⟨4664284498, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4664284498 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 4049320 (mod 8388608): B = 4664816722 (mod 9663676416), clock 30, endpoint 62338097 + 129140163 z. -/
def route1275 : Chain :=
  ⟨⟨4664816722, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4664816722 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 4049667 (mod 8388608): B = 4665216466 (mod 9663676416), clock 30, endpoint 187030316 + 387420489 z. -/
def route1276 : Chain :=
  ⟨⟨4665216466, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4665216466 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 4049674 (mod 8388608): B = 4665224530 (mod 9663676416), clock 30, endpoint 187030640 + 387420489 z. -/
def route1277 : Chain :=
  ⟨⟨4665224530, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4665224530 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 4049971 (mod 8388608): B = 4665566674 (mod 9663676416), clock 30, endpoint 187044356 + 387420489 z. -/
def route1278 : Chain :=
  ⟨⟨4665566674, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4665566674 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 4050085 (mod 8388608): B = 4665698002 (mod 9663676416), clock 30, endpoint 187049621 + 387420489 z. -/
def route1279 : Chain :=
  ⟨⟨4665698002, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4665698002 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 4050590 (mod 8388608): B = 4666279762 (mod 9663676416), clock 30, endpoint 1683656489 + 3486784401 z. -/
def route1280 : Chain :=
  ⟨⟨4666279762, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666279762 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 4050603 (mod 8388608): B = 4666294738 (mod 9663676416), clock 30, endpoint 561220631 + 1162261467 z. -/
def route1281 : Chain :=
  ⟨⟨4666294738, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666294738 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 4050655 (mod 8388608): B = 4666354642 (mod 9663676416), clock 30, endpoint 187075946 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨4666354642, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666354642 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 4050718 (mod 8388608): B = 4666427218 (mod 9663676416), clock 30, endpoint 5051129078 + 10460353203 z. -/
def route1283 : Chain :=
  ⟨⟨4666427218, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666427218 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 4050853 (mod 8388608): B = 4666582738 (mod 9663676416), clock 30, endpoint 187085090 + 387420489 z. -/
def route1284 : Chain :=
  ⟨⟨4666582738, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666582738 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 4050999 (mod 8388608): B = 4666750930 (mod 9663676416), clock 30, endpoint 561275498 + 1162261467 z. -/
def route1285 : Chain :=
  ⟨⟨4666750930, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666750930 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 4051009 (mod 8388608): B = 4666762450 (mod 9663676416), clock 30, endpoint 561276884 + 1162261467 z. -/
def route1286 : Chain :=
  ⟨⟨4666762450, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666762450 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 4051423 (mod 8388608): B = 4667239378 (mod 9663676416), clock 30, endpoint 187111415 + 387420489 z. -/
def route1287 : Chain :=
  ⟨⟨4667239378, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4667239378 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 4051547 (mod 8388608): B = 4667382226 (mod 9663676416), clock 30, endpoint 20790794 + 43046721 z. -/
def route1288 : Chain :=
  ⟨⟨4667382226, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4667382226 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 4051567 (mod 8388608): B = 4667405266 (mod 9663676416), clock 30, endpoint 187118066 + 387420489 z. -/
def route1289 : Chain :=
  ⟨⟨4667405266, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4667405266 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 4052035 (mod 8388608): B = 4667944402 (mod 9663676416), clock 30, endpoint 561419039 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨4667944402, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4667944402 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 4052134 (mod 8388608): B = 4668058450 (mod 9663676416), clock 30, endpoint 561432755 + 1162261467 z. -/
def route1291 : Chain :=
  ⟨⟨4668058450, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4668058450 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 4052719 (mod 8388608): B = 4668732370 (mod 9663676416), clock 30, endpoint 561513809 + 1162261467 z. -/
def route1292 : Chain :=
  ⟨⟨4668732370, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4668732370 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 4052759 (mod 8388608): B = 4668778450 (mod 9663676416), clock 30, endpoint 187173119 + 387420489 z. -/
def route1293 : Chain :=
  ⟨⟨4668778450, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4668778450 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 4052947 (mod 8388608): B = 4668995026 (mod 9663676416), clock 30, endpoint 561545399 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨4668995026, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4668995026 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 4053202 (mod 8388608): B = 4669288786 (mod 9663676416), clock 30, endpoint 1684742186 + 3486784401 z. -/
def route1295 : Chain :=
  ⟨⟨4669288786, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4669288786 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 4054410 (mod 8388608): B = 4670680402 (mod 9663676416), clock 30, endpoint 187249367 + 387420489 z. -/
def route1296 : Chain :=
  ⟨⟨4670680402, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4670680402 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 4054638 (mod 8388608): B = 4670943058 (mod 9663676416), clock 30, endpoint 187259897 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨4670943058, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4670943058 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 4054853 (mod 8388608): B = 4671190738 (mod 9663676416), clock 30, endpoint 20807759 + 43046721 z. -/
def route1298 : Chain :=
  ⟨⟨4671190738, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4671190738 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 4054899 (mod 8388608): B = 4671243730 (mod 9663676416), clock 30, endpoint 62423984 + 129140163 z. -/
def route1299 : Chain :=
  ⟨⟨4671243730, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4671243730 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 4055263 (mod 8388608): B = 4671663058 (mod 9663676416), clock 30, endpoint 561866285 + 1162261467 z. -/
def route1300 : Chain :=
  ⟨⟨4671663058, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4671663058 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 4055431 (mod 8388608): B = 4671856594 (mod 9663676416), clock 30, endpoint 62432174 + 129140163 z. -/
def route1301 : Chain :=
  ⟨⟨4671856594, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4671856594 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 4055583 (mod 8388608): B = 4672031698 (mod 9663676416), clock 30, endpoint 62434514 + 129140163 z. -/
def route1302 : Chain :=
  ⟨⟨4672031698, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4672031698 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 4056037 (mod 8388608): B = 4672554706 (mod 9663676416), clock 30, endpoint 15173285168 + 31381059609 z. -/
def route1303 : Chain :=
  ⟨⟨4672554706, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4672554706 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 4056723 (mod 8388608): B = 4673344978 (mod 9663676416), clock 30, endpoint 62452064 + 129140163 z. -/
def route1304 : Chain :=
  ⟨⟨4673344978, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673344978 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 4056742 (mod 8388608): B = 4673366866 (mod 9663676416), clock 30, endpoint 187357070 + 387420489 z. -/
def route1305 : Chain :=
  ⟨⟨4673366866, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673366866 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 4056799 (mod 8388608): B = 4673432530 (mod 9663676416), clock 30, endpoint 62453234 + 129140163 z. -/
def route1306 : Chain :=
  ⟨⟨4673432530, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673432530 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 4056804 (mod 8388608): B = 4673438290 (mod 9663676416), clock 30, endpoint 187359932 + 387420489 z. -/
def route1307 : Chain :=
  ⟨⟨4673438290, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673438290 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 4056837 (mod 8388608): B = 4673476306 (mod 9663676416), clock 30, endpoint 62453819 + 129140163 z. -/
def route1308 : Chain :=
  ⟨⟨4673476306, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673476306 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 4057144 (mod 8388608): B = 4673829970 (mod 9663676416), clock 30, endpoint 1686380705 + 3486784401 z. -/
def route1309 : Chain :=
  ⟨⟨4673829970, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673829970 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 4057519 (mod 8388608): B = 4674261970 (mod 9663676416), clock 30, endpoint 1686536579 + 3486784401 z. -/
def route1310 : Chain :=
  ⟨⟨4674261970, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4674261970 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 4057701 (mod 8388608): B = 4674471634 (mod 9663676416), clock 30, endpoint 187401359 + 387420489 z. -/
def route1311 : Chain :=
  ⟨⟨4674471634, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4674471634 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 4057830 (mod 8388608): B = 4674620242 (mod 9663676416), clock 30, endpoint 187407317 + 387420489 z. -/
def route1312 : Chain :=
  ⟨⟨4674620242, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4674620242 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 4058494 (mod 8388608): B = 4675385170 (mod 9663676416), clock 30, endpoint 20826443 + 43046721 z. -/
def route1313 : Chain :=
  ⟨⟨4675385170, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675385170 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 4058526 (mod 8388608): B = 4675422034 (mod 9663676416), clock 30, endpoint 562318382 + 1162261467 z. -/
def route1314 : Chain :=
  ⟨⟨4675422034, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675422034 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 4058552 (mod 8388608): B = 4675451986 (mod 9663676416), clock 30, endpoint 187440662 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨4675451986, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675451986 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 4058742 (mod 8388608): B = 4675670866 (mod 9663676416), clock 30, endpoint 187449437 + 387420489 z. -/
def route1316 : Chain :=
  ⟨⟨4675670866, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675670866 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 4058751 (mod 8388608): B = 4675681234 (mod 9663676416), clock 30, endpoint 62483285 + 129140163 z. -/
def route1317 : Chain :=
  ⟨⟨4675681234, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675681234 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 4058978 (mod 8388608): B = 4675942738 (mod 9663676416), clock 30, endpoint 187460336 + 387420489 z. -/
def route1318 : Chain :=
  ⟨⟨4675942738, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675942738 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 4058982 (mod 8388608): B = 4675947346 (mod 9663676416), clock 30, endpoint 562381562 + 1162261467 z. -/
def route1319 : Chain :=
  ⟨⟨4675947346, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675947346 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 4059015 (mod 8388608): B = 4675985362 (mod 9663676416), clock 30, endpoint 187462046 + 387420489 z. -/
def route1320 : Chain :=
  ⟨⟨4675985362, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675985362 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 4059168 (mod 8388608): B = 4676161618 (mod 9663676416), clock 30, endpoint 187469111 + 387420489 z. -/
def route1321 : Chain :=
  ⟨⟨4676161618, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4676161618 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 4059457 (mod 8388608): B = 4676494546 (mod 9663676416), clock 30, endpoint 1687342124 + 3486784401 z. -/
def route1322 : Chain :=
  ⟨⟨4676494546, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4676494546 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 4060008 (mod 8388608): B = 4677129298 (mod 9663676416), clock 30, endpoint 562523717 + 1162261467 z. -/
def route1323 : Chain :=
  ⟨⟨4677129298, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4677129298 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 4060145 (mod 8388608): B = 4677287122 (mod 9663676416), clock 30, endpoint 562542698 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨4677287122, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4677287122 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 4060183 (mod 8388608): B = 4677330898 (mod 9663676416), clock 30, endpoint 562547963 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨4677330898, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4677330898 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 4060781 (mod 8388608): B = 4678019794 (mod 9663676416), clock 30, endpoint 20838179 + 43046721 z. -/
def route1326 : Chain :=
  ⟨⟨4678019794, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4678019794 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 4061022 (mod 8388608): B = 4678297426 (mod 9663676416), clock 30, endpoint 187554737 + 387420489 z. -/
def route1327 : Chain :=
  ⟨⟨4678297426, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4678297426 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 4061023 (mod 8388608): B = 4678298578 (mod 9663676416), clock 30, endpoint 1687993040 + 3486784401 z. -/
def route1328 : Chain :=
  ⟨⟨4678298578, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4678298578 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 4061487 (mod 8388608): B = 4678833106 (mod 9663676416), clock 30, endpoint 62525405 + 129140163 z. -/
def route1329 : Chain :=
  ⟨⟨4678833106, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4678833106 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 4061655 (mod 8388608): B = 4679026642 (mod 9663676416), clock 30, endpoint 562751912 + 1162261467 z. -/
def route1330 : Chain :=
  ⟨⟨4679026642, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4679026642 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 4062362 (mod 8388608): B = 4679841106 (mod 9663676416), clock 30, endpoint 562849868 + 1162261467 z. -/
def route1331 : Chain :=
  ⟨⟨4679841106, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4679841106 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 4062485 (mod 8388608): B = 4679982802 (mod 9663676416), clock 30, endpoint 562866914 + 1162261467 z. -/
def route1332 : Chain :=
  ⟨⟨4679982802, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4679982802 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 4062818 (mod 8388608): B = 4680366418 (mod 9663676416), clock 30, endpoint 562913048 + 1162261467 z. -/
def route1333 : Chain :=
  ⟨⟨4680366418, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4680366418 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 4063295 (mod 8388608): B = 4680915922 (mod 9663676416), clock 30, endpoint 187659713 + 387420489 z. -/
def route1334 : Chain :=
  ⟨⟨4680915922, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4680915922 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 4063390 (mod 8388608): B = 4681025362 (mod 9663676416), clock 30, endpoint 562992302 + 1162261467 z. -/
def route1335 : Chain :=
  ⟨⟨4681025362, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4681025362 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 4063464 (mod 8388608): B = 4681110610 (mod 9663676416), clock 30, endpoint 563002553 + 1162261467 z. -/
def route1336 : Chain :=
  ⟨⟨4681110610, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4681110610 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 4063518 (mod 8388608): B = 4681172818 (mod 9663676416), clock 30, endpoint 62556671 + 129140163 z. -/
def route1337 : Chain :=
  ⟨⟨4681172818, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4681172818 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 4063598 (mod 8388608): B = 4681264978 (mod 9663676416), clock 30, endpoint 1689063356 + 3486784401 z. -/
def route1338 : Chain :=
  ⟨⟨4681264978, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4681264978 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 4063670 (mod 8388608): B = 4681347922 (mod 9663676416), clock 30, endpoint 62559011 + 129140163 z. -/
def route1339 : Chain :=
  ⟨⟨4681347922, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4681347922 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 4064974 (mod 8388608): B = 4682850130 (mod 9663676416), clock 30, endpoint 563211767 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨4682850130, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4682850130 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 4065038 (mod 8388608): B = 4682923858 (mod 9663676416), clock 30, endpoint 62580071 + 129140163 z. -/
def route1341 : Chain :=
  ⟨⟨4682923858, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4682923858 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 4065336 (mod 8388608): B = 4683267154 (mod 9663676416), clock 30, endpoint 1689785768 + 3486784401 z. -/
def route1342 : Chain :=
  ⟨⟨4683267154, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4683267154 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 4066715 (mod 8388608): B = 4684855762 (mod 9663676416), clock 30, endpoint 187817663 + 387420489 z. -/
def route1343 : Chain :=
  ⟨⟨4684855762, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4684855762 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 4066727 (mod 8388608): B = 4684869586 (mod 9663676416), clock 30, endpoint 563454650 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨4684869586, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4684869586 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 4066913 (mod 8388608): B = 4685083858 (mod 9663676416), clock 30, endpoint 187826807 + 387420489 z. -/
def route1345 : Chain :=
  ⟨⟨4685083858, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685083858 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 4066923 (mod 8388608): B = 4685095378 (mod 9663676416), clock 30, endpoint 20869697 + 43046721 z. -/
def route1346 : Chain :=
  ⟨⟨4685095378, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685095378 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 4067141 (mod 8388608): B = 4685346514 (mod 9663676416), clock 30, endpoint 6956939 + 14348907 z. -/
def route1347 : Chain :=
  ⟨⟨4685346514, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685346514 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 4067223 (mod 8388608): B = 4685440978 (mod 9663676416), clock 30, endpoint 187841126 + 387420489 z. -/
def route1348 : Chain :=
  ⟨⟨4685440978, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685440978 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 4067358 (mod 8388608): B = 4685596498 (mod 9663676416), clock 30, endpoint 563542076 + 1162261467 z. -/
def route1349 : Chain :=
  ⟨⟨4685596498, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685596498 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 4067586 (mod 8388608): B = 4685859154 (mod 9663676416), clock 30, endpoint 563573666 + 1162261467 z. -/
def route1350 : Chain :=
  ⟨⟨4685859154, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685859154 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 4067662 (mod 8388608): B = 4685946706 (mod 9663676416), clock 30, endpoint 563584196 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨4685946706, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685946706 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 4067673 (mod 8388608): B = 4685959378 (mod 9663676416), clock 30, endpoint 187861907 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨4685959378, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4685959378 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 4067867 (mod 8388608): B = 4686182866 (mod 9663676416), clock 30, endpoint 563612600 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨4686182866, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4686182866 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 4067966 (mod 8388608): B = 4686296914 (mod 9663676416), clock 30, endpoint 563626316 + 1162261467 z. -/
def route1354 : Chain :=
  ⟨⟨4686296914, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4686296914 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 4068095 (mod 8388608): B = 4686445522 (mod 9663676416), clock 30, endpoint 563644190 + 1162261467 z. -/
def route1355 : Chain :=
  ⟨⟨4686445522, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4686445522 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 4068209 (mod 8388608): B = 4686576850 (mod 9663676416), clock 30, endpoint 1690979951 + 3486784401 z. -/
def route1356 : Chain :=
  ⟨⟨4686576850, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4686576850 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 4068357 (mod 8388608): B = 4686747346 (mod 9663676416), clock 30, endpoint 187893497 + 387420489 z. -/
def route1357 : Chain :=
  ⟨⟨4686747346, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4686747346 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 4068760 (mod 8388608): B = 4687211602 (mod 9663676416), clock 30, endpoint 187912109 + 387420489 z. -/
def route1358 : Chain :=
  ⟨⟨4687211602, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4687211602 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 4069111 (mod 8388608): B = 4687615954 (mod 9663676416), clock 30, endpoint 62642774 + 129140163 z. -/
def route1359 : Chain :=
  ⟨⟨4687615954, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4687615954 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 4069231 (mod 8388608): B = 4687754194 (mod 9663676416), clock 30, endpoint 187933862 + 387420489 z. -/
def route1360 : Chain :=
  ⟨⟨4687754194, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4687754194 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 4070479 (mod 8388608): B = 4689191890 (mod 9663676416), clock 30, endpoint 62663834 + 129140163 z. -/
def route1361 : Chain :=
  ⟨⟨4689191890, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4689191890 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 4071199 (mod 8388608): B = 4690021330 (mod 9663676416), clock 30, endpoint 188024753 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨4690021330, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4690021330 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 4071363 (mod 8388608): B = 4690210258 (mod 9663676416), clock 30, endpoint 564096980 + 1162261467 z. -/
def route1363 : Chain :=
  ⟨⟨4690210258, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4690210258 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 4071769 (mod 8388608): B = 4690677970 (mod 9663676416), clock 30, endpoint 188051078 + 387420489 z. -/
def route1364 : Chain :=
  ⟨⟨4690677970, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4690677970 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 4072287 (mod 8388608): B = 4691274706 (mod 9663676416), clock 30, endpoint 1692675002 + 3486784401 z. -/
def route1365 : Chain :=
  ⟨⟨4691274706, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4691274706 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 4072453 (mod 8388608): B = 4691465938 (mod 9663676416), clock 30, endpoint 188082668 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨4691465938, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4691465938 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 4072543 (mod 8388608): B = 4691569618 (mod 9663676416), clock 30, endpoint 1692781409 + 3486784401 z. -/
def route1367 : Chain :=
  ⟨⟨4691569618, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4691569618 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 4072783 (mod 8388608): B = 4691846098 (mod 9663676416), clock 30, endpoint 62699303 + 129140163 z. -/
def route1368 : Chain :=
  ⟨⟨4691846098, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4691846098 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 4073496 (mod 8388608): B = 4692667474 (mod 9663676416), clock 30, endpoint 564392510 + 1162261467 z. -/
def route1369 : Chain :=
  ⟨⟨4692667474, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4692667474 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 4073733 (mod 8388608): B = 4692940498 (mod 9663676416), clock 30, endpoint 62713928 + 129140163 z. -/
def route1370 : Chain :=
  ⟨⟨4692940498, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4692940498 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 4073877 (mod 8388608): B = 4693106386 (mod 9663676416), clock 30, endpoint 20905382 + 43046721 z. -/
def route1371 : Chain :=
  ⟨⟨4693106386, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4693106386 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 4073902 (mod 8388608): B = 4693135186 (mod 9663676416), clock 30, endpoint 564448763 + 1162261467 z. -/
def route1372 : Chain :=
  ⟨⟨4693135186, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4693135186 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 4073935 (mod 8388608): B = 4693173202 (mod 9663676416), clock 30, endpoint 188151113 + 387420489 z. -/
def route1373 : Chain :=
  ⟨⟨4693173202, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4693173202 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 4074240 (mod 8388608): B = 4693524562 (mod 9663676416), clock 30, endpoint 188165198 + 387420489 z. -/
def route1374 : Chain :=
  ⟨⟨4693524562, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4693524562 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 4074840 (mod 8388608): B = 4694215762 (mod 9663676416), clock 30, endpoint 188192909 + 387420489 z. -/
def route1375 : Chain :=
  ⟨⟨4694215762, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4694215762 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 4075152 (mod 8388608): B = 4694575186 (mod 9663676416), clock 30, endpoint 188207318 + 387420489 z. -/
def route1376 : Chain :=
  ⟨⟨4694575186, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4694575186 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 4075266 (mod 8388608): B = 4694706514 (mod 9663676416), clock 30, endpoint 188212583 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨4694706514, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4694706514 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 4075380 (mod 8388608): B = 4694837842 (mod 9663676416), clock 30, endpoint 188217848 + 387420489 z. -/
def route1378 : Chain :=
  ⟨⟨4694837842, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4694837842 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 4075840 (mod 8388608): B = 4695367762 (mod 9663676416), clock 30, endpoint 564717278 + 1162261467 z. -/
def route1379 : Chain :=
  ⟨⟨4695367762, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4695367762 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 4075923 (mod 8388608): B = 4695463378 (mod 9663676416), clock 30, endpoint 564728780 + 1162261467 z. -/
def route1380 : Chain :=
  ⟨⟨4695463378, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4695463378 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 4076390 (mod 8388608): B = 4696001362 (mod 9663676416), clock 30, endpoint 564793481 + 1162261467 z. -/
def route1381 : Chain :=
  ⟨⟨4696001362, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4696001362 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 4076418 (mod 8388608): B = 4696033618 (mod 9663676416), clock 30, endpoint 564797360 + 1162261467 z. -/
def route1382 : Chain :=
  ⟨⟨4696033618, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4696033618 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 4076613 (mod 8388608): B = 4696258258 (mod 9663676416), clock 30, endpoint 20919422 + 43046721 z. -/
def route1383 : Chain :=
  ⟨⟨4696258258, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4696258258 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 4076657 (mod 8388608): B = 4696308946 (mod 9663676416), clock 30, endpoint 188276825 + 387420489 z. -/
def route1384 : Chain :=
  ⟨⟨4696308946, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4696308946 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 4078954 (mod 8388608): B = 4698955090 (mod 9663676416), clock 30, endpoint 565148729 + 1162261467 z. -/
def route1385 : Chain :=
  ⟨⟨4698955090, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4698955090 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 4079918 (mod 8388608): B = 4700065618 (mod 9663676416), clock 30, endpoint 1695846881 + 3486784401 z. -/
def route1386 : Chain :=
  ⟨⟨4700065618, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4700065618 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 4080252 (mod 8388608): B = 4700450386 (mod 9663676416), clock 30, endpoint 188442857 + 387420489 z. -/
def route1387 : Chain :=
  ⟨⟨4700450386, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4700450386 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 4080475 (mod 8388608): B = 4700707282 (mod 9663676416), clock 30, endpoint 20939240 + 43046721 z. -/
def route1388 : Chain :=
  ⟨⟨4700707282, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4700707282 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 4080744 (mod 8388608): B = 4701017170 (mod 9663676416), clock 30, endpoint 1696190213 + 3486784401 z. -/
def route1389 : Chain :=
  ⟨⟨4701017170, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4701017170 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 4081552 (mod 8388608): B = 4701947986 (mod 9663676416), clock 30, endpoint 1696526066 + 3486784401 z. -/
def route1390 : Chain :=
  ⟨⟨4701947986, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4701947986 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 4081594 (mod 8388608): B = 4701996370 (mod 9663676416), clock 30, endpoint 565514507 + 1162261467 z. -/
def route1391 : Chain :=
  ⟨⟨4701996370, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4701996370 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 4081780 (mod 8388608): B = 4702210642 (mod 9663676416), clock 30, endpoint 1696620836 + 3486784401 z. -/
def route1392 : Chain :=
  ⟨⟨4702210642, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702210642 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 4082103 (mod 8388608): B = 4702582738 (mod 9663676416), clock 30, endpoint 565585031 + 1162261467 z. -/
def route1393 : Chain :=
  ⟨⟨4702582738, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702582738 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 4082131 (mod 8388608): B = 4702614994 (mod 9663676416), clock 30, endpoint 565588910 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨4702614994, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702614994 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 4082207 (mod 8388608): B = 4702702546 (mod 9663676416), clock 30, endpoint 62844383 + 129140163 z. -/
def route1395 : Chain :=
  ⟨⟨4702702546, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702702546 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 4082321 (mod 8388608): B = 4702833874 (mod 9663676416), clock 30, endpoint 62846138 + 129140163 z. -/
def route1396 : Chain :=
  ⟨⟨4702833874, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702833874 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 4082359 (mod 8388608): B = 4702877650 (mod 9663676416), clock 30, endpoint 565620500 + 1162261467 z. -/
def route1397 : Chain :=
  ⟨⟨4702877650, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702877650 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 4082694 (mod 8388608): B = 4703263570 (mod 9663676416), clock 30, endpoint 62851880 + 129140163 z. -/
def route1398 : Chain :=
  ⟨⟨4703263570, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4703263570 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 4083049 (mod 8388608): B = 4703672530 (mod 9663676416), clock 30, endpoint 188572034 + 387420489 z. -/
def route1399 : Chain :=
  ⟨⟨4703672530, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4703672530 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 4083429 (mod 8388608): B = 4704110290 (mod 9663676416), clock 30, endpoint 188589584 + 387420489 z. -/
def route1400 : Chain :=
  ⟨⟨4704110290, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4704110290 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 4083480 (mod 8388608): B = 4704169042 (mod 9663676416), clock 30, endpoint 1697327450 + 3486784401 z. -/
def route1401 : Chain :=
  ⟨⟨4704169042, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4704169042 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 4084371 (mod 8388608): B = 4705195474 (mod 9663676416), clock 30, endpoint 188633090 + 387420489 z. -/
def route1402 : Chain :=
  ⟨⟨4705195474, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4705195474 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 4084485 (mod 8388608): B = 4705326802 (mod 9663676416), clock 30, endpoint 188638355 + 387420489 z. -/
def route1403 : Chain :=
  ⟨⟨4705326802, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4705326802 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 4084630 (mod 8388608): B = 4705493842 (mod 9663676416), clock 30, endpoint 188645051 + 387420489 z. -/
def route1404 : Chain :=
  ⟨⟨4705493842, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4705493842 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 4084721 (mod 8388608): B = 4705598674 (mod 9663676416), clock 30, endpoint 188649254 + 387420489 z. -/
def route1405 : Chain :=
  ⟨⟨4705598674, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4705598674 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 4084839 (mod 8388608): B = 4705734610 (mod 9663676416), clock 30, endpoint 565964111 + 1162261467 z. -/
def route1406 : Chain :=
  ⟨⟨4705734610, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4705734610 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 4085063 (mod 8388608): B = 4705992658 (mod 9663676416), clock 30, endpoint 188665049 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨4705992658, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4705992658 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 4085464 (mod 8388608): B = 4706454610 (mod 9663676416), clock 30, endpoint 1698152114 + 3486784401 z. -/
def route1408 : Chain :=
  ⟨⟨4706454610, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4706454610 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 4085523 (mod 8388608): B = 4706522578 (mod 9663676416), clock 30, endpoint 566058881 + 1162261467 z. -/
def route1409 : Chain :=
  ⟨⟨4706522578, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4706522578 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 4086189 (mod 8388608): B = 4707289810 (mod 9663676416), clock 30, endpoint 20968562 + 43046721 z. -/
def route1410 : Chain :=
  ⟨⟨4707289810, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4707289810 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 4086511 (mod 8388608): B = 4707660754 (mod 9663676416), clock 30, endpoint 566195771 + 1162261467 z. -/
def route1411 : Chain :=
  ⟨⟨4707660754, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4707660754 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 4086623 (mod 8388608): B = 4707789778 (mod 9663676416), clock 30, endpoint 566211287 + 1162261467 z. -/
def route1412 : Chain :=
  ⟨⟨4707789778, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4707789778 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 4086693 (mod 8388608): B = 4707870418 (mod 9663676416), clock 30, endpoint 566220986 + 1162261467 z. -/
def route1413 : Chain :=
  ⟨⟨4707870418, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4707870418 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 4087416 (mod 8388608): B = 4708703314 (mod 9663676416), clock 30, endpoint 5096890433 + 10460353203 z. -/
def route1414 : Chain :=
  ⟨⟨4708703314, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4708703314 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 4087530 (mod 8388608): B = 4708834642 (mod 9663676416), clock 30, endpoint 5097032588 + 10460353203 z. -/
def route1415 : Chain :=
  ⟨⟨4708834642, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4708834642 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 4087601 (mod 8388608): B = 4708916434 (mod 9663676416), clock 30, endpoint 188782265 + 387420489 z. -/
def route1416 : Chain :=
  ⟨⟨4708916434, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4708916434 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 4087865 (mod 8388608): B = 4709220562 (mod 9663676416), clock 30, endpoint 188794457 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨4709220562, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4709220562 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 4088433 (mod 8388608): B = 4709874898 (mod 9663676416), clock 30, endpoint 1699386200 + 3486784401 z. -/
def route1418 : Chain :=
  ⟨⟨4709874898, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4709874898 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 4089183 (mod 8388608): B = 4710738898 (mod 9663676416), clock 30, endpoint 1699697945 + 3486784401 z. -/
def route1419 : Chain :=
  ⟨⟨4710738898, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4710738898 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 4089957 (mod 8388608): B = 4711630546 (mod 9663676416), clock 30, endpoint 566673221 + 1162261467 z. -/
def route1420 : Chain :=
  ⟨⟨4711630546, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4711630546 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 4090040 (mod 8388608): B = 4711726162 (mod 9663676416), clock 30, endpoint 5100162482 + 10460353203 z. -/
def route1421 : Chain :=
  ⟨⟨4711726162, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4711726162 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 4090186 (mod 8388608): B = 4711894354 (mod 9663676416), clock 30, endpoint 188901650 + 387420489 z. -/
def route1422 : Chain :=
  ⟨⟨4711894354, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4711894354 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 4090406 (mod 8388608): B = 4712147794 (mod 9663676416), clock 30, endpoint 188911811 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨4712147794, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4712147794 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 4090634 (mod 8388608): B = 4712410450 (mod 9663676416), clock 30, endpoint 188922341 + 387420489 z. -/
def route1424 : Chain :=
  ⟨⟨4712410450, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4712410450 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 4090832 (mod 8388608): B = 4712638546 (mod 9663676416), clock 30, endpoint 188931485 + 387420489 z. -/
def route1425 : Chain :=
  ⟨⟨4712638546, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4712638546 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 4090968 (mod 8388608): B = 4712795218 (mod 9663676416), clock 30, endpoint 566813297 + 1162261467 z. -/
def route1426 : Chain :=
  ⟨⟨4712795218, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4712795218 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 4091082 (mod 8388608): B = 4712926546 (mod 9663676416), clock 30, endpoint 566829092 + 1162261467 z. -/
def route1427 : Chain :=
  ⟨⟨4712926546, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4712926546 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 4091662 (mod 8388608): B = 4713594706 (mod 9663676416), clock 30, endpoint 62989940 + 129140163 z. -/
def route1428 : Chain :=
  ⟨⟨4713594706, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4713594706 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 4092759 (mod 8388608): B = 4714858450 (mod 9663676416), clock 30, endpoint 567061445 + 1162261467 z. -/
def route1429 : Chain :=
  ⟨⟨4714858450, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4714858450 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 4092998 (mod 8388608): B = 4715133778 (mod 9663676416), clock 30, endpoint 189031520 + 387420489 z. -/
def route1430 : Chain :=
  ⟨⟨4715133778, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4715133778 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 4093175 (mod 8388608): B = 4715337682 (mod 9663676416), clock 30, endpoint 63013232 + 129140163 z. -/
def route1431 : Chain :=
  ⟨⟨4715337682, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4715337682 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 4093472 (mod 8388608): B = 4715679826 (mod 9663676416), clock 30, endpoint 63017804 + 129140163 z. -/
def route1432 : Chain :=
  ⟨⟨4715679826, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4715679826 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 4094199 (mod 8388608): B = 4716517330 (mod 9663676416), clock 30, endpoint 1701782885 + 3486784401 z. -/
def route1433 : Chain :=
  ⟨⟨4716517330, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4716517330 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 4094503 (mod 8388608): B = 4716867538 (mod 9663676416), clock 30, endpoint 189101027 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨4716867538, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4716867538 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 4095068 (mod 8388608): B = 4717518418 (mod 9663676416), clock 30, endpoint 63042374 + 129140163 z. -/
def route1435 : Chain :=
  ⟨⟨4717518418, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4717518418 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 4095645 (mod 8388608): B = 4718183122 (mod 9663676416), clock 30, endpoint 63051257 + 129140163 z. -/
def route1436 : Chain :=
  ⟨⟨4718183122, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4718183122 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 4095826 (mod 8388608): B = 4718391634 (mod 9663676416), clock 30, endpoint 1702459154 + 3486784401 z. -/
def route1437 : Chain :=
  ⟨⟨4718391634, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4718391634 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 4096094 (mod 8388608): B = 4718700370 (mod 9663676416), clock 30, endpoint 63058169 + 129140163 z. -/
def route1438 : Chain :=
  ⟨⟨4718700370, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4718700370 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 4096745 (mod 8388608): B = 4719450322 (mod 9663676416), clock 30, endpoint 189204572 + 387420489 z. -/
def route1439 : Chain :=
  ⟨⟨4719450322, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4719450322 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 4097158 (mod 8388608): B = 4719926098 (mod 9663676416), clock 30, endpoint 63074549 + 129140163 z. -/
def route1440 : Chain :=
  ⟨⟨4719926098, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4719926098 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 4097521 (mod 8388608): B = 4720344274 (mod 9663676416), clock 30, endpoint 1703163692 + 3486784401 z. -/
def route1441 : Chain :=
  ⟨⟨4720344274, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4720344274 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 4098265 (mod 8388608): B = 4721201362 (mod 9663676416), clock 30, endpoint 189274772 + 387420489 z. -/
def route1442 : Chain :=
  ⟨⟨4721201362, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4721201362 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 4098701 (mod 8388608): B = 4721703634 (mod 9663676416), clock 30, endpoint 21032768 + 43046721 z. -/
def route1443 : Chain :=
  ⟨⟨4721703634, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4721703634 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 4098887 (mod 8388608): B = 4721917906 (mod 9663676416), clock 30, endpoint 189303500 + 387420489 z. -/
def route1444 : Chain :=
  ⟨⟨4721917906, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4721917906 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 4099164 (mod 8388608): B = 4722237010 (mod 9663676416), clock 30, endpoint 21035144 + 43046721 z. -/
def route1445 : Chain :=
  ⟨⟨4722237010, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4722237010 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 4099385 (mod 8388608): B = 4722491602 (mod 9663676416), clock 30, endpoint 21036278 + 43046721 z. -/
def route1446 : Chain :=
  ⟨⟨4722491602, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4722491602 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 4099519 (mod 8388608): B = 4722645970 (mod 9663676416), clock 30, endpoint 189332687 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨4722645970, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4722645970 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 4099593 (mod 8388608): B = 4722731218 (mod 9663676416), clock 30, endpoint 189336104 + 387420489 z. -/
def route1448 : Chain :=
  ⟨⟨4722731218, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4722731218 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 4099749 (mod 8388608): B = 4722910930 (mod 9663676416), clock 30, endpoint 63114437 + 129140163 z. -/
def route1449 : Chain :=
  ⟨⟨4722910930, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4722910930 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 4099863 (mod 8388608): B = 4723042258 (mod 9663676416), clock 30, endpoint 63116192 + 129140163 z. -/
def route1450 : Chain :=
  ⟨⟨4723042258, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4723042258 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 4099934 (mod 8388608): B = 4723124050 (mod 9663676416), clock 30, endpoint 568055558 + 1162261467 z. -/
def route1451 : Chain :=
  ⟨⟨4723124050, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4723124050 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 4100325 (mod 8388608): B = 4723574482 (mod 9663676416), clock 30, endpoint 189369911 + 387420489 z. -/
def route1452 : Chain :=
  ⟨⟨4723574482, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4723574482 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 4100842 (mod 8388608): B = 4724170066 (mod 9663676416), clock 30, endpoint 189393788 + 387420489 z. -/
def route1453 : Chain :=
  ⟨⟨4724170066, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4724170066 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 4101102 (mod 8388608): B = 4724469586 (mod 9663676416), clock 30, endpoint 568217387 + 1162261467 z. -/
def route1454 : Chain :=
  ⟨⟨4724469586, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4724469586 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 4101199 (mod 8388608): B = 4724581330 (mod 9663676416), clock 30, endpoint 189410276 + 387420489 z. -/
def route1455 : Chain :=
  ⟨⟨4724581330, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4724581330 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 4101483 (mod 8388608): B = 4724908498 (mod 9663676416), clock 30, endpoint 63141131 + 129140163 z. -/
def route1456 : Chain :=
  ⟨⟨4724908498, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4724908498 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 4101803 (mod 8388608): B = 4725277138 (mod 9663676416), clock 30, endpoint 568314512 + 1162261467 z. -/
def route1457 : Chain :=
  ⟨⟨4725277138, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4725277138 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 4102021 (mod 8388608): B = 4725528274 (mod 9663676416), clock 30, endpoint 21049805 + 43046721 z. -/
def route1458 : Chain :=
  ⟨⟨4725528274, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4725528274 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 4102139 (mod 8388608): B = 4725664210 (mod 9663676416), clock 30, endpoint 189453689 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨4725664210, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4725664210 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 4102298 (mod 8388608): B = 4725847378 (mod 9663676416), clock 30, endpoint 5115447857 + 10460353203 z. -/
def route1460 : Chain :=
  ⟨⟨4725847378, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4725847378 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 4102655 (mod 8388608): B = 4726258642 (mod 9663676416), clock 30, endpoint 568432559 + 1162261467 z. -/
def route1461 : Chain :=
  ⟨⟨4726258642, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4726258642 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 4102868 (mod 8388608): B = 4726504018 (mod 9663676416), clock 30, endpoint 5116158632 + 10460353203 z. -/
def route1462 : Chain :=
  ⟨⟨4726504018, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4726504018 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 4103027 (mod 8388608): B = 4726687186 (mod 9663676416), clock 30, endpoint 568484102 + 1162261467 z. -/
def route1463 : Chain :=
  ⟨⟨4726687186, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4726687186 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 4103145 (mod 8388608): B = 4726823122 (mod 9663676416), clock 30, endpoint 189500150 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨4726823122, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4726823122 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 4103191 (mod 8388608): B = 4726876114 (mod 9663676416), clock 30, endpoint 15349684214 + 31381059609 z. -/
def route1465 : Chain :=
  ⟨⟨4726876114, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4726876114 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 4104046 (mod 8388608): B = 4727861074 (mod 9663676416), clock 30, endpoint 5117627567 + 10460353203 z. -/
def route1466 : Chain :=
  ⟨⟨4727861074, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4727861074 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 4104333 (mod 8388608): B = 4728191698 (mod 9663676416), clock 30, endpoint 63185006 + 129140163 z. -/
def route1467 : Chain :=
  ⟨⟨4728191698, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4728191698 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 4104513 (mod 8388608): B = 4728399058 (mod 9663676416), clock 30, endpoint 189563330 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨4728399058, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4728399058 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 4105199 (mod 8388608): B = 4729189330 (mod 9663676416), clock 30, endpoint 21066113 + 43046721 z. -/
def route1469 : Chain :=
  ⟨⟨4729189330, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4729189330 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 4105409 (mod 8388608): B = 4729431250 (mod 9663676416), clock 30, endpoint 568814132 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨4729431250, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4729431250 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 4105599 (mod 8388608): B = 4729650130 (mod 9663676416), clock 30, endpoint 189613487 + 387420489 z. -/
def route1471 : Chain :=
  ⟨⟨4729650130, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4729650130 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 4105941 (mod 8388608): B = 4730044114 (mod 9663676416), clock 30, endpoint 189629282 + 387420489 z. -/
def route1472 : Chain :=
  ⟨⟨4730044114, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4730044114 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 4106440 (mod 8388608): B = 4730618962 (mod 9663676416), clock 30, endpoint 568956980 + 1162261467 z. -/
def route1473 : Chain :=
  ⟨⟨4730618962, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4730618962 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 4106561 (mod 8388608): B = 4730758354 (mod 9663676416), clock 30, endpoint 568973747 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨4730758354, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4730758354 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 4106694 (mod 8388608): B = 4730911570 (mod 9663676416), clock 30, endpoint 189664058 + 387420489 z. -/
def route1475 : Chain :=
  ⟨⟨4730911570, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4730911570 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 4106740 (mod 8388608): B = 4730964562 (mod 9663676416), clock 30, endpoint 189666182 + 387420489 z. -/
def route1476 : Chain :=
  ⟨⟨4730964562, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4730964562 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 4106841 (mod 8388608): B = 4731080914 (mod 9663676416), clock 30, endpoint 63223616 + 129140163 z. -/
def route1477 : Chain :=
  ⟨⟨4731080914, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4731080914 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 4107152 (mod 8388608): B = 4731439186 (mod 9663676416), clock 30, endpoint 63228404 + 129140163 z. -/
def route1478 : Chain :=
  ⟨⟨4731439186, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4731439186 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 4107390 (mod 8388608): B = 4731713362 (mod 9663676416), clock 30, endpoint 569088605 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨4731713362, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4731713362 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 4107652 (mod 8388608): B = 4732015186 (mod 9663676416), clock 30, endpoint 189708302 + 387420489 z. -/
def route1480 : Chain :=
  ⟨⟨4732015186, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4732015186 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 4107929 (mod 8388608): B = 4732334290 (mod 9663676416), clock 30, endpoint 569163287 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨4732334290, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4732334290 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 4108042 (mod 8388608): B = 4732464466 (mod 9663676416), clock 30, endpoint 21080702 + 43046721 z. -/
def route1482 : Chain :=
  ⟨⟨4732464466, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4732464466 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 4108176 (mod 8388608): B = 4732618834 (mod 9663676416), clock 30, endpoint 189732503 + 387420489 z. -/
def route1483 : Chain :=
  ⟨⟨4732618834, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4732618834 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 4108894 (mod 8388608): B = 4733445970 (mod 9663676416), clock 30, endpoint 1707890960 + 3486784401 z. -/
def route1484 : Chain :=
  ⟨⟨4733445970, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4733445970 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 4109518 (mod 8388608): B = 4734164818 (mod 9663676416), clock 30, endpoint 569383445 + 1162261467 z. -/
def route1485 : Chain :=
  ⟨⟨4734164818, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4734164818 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 4110058 (mod 8388608): B = 4734786898 (mod 9663676416), clock 30, endpoint 569458262 + 1162261467 z. -/
def route1486 : Chain :=
  ⟨⟨4734786898, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4734786898 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 4110415 (mod 8388608): B = 4735198162 (mod 9663676416), clock 30, endpoint 569507726 + 1162261467 z. -/
def route1487 : Chain :=
  ⟨⟨4735198162, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4735198162 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 4110542 (mod 8388608): B = 4735344466 (mod 9663676416), clock 30, endpoint 569525321 + 1162261467 z. -/
def route1488 : Chain :=
  ⟨⟨4735344466, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4735344466 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 4110772 (mod 8388608): B = 4735609426 (mod 9663676416), clock 30, endpoint 569557190 + 1162261467 z. -/
def route1489 : Chain :=
  ⟨⟨4735609426, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4735609426 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 4110846 (mod 8388608): B = 4735694674 (mod 9663676416), clock 30, endpoint 569567441 + 1162261467 z. -/
def route1490 : Chain :=
  ⟨⟨4735694674, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4735694674 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 4110867 (mod 8388608): B = 4735718866 (mod 9663676416), clock 30, endpoint 189856784 + 387420489 z. -/
def route1491 : Chain :=
  ⟨⟨4735718866, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4735718866 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 4110950 (mod 8388608): B = 4735814482 (mod 9663676416), clock 30, endpoint 189860618 + 387420489 z. -/
def route1492 : Chain :=
  ⟨⟨4735814482, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4735814482 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 4112254 (mod 8388608): B = 4737316690 (mod 9663676416), clock 30, endpoint 569762525 + 1162261467 z. -/
def route1493 : Chain :=
  ⟨⟨4737316690, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4737316690 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 4113040 (mod 8388608): B = 4738222162 (mod 9663676416), clock 30, endpoint 569871425 + 1162261467 z. -/
def route1494 : Chain :=
  ⟨⟨4738222162, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4738222162 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 4114027 (mod 8388608): B = 4739359186 (mod 9663676416), clock 30, endpoint 63334244 + 129140163 z. -/
def route1495 : Chain :=
  ⟨⟨4739359186, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4739359186 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 4114409 (mod 8388608): B = 4739799250 (mod 9663676416), clock 30, endpoint 190020368 + 387420489 z. -/
def route1496 : Chain :=
  ⟨⟨4739799250, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4739799250 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 4114419 (mod 8388608): B = 4739810770 (mod 9663676416), clock 30, endpoint 21113426 + 43046721 z. -/
def route1497 : Chain :=
  ⟨⟨4739810770, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4739810770 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 4114451 (mod 8388608): B = 4739847634 (mod 9663676416), clock 30, endpoint 570066923 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨4739847634, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4739847634 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 4114527 (mod 8388608): B = 4739935186 (mod 9663676416), clock 30, endpoint 570077453 + 1162261467 z. -/
def route1499 : Chain :=
  ⟨⟨4739935186, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4739935186 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 4114667 (mod 8388608): B = 4740096466 (mod 9663676416), clock 30, endpoint 190032284 + 387420489 z. -/
def route1500 : Chain :=
  ⟨⟨4740096466, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4740096466 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 4114751 (mod 8388608): B = 4740193234 (mod 9663676416), clock 30, endpoint 190036163 + 387420489 z. -/
def route1501 : Chain :=
  ⟨⟨4740193234, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4740193234 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 4114793 (mod 8388608): B = 4740241618 (mod 9663676416), clock 30, endpoint 570114308 + 1162261467 z. -/
def route1502 : Chain :=
  ⟨⟨4740241618, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4740241618 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 4115272 (mod 8388608): B = 4740793426 (mod 9663676416), clock 30, endpoint 570180674 + 1162261467 z. -/
def route1503 : Chain :=
  ⟨⟨4740793426, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4740793426 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 4115310 (mod 8388608): B = 4740837202 (mod 9663676416), clock 30, endpoint 570185939 + 1162261467 z. -/
def route1504 : Chain :=
  ⟨⟨4740837202, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4740837202 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 4115351 (mod 8388608): B = 4740884434 (mod 9663676416), clock 30, endpoint 190063874 + 387420489 z. -/
def route1505 : Chain :=
  ⟨⟨4740884434, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4740884434 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 4115587 (mod 8388608): B = 4741156306 (mod 9663676416), clock 30, endpoint 190074773 + 387420489 z. -/
def route1506 : Chain :=
  ⟨⟨4741156306, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741156306 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 4115891 (mod 8388608): B = 4741506514 (mod 9663676416), clock 30, endpoint 190088813 + 387420489 z. -/
def route1507 : Chain :=
  ⟨⟨4741506514, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741506514 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 4115898 (mod 8388608): B = 4741514578 (mod 9663676416), clock 30, endpoint 5132406665 + 10460353203 z. -/
def route1508 : Chain :=
  ⟨⟨4741514578, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741514578 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 4116047 (mod 8388608): B = 4741686226 (mod 9663676416), clock 30, endpoint 570288053 + 1162261467 z. -/
def route1509 : Chain :=
  ⟨⟨4741686226, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741686226 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 4116213 (mod 8388608): B = 4741877458 (mod 9663676416), clock 30, endpoint 21122633 + 43046721 z. -/
def route1510 : Chain :=
  ⟨⟨4741877458, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741877458 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 4116222 (mod 8388608): B = 4741887826 (mod 9663676416), clock 30, endpoint 570312299 + 1162261467 z. -/
def route1511 : Chain :=
  ⟨⟨4741887826, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741887826 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 4116309 (mod 8388608): B = 4741988050 (mod 9663676416), clock 30, endpoint 190108118 + 387420489 z. -/
def route1512 : Chain :=
  ⟨⟨4741988050, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741988050 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 4116674 (mod 8388608): B = 4742408530 (mod 9663676416), clock 30, endpoint 190124975 + 387420489 z. -/
def route1513 : Chain :=
  ⟨⟨4742408530, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4742408530 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 4116830 (mod 8388608): B = 4742588242 (mod 9663676416), clock 30, endpoint 570396539 + 1162261467 z. -/
def route1514 : Chain :=
  ⟨⟨4742588242, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4742588242 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 4117048 (mod 8388608): B = 4742839378 (mod 9663676416), clock 30, endpoint 570426743 + 1162261467 z. -/
def route1515 : Chain :=
  ⟨⟨4742839378, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4742839378 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 4117130 (mod 8388608): B = 4742933842 (mod 9663676416), clock 30, endpoint 190146035 + 387420489 z. -/
def route1516 : Chain :=
  ⟨⟨4742933842, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4742933842 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 4117677 (mod 8388608): B = 4743563986 (mod 9663676416), clock 30, endpoint 190171298 + 387420489 z. -/
def route1517 : Chain :=
  ⟨⟨4743563986, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4743563986 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 4117950 (mod 8388608): B = 4743878482 (mod 9663676416), clock 30, endpoint 570551717 + 1162261467 z. -/
def route1518 : Chain :=
  ⟨⟨4743878482, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4743878482 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 4118295 (mod 8388608): B = 4744275922 (mod 9663676416), clock 30, endpoint 21133316 + 43046721 z. -/
def route1519 : Chain :=
  ⟨⟨4744275922, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4744275922 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 4118358 (mod 8388608): B = 4744348498 (mod 9663676416), clock 30, endpoint 5135474216 + 10460353203 z. -/
def route1520 : Chain :=
  ⟨⟨4744348498, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4744348498 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 4118661 (mod 8388608): B = 4744697554 (mod 9663676416), clock 30, endpoint 570650228 + 1162261467 z. -/
def route1521 : Chain :=
  ⟨⟨4744697554, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4744697554 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 4118878 (mod 8388608): B = 4744947538 (mod 9663676416), clock 30, endpoint 190226765 + 387420489 z. -/
def route1522 : Chain :=
  ⟨⟨4744947538, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4744947538 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 4119047 (mod 8388608): B = 4745142226 (mod 9663676416), clock 30, endpoint 570703709 + 1162261467 z. -/
def route1523 : Chain :=
  ⟨⟨4745142226, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4745142226 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 4119807 (mod 8388608): B = 4746017746 (mod 9663676416), clock 30, endpoint 570809009 + 1162261467 z. -/
def route1524 : Chain :=
  ⟨⟨4746017746, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4746017746 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 4119823 (mod 8388608): B = 4746036178 (mod 9663676416), clock 30, endpoint 63423470 + 129140163 z. -/
def route1525 : Chain :=
  ⟨⟨4746036178, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4746036178 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 4120087 (mod 8388608): B = 4746340306 (mod 9663676416), clock 30, endpoint 1712543411 + 3486784401 z. -/
def route1526 : Chain :=
  ⟨⟨4746340306, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4746340306 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 4120799 (mod 8388608): B = 4747160530 (mod 9663676416), clock 30, endpoint 1712839358 + 3486784401 z. -/
def route1527 : Chain :=
  ⟨⟨4747160530, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4747160530 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 4121044 (mod 8388608): B = 4747442770 (mod 9663676416), clock 30, endpoint 190326800 + 387420489 z. -/
def route1528 : Chain :=
  ⟨⟨4747442770, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4747442770 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 4121046 (mod 8388608): B = 4747445074 (mod 9663676416), clock 30, endpoint 570980675 + 1162261467 z. -/
def route1529 : Chain :=
  ⟨⟨4747445074, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4747445074 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 4121958 (mod 8388608): B = 4748495698 (mod 9663676416), clock 30, endpoint 63456338 + 129140163 z. -/
def route1530 : Chain :=
  ⟨⟨4748495698, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4748495698 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 4122179 (mod 8388608): B = 4748750290 (mod 9663676416), clock 30, endpoint 63459740 + 129140163 z. -/
def route1531 : Chain :=
  ⟨⟨4748750290, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4748750290 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 4122278 (mod 8388608): B = 4748864338 (mod 9663676416), clock 30, endpoint 21153755 + 43046721 z. -/
def route1532 : Chain :=
  ⟨⟨4748864338, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4748864338 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 4122344 (mod 8388608): B = 4748940370 (mod 9663676416), clock 30, endpoint 190386839 + 387420489 z. -/
def route1533 : Chain :=
  ⟨⟨4748940370, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4748940370 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 4122728 (mod 8388608): B = 4749382738 (mod 9663676416), clock 30, endpoint 571213721 + 1162261467 z. -/
def route1534 : Chain :=
  ⟨⟨4749382738, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4749382738 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 4123154 (mod 8388608): B = 4749873490 (mod 9663676416), clock 30, endpoint 5141454689 + 10460353203 z. -/
def route1535 : Chain :=
  ⟨⟨4749873490, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4749873490 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 4123294 (mod 8388608): B = 4750034770 (mod 9663676416), clock 30, endpoint 190430714 + 387420489 z. -/
def route1536 : Chain :=
  ⟨⟨4750034770, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4750034770 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 4123891 (mod 8388608): B = 4750722514 (mod 9663676416), clock 30, endpoint 571374857 + 1162261467 z. -/
def route1537 : Chain :=
  ⟨⟨4750722514, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4750722514 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 4123967 (mod 8388608): B = 4750810066 (mod 9663676416), clock 30, endpoint 571385387 + 1162261467 z. -/
def route1538 : Chain :=
  ⟨⟨4750810066, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4750810066 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 4124506 (mod 8388608): B = 4751430994 (mod 9663676416), clock 30, endpoint 5143140593 + 10460353203 z. -/
def route1539 : Chain :=
  ⟨⟨4751430994, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4751430994 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 4124539 (mod 8388608): B = 4751469010 (mod 9663676416), clock 30, endpoint 7055120 + 14348907 z. -/
def route1540 : Chain :=
  ⟨⟨4751469010, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4751469010 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 4124696 (mod 8388608): B = 4751649874 (mod 9663676416), clock 30, endpoint 571486391 + 1162261467 z. -/
def route1541 : Chain :=
  ⟨⟨4751649874, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4751649874 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 4124814 (mod 8388608): B = 4751785810 (mod 9663676416), clock 30, endpoint 190500914 + 387420489 z. -/
def route1542 : Chain :=
  ⟨⟨4751785810, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4751785810 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 4124839 (mod 8388608): B = 4751814610 (mod 9663676416), clock 30, endpoint 63500690 + 129140163 z. -/
def route1543 : Chain :=
  ⟨⟨4751814610, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4751814610 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 4126086 (mod 8388608): B = 4753251154 (mod 9663676416), clock 30, endpoint 63519887 + 129140163 z. -/
def route1544 : Chain :=
  ⟨⟨4753251154, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4753251154 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 4126162 (mod 8388608): B = 4753338706 (mod 9663676416), clock 30, endpoint 63521057 + 129140163 z. -/
def route1545 : Chain :=
  ⟨⟨4753338706, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4753338706 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 4126167 (mod 8388608): B = 4753344466 (mod 9663676416), clock 30, endpoint 190563401 + 387420489 z. -/
def route1546 : Chain :=
  ⟨⟨4753344466, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4753344466 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 4126312 (mod 8388608): B = 4753511506 (mod 9663676416), clock 30, endpoint 15436177877 + 31381059609 z. -/
def route1547 : Chain :=
  ⟨⟨4753511506, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4753511506 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 4126559 (mod 8388608): B = 4753796050 (mod 9663676416), clock 30, endpoint 5145700628 + 10460353203 z. -/
def route1548 : Chain :=
  ⟨⟨4753796050, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4753796050 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 4126678 (mod 8388608): B = 4753933138 (mod 9663676416), clock 30, endpoint 571761002 + 1162261467 z. -/
def route1549 : Chain :=
  ⟨⟨4753933138, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4753933138 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 4127134 (mod 8388608): B = 4754458450 (mod 9663676416), clock 30, endpoint 571824182 + 1162261467 z. -/
def route1550 : Chain :=
  ⟨⟨4754458450, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4754458450 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 4127490 (mod 8388608): B = 4754868562 (mod 9663676416), clock 30, endpoint 1715620520 + 3486784401 z. -/
def route1551 : Chain :=
  ⟨⟨4754868562, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4754868562 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 4127898 (mod 8388608): B = 4755338578 (mod 9663676416), clock 30, endpoint 1715790107 + 3486784401 z. -/
def route1552 : Chain :=
  ⟨⟨4755338578, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4755338578 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 4127922 (mod 8388608): B = 4755366226 (mod 9663676416), clock 30, endpoint 571933361 + 1162261467 z. -/
def route1553 : Chain :=
  ⟨⟨4755366226, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4755366226 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 4127960 (mod 8388608): B = 4755410002 (mod 9663676416), clock 30, endpoint 571938626 + 1162261467 z. -/
def route1554 : Chain :=
  ⟨⟨4755410002, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4755410002 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 4128307 (mod 8388608): B = 4755809746 (mod 9663676416), clock 30, endpoint 5147880338 + 10460353203 z. -/
def route1555 : Chain :=
  ⟨⟨4755809746, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4755809746 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 4128354 (mod 8388608): B = 4755863890 (mod 9663676416), clock 30, endpoint 1715979647 + 3486784401 z. -/
def route1556 : Chain :=
  ⟨⟨4755863890, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4755863890 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 4128499 (mod 8388608): B = 4756030930 (mod 9663676416), clock 30, endpoint 190671104 + 387420489 z. -/
def route1557 : Chain :=
  ⟨⟨4756030930, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4756030930 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 4128934 (mod 8388608): B = 4756532050 (mod 9663676416), clock 30, endpoint 1716220730 + 3486784401 z. -/
def route1558 : Chain :=
  ⟨⟨4756532050, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4756532050 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 4129734 (mod 8388608): B = 4757453650 (mod 9663676416), clock 30, endpoint 63576047 + 129140163 z. -/
def route1559 : Chain :=
  ⟨⟨4757453650, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4757453650 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 4129815 (mod 8388608): B = 4757546962 (mod 9663676416), clock 30, endpoint 190731881 + 387420489 z. -/
def route1560 : Chain :=
  ⟨⟨4757546962, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4757546962 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 4130365 (mod 8388608): B = 4758180562 (mod 9663676416), clock 30, endpoint 21195254 + 43046721 z. -/
def route1561 : Chain :=
  ⟨⟨4758180562, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4758180562 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 4131183 (mod 8388608): B = 4759122898 (mod 9663676416), clock 30, endpoint 190795061 + 387420489 z. -/
def route1562 : Chain :=
  ⟨⟨4759122898, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4759122898 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 4131256 (mod 8388608): B = 4759206994 (mod 9663676416), clock 30, endpoint 572395295 + 1162261467 z. -/
def route1563 : Chain :=
  ⟨⟨4759206994, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4759206994 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 4132183 (mod 8388608): B = 4760274898 (mod 9663676416), clock 30, endpoint 572523734 + 1162261467 z. -/
def route1564 : Chain :=
  ⟨⟨4760274898, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4760274898 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 4132430 (mod 8388608): B = 4760559442 (mod 9663676416), clock 30, endpoint 190852652 + 387420489 z. -/
def route1565 : Chain :=
  ⟨⟨4760559442, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4760559442 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 4132468 (mod 8388608): B = 4760603218 (mod 9663676416), clock 30, endpoint 190854407 + 387420489 z. -/
def route1566 : Chain :=
  ⟨⟨4760603218, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4760603218 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 4132506 (mod 8388608): B = 4760646994 (mod 9663676416), clock 30, endpoint 190856162 + 387420489 z. -/
def route1567 : Chain :=
  ⟨⟨4760646994, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4760646994 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 4132603 (mod 8388608): B = 4760758738 (mod 9663676416), clock 30, endpoint 190860644 + 387420489 z. -/
def route1568 : Chain :=
  ⟨⟨4760758738, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4760758738 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 4132660 (mod 8388608): B = 4760824402 (mod 9663676416), clock 30, endpoint 63621092 + 129140163 z. -/
def route1569 : Chain :=
  ⟨⟨4760824402, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4760824402 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 4132759 (mod 8388608): B = 4760938450 (mod 9663676416), clock 30, endpoint 21207539 + 43046721 z. -/
def route1570 : Chain :=
  ⟨⟨4760938450, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4760938450 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 4132777 (mod 8388608): B = 4760959186 (mod 9663676416), clock 30, endpoint 190868678 + 387420489 z. -/
def route1571 : Chain :=
  ⟨⟨4760959186, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4760959186 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 4132825 (mod 8388608): B = 4761014482 (mod 9663676416), clock 30, endpoint 190870895 + 387420489 z. -/
def route1572 : Chain :=
  ⟨⟨4761014482, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4761014482 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 4133502 (mod 8388608): B = 4761794386 (mod 9663676416), clock 30, endpoint 1718119451 + 3486784401 z. -/
def route1573 : Chain :=
  ⟨⟨4761794386, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4761794386 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 4133971 (mod 8388608): B = 4762334674 (mod 9663676416), clock 30, endpoint 190923824 + 387420489 z. -/
def route1574 : Chain :=
  ⟨⟨4762334674, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4762334674 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 4134117 (mod 8388608): B = 4762502866 (mod 9663676416), clock 30, endpoint 190930565 + 387420489 z. -/
def route1575 : Chain :=
  ⟨⟨4762502866, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4762502866 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 4134319 (mod 8388608): B = 4762735570 (mod 9663676416), clock 30, endpoint 572819681 + 1162261467 z. -/
def route1576 : Chain :=
  ⟨⟨4762735570, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4762735570 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 4134819 (mod 8388608): B = 4763311570 (mod 9663676416), clock 30, endpoint 63654329 + 129140163 z. -/
def route1577 : Chain :=
  ⟨⟨4763311570, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4763311570 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 4134879 (mod 8388608): B = 4763380690 (mod 9663676416), clock 30, endpoint 572897270 + 1162261467 z. -/
def route1578 : Chain :=
  ⟨⟨4763380690, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4763380690 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 4135019 (mod 8388608): B = 4763541970 (mod 9663676416), clock 30, endpoint 190972223 + 387420489 z. -/
def route1579 : Chain :=
  ⟨⟨4763541970, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4763541970 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 4135162 (mod 8388608): B = 4763706706 (mod 9663676416), clock 30, endpoint 572936480 + 1162261467 z. -/
def route1580 : Chain :=
  ⟨⟨4763706706, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4763706706 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 4135710 (mod 8388608): B = 4764338002 (mod 9663676416), clock 30, endpoint 5157111665 + 10460353203 z. -/
def route1581 : Chain :=
  ⟨⟨4764338002, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4764338002 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 4136789 (mod 8388608): B = 4765581010 (mod 9663676416), clock 30, endpoint 573161906 + 1162261467 z. -/
def route1582 : Chain :=
  ⟨⟨4765581010, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4765581010 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 4136795 (mod 8388608): B = 4765587922 (mod 9663676416), clock 30, endpoint 63684749 + 129140163 z. -/
def route1583 : Chain :=
  ⟨⟨4765587922, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4765587922 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 4136938 (mod 8388608): B = 4765752658 (mod 9663676416), clock 30, endpoint 573182549 + 1162261467 z. -/
def route1584 : Chain :=
  ⟨⟨4765752658, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4765752658 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 4137218 (mod 8388608): B = 4766075218 (mod 9663676416), clock 30, endpoint 191073782 + 387420489 z. -/
def route1585 : Chain :=
  ⟨⟨4766075218, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4766075218 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 4137327 (mod 8388608): B = 4766200786 (mod 9663676416), clock 30, endpoint 63692939 + 129140163 z. -/
def route1586 : Chain :=
  ⟨⟨4766200786, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4766200786 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 4137367 (mod 8388608): B = 4766246866 (mod 9663676416), clock 30, endpoint 5159177894 + 10460353203 z. -/
def route1587 : Chain :=
  ⟨⟨4766246866, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4766246866 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 4137492 (mod 8388608): B = 4766390866 (mod 9663676416), clock 30, endpoint 191086436 + 387420489 z. -/
def route1588 : Chain :=
  ⟨⟨4766390866, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4766390866 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 4137728 (mod 8388608): B = 4766662738 (mod 9663676416), clock 30, endpoint 1719876017 + 3486784401 z. -/
def route1589 : Chain :=
  ⟨⟨4766662738, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4766662738 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 4137935 (mod 8388608): B = 4766901202 (mod 9663676416), clock 30, endpoint 63702299 + 129140163 z. -/
def route1590 : Chain :=
  ⟨⟨4766901202, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4766901202 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 4138142 (mod 8388608): B = 4767139666 (mod 9663676416), clock 30, endpoint 573349367 + 1162261467 z. -/
def route1591 : Chain :=
  ⟨⟨4767139666, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4767139666 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 4138244 (mod 8388608): B = 4767257170 (mod 9663676416), clock 30, endpoint 191121167 + 387420489 z. -/
def route1592 : Chain :=
  ⟨⟨4767257170, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4767257170 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 4138306 (mod 8388608): B = 4767328594 (mod 9663676416), clock 30, endpoint 573372089 + 1162261467 z. -/
def route1593 : Chain :=
  ⟨⟨4767328594, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4767328594 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 4138589 (mod 8388608): B = 4767654610 (mod 9663676416), clock 30, endpoint 63712367 + 129140163 z. -/
def route1594 : Chain :=
  ⟨⟨4767654610, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4767654610 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 4138936 (mod 8388608): B = 4768054354 (mod 9663676416), clock 30, endpoint 191153126 + 387420489 z. -/
def route1595 : Chain :=
  ⟨⟨4768054354, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4768054354 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 4139262 (mod 8388608): B = 4768429906 (mod 9663676416), clock 30, endpoint 573504545 + 1162261467 z. -/
def route1596 : Chain :=
  ⟨⟨4768429906, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4768429906 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 4139316 (mod 8388608): B = 4768492114 (mod 9663676416), clock 30, endpoint 191170676 + 387420489 z. -/
def route1597 : Chain :=
  ⟨⟨4768492114, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4768492114 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 4139344 (mod 8388608): B = 4768524370 (mod 9663676416), clock 30, endpoint 191171969 + 387420489 z. -/
def route1598 : Chain :=
  ⟨⟨4768524370, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4768524370 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 4139987 (mod 8388608): B = 4769265106 (mod 9663676416), clock 30, endpoint 63733889 + 129140163 z. -/
def route1599 : Chain :=
  ⟨⟨4769265106, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4769265106 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 4140642 (mod 8388608): B = 4770019666 (mod 9663676416), clock 30, endpoint 573695747 + 1162261467 z. -/
def route1600 : Chain :=
  ⟨⟨4770019666, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4770019666 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 4140863 (mod 8388608): B = 4770274258 (mod 9663676416), clock 30, endpoint 573726368 + 1162261467 z. -/
def route1601 : Chain :=
  ⟨⟨4770274258, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4770274258 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 4141978 (mod 8388608): B = 4771558738 (mod 9663676416), clock 30, endpoint 573880853 + 1162261467 z. -/
def route1602 : Chain :=
  ⟨⟨4771558738, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4771558738 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 4142146 (mod 8388608): B = 4771752274 (mod 9663676416), clock 30, endpoint 63767126 + 129140163 z. -/
def route1603 : Chain :=
  ⟨⟨4771752274, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4771752274 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 4142695 (mod 8388608): B = 4772384722 (mod 9663676416), clock 30, endpoint 5165821757 + 10460353203 z. -/
def route1604 : Chain :=
  ⟨⟨4772384722, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4772384722 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 4142747 (mod 8388608): B = 4772444626 (mod 9663676416), clock 30, endpoint 21258794 + 43046721 z. -/
def route1605 : Chain :=
  ⟨⟨4772444626, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4772444626 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 4142837 (mod 8388608): B = 4772548306 (mod 9663676416), clock 30, endpoint 63777764 + 129140163 z. -/
def route1606 : Chain :=
  ⟨⟨4772548306, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4772548306 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 4143237 (mod 8388608): B = 4773009106 (mod 9663676416), clock 30, endpoint 574055291 + 1162261467 z. -/
def route1607 : Chain :=
  ⟨⟨4773009106, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4773009106 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 4144160 (mod 8388608): B = 4774072402 (mod 9663676416), clock 30, endpoint 63798131 + 129140163 z. -/
def route1608 : Chain :=
  ⟨⟨4774072402, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4774072402 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 4144615 (mod 8388608): B = 4774596562 (mod 9663676416), clock 30, endpoint 21268379 + 43046721 z. -/
def route1609 : Chain :=
  ⟨⟨4774596562, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4774596562 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 4145001 (mod 8388608): B = 4775041234 (mod 9663676416), clock 30, endpoint 191433233 + 387420489 z. -/
def route1610 : Chain :=
  ⟨⟨4775041234, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4775041234 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 4145671 (mod 8388608): B = 4775813074 (mod 9663676416), clock 30, endpoint 574392527 + 1162261467 z. -/
def route1611 : Chain :=
  ⟨⟨4775813074, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4775813074 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 4145810 (mod 8388608): B = 4775973202 (mod 9663676416), clock 30, endpoint 1723235357 + 3486784401 z. -/
def route1612 : Chain :=
  ⟨⟨4775973202, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4775973202 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 4146331 (mod 8388608): B = 4776573394 (mod 9663676416), clock 30, endpoint 191494658 + 387420489 z. -/
def route1613 : Chain :=
  ⟨⟨4776573394, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4776573394 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 4146447 (mod 8388608): B = 4776707026 (mod 9663676416), clock 30, endpoint 63833339 + 129140163 z. -/
def route1614 : Chain :=
  ⟨⟨4776707026, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4776707026 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 4146643 (mod 8388608): B = 4776932818 (mod 9663676416), clock 30, endpoint 191509067 + 387420489 z. -/
def route1615 : Chain :=
  ⟨⟨4776932818, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4776932818 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 4146719 (mod 8388608): B = 4777020370 (mod 9663676416), clock 30, endpoint 191512577 + 387420489 z. -/
def route1616 : Chain :=
  ⟨⟨4777020370, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4777020370 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 4146735 (mod 8388608): B = 4777038802 (mod 9663676416), clock 30, endpoint 574539947 + 1162261467 z. -/
def route1617 : Chain :=
  ⟨⟨4777038802, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4777038802 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 4146898 (mod 8388608): B = 4777226578 (mod 9663676416), clock 30, endpoint 574562531 + 1162261467 z. -/
def route1618 : Chain :=
  ⟨⟨4777226578, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4777226578 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 4147327 (mod 8388608): B = 4777720786 (mod 9663676416), clock 30, endpoint 191540657 + 387420489 z. -/
def route1619 : Chain :=
  ⟨⟨4777720786, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4777720786 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 4147667 (mod 8388608): B = 4778112466 (mod 9663676416), clock 30, endpoint 1724007233 + 3486784401 z. -/
def route1620 : Chain :=
  ⟨⟨4778112466, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4778112466 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 4147711 (mod 8388608): B = 4778163154 (mod 9663676416), clock 30, endpoint 574675175 + 1162261467 z. -/
def route1621 : Chain :=
  ⟨⟨4778163154, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4778163154 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 4147719 (mod 8388608): B = 4778172370 (mod 9663676416), clock 30, endpoint 5172086540 + 10460353203 z. -/
def route1622 : Chain :=
  ⟨⟨4778172370, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4778172370 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 4148163 (mod 8388608): B = 4778683858 (mod 9663676416), clock 30, endpoint 191579267 + 387420489 z. -/
def route1623 : Chain :=
  ⟨⟨4778683858, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4778683858 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 4148270 (mod 8388608): B = 4778807122 (mod 9663676416), clock 30, endpoint 1724257874 + 3486784401 z. -/
def route1624 : Chain :=
  ⟨⟨4778807122, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4778807122 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 4148718 (mod 8388608): B = 4779323218 (mod 9663676416), clock 30, endpoint 191604899 + 387420489 z. -/
def route1625 : Chain :=
  ⟨⟨4779323218, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4779323218 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 4148819 (mod 8388608): B = 4779439570 (mod 9663676416), clock 30, endpoint 21289952 + 43046721 z. -/
def route1626 : Chain :=
  ⟨⟨4779439570, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4779439570 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 4148851 (mod 8388608): B = 4779476434 (mod 9663676416), clock 30, endpoint 574833125 + 1162261467 z. -/
def route1627 : Chain :=
  ⟨⟨4779476434, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4779476434 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 4149250 (mod 8388608): B = 4779936082 (mod 9663676416), clock 30, endpoint 191629469 + 387420489 z. -/
def route1628 : Chain :=
  ⟨⟨4779936082, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4779936082 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 4149639 (mod 8388608): B = 4780384210 (mod 9663676416), clock 30, endpoint 63882479 + 129140163 z. -/
def route1629 : Chain :=
  ⟨⟨4780384210, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4780384210 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 4149927 (mod 8388608): B = 4780715986 (mod 9663676416), clock 30, endpoint 15524519555 + 31381059609 z. -/
def route1630 : Chain :=
  ⟨⟨4780715986, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4780715986 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 4150181 (mod 8388608): B = 4781008594 (mod 9663676416), clock 30, endpoint 575017400 + 1162261467 z. -/
def route1631 : Chain :=
  ⟨⟨4781008594, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4781008594 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 4150423 (mod 8388608): B = 4781287378 (mod 9663676416), clock 30, endpoint 63894548 + 129140163 z. -/
def route1632 : Chain :=
  ⟨⟨4781287378, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4781287378 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 4150569 (mod 8388608): B = 4781455570 (mod 9663676416), clock 30, endpoint 575071157 + 1162261467 z. -/
def route1633 : Chain :=
  ⟨⟨4781455570, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4781455570 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 4151349 (mod 8388608): B = 4782354130 (mod 9663676416), clock 30, endpoint 63908804 + 129140163 z. -/
def route1634 : Chain :=
  ⟨⟨4782354130, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4782354130 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 4151409 (mod 8388608): B = 4782423250 (mod 9663676416), clock 30, endpoint 1725562622 + 3486784401 z. -/
def route1635 : Chain :=
  ⟨⟨4782423250, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4782423250 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 4151751 (mod 8388608): B = 4782817234 (mod 9663676416), clock 30, endpoint 1725704777 + 3486784401 z. -/
def route1636 : Chain :=
  ⟨⟨4782817234, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4782817234 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 4152005 (mod 8388608): B = 4783109842 (mod 9663676416), clock 30, endpoint 5177431082 + 10460353203 z. -/
def route1637 : Chain :=
  ⟨⟨4783109842, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4783109842 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 4152069 (mod 8388608): B = 4783183570 (mod 9663676416), clock 30, endpoint 191759663 + 387420489 z. -/
def route1638 : Chain :=
  ⟨⟨4783183570, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4783183570 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 4152159 (mod 8388608): B = 4783287250 (mod 9663676416), clock 30, endpoint 1725874364 + 3486784401 z. -/
def route1639 : Chain :=
  ⟨⟨4783287250, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4783287250 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 4152404 (mod 8388608): B = 4783569490 (mod 9663676416), clock 30, endpoint 191775134 + 387420489 z. -/
def route1640 : Chain :=
  ⟨⟨4783569490, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4783569490 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 4152974 (mod 8388608): B = 4784226130 (mod 9663676416), clock 30, endpoint 191801459 + 387420489 z. -/
def route1641 : Chain :=
  ⟨⟨4784226130, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4784226130 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 4153102 (mod 8388608): B = 4784373586 (mod 9663676416), clock 30, endpoint 191807372 + 387420489 z. -/
def route1642 : Chain :=
  ⟨⟨4784373586, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4784373586 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 4153910 (mod 8388608): B = 4785304402 (mod 9663676416), clock 30, endpoint 575534060 + 1162261467 z. -/
def route1643 : Chain :=
  ⟨⟨4785304402, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4785304402 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 4154007 (mod 8388608): B = 4785416146 (mod 9663676416), clock 30, endpoint 191849168 + 387420489 z. -/
def route1644 : Chain :=
  ⟨⟨4785416146, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4785416146 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 4154562 (mod 8388608): B = 4786055506 (mod 9663676416), clock 30, endpoint 575624396 + 1162261467 z. -/
def route1645 : Chain :=
  ⟨⟨4786055506, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4786055506 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 4154747 (mod 8388608): B = 4786268626 (mod 9663676416), clock 30, endpoint 21320372 + 43046721 z. -/
def route1646 : Chain :=
  ⟨⟨4786268626, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4786268626 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 4154866 (mod 8388608): B = 4786405714 (mod 9663676416), clock 30, endpoint 575666516 + 1162261467 z. -/
def route1647 : Chain :=
  ⟨⟨4786405714, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4786405714 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 4154970 (mod 8388608): B = 4786525522 (mod 9663676416), clock 30, endpoint 5181128327 + 10460353203 z. -/
def route1648 : Chain :=
  ⟨⟨4786525522, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4786525522 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 4154996 (mod 8388608): B = 4786555474 (mod 9663676416), clock 30, endpoint 191894843 + 387420489 z. -/
def route1649 : Chain :=
  ⟨⟨4786555474, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4786555474 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 4155102 (mod 8388608): B = 4786677586 (mod 9663676416), clock 30, endpoint 191899739 + 387420489 z. -/
def route1650 : Chain :=
  ⟨⟨4786677586, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4786677586 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 4155224 (mod 8388608): B = 4786818130 (mod 9663676416), clock 30, endpoint 191905373 + 387420489 z. -/
def route1651 : Chain :=
  ⟨⟨4786818130, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4786818130 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 4156163 (mod 8388608): B = 4787899858 (mod 9663676416), clock 30, endpoint 575846219 + 1162261467 z. -/
def route1652 : Chain :=
  ⟨⟨4787899858, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4787899858 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 4156273 (mod 8388608): B = 4788026578 (mod 9663676416), clock 30, endpoint 191953820 + 387420489 z. -/
def route1653 : Chain :=
  ⟨⟨4788026578, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4788026578 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 4156775 (mod 8388608): B = 4788604882 (mod 9663676416), clock 30, endpoint 1727793038 + 3486784401 z. -/
def route1654 : Chain :=
  ⟨⟨4788604882, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4788604882 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 4156799 (mod 8388608): B = 4788632530 (mod 9663676416), clock 30, endpoint 21330902 + 43046721 z. -/
def route1655 : Chain :=
  ⟨⟨4788632530, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4788632530 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 4156804 (mod 8388608): B = 4788638290 (mod 9663676416), clock 30, endpoint 575935031 + 1162261467 z. -/
def route1656 : Chain :=
  ⟨⟨4788638290, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4788638290 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 4157177 (mod 8388608): B = 4789067986 (mod 9663676416), clock 30, endpoint 63998525 + 129140163 z. -/
def route1657 : Chain :=
  ⟨⟨4789067986, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4789067986 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 4158418 (mod 8388608): B = 4790497618 (mod 9663676416), clock 30, endpoint 576158654 + 1162261467 z. -/
def route1658 : Chain :=
  ⟨⟨4790497618, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4790497618 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 4158515 (mod 8388608): B = 4790609362 (mod 9663676416), clock 30, endpoint 192057365 + 387420489 z. -/
def route1659 : Chain :=
  ⟨⟨4790609362, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4790609362 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 4159102 (mod 8388608): B = 4791285586 (mod 9663676416), clock 30, endpoint 576253424 + 1162261467 z. -/
def route1660 : Chain :=
  ⟨⟨4791285586, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4791285586 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 4159534 (mod 8388608): B = 4791783250 (mod 9663676416), clock 30, endpoint 1728939836 + 3486784401 z. -/
def route1661 : Chain :=
  ⟨⟨4791783250, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4791783250 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 4159557 (mod 8388608): B = 4791809746 (mod 9663676416), clock 30, endpoint 64035164 + 129140163 z. -/
def route1662 : Chain :=
  ⟨⟨4791809746, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4791809746 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 4159906 (mod 8388608): B = 4792211794 (mod 9663676416), clock 30, endpoint 192121607 + 387420489 z. -/
def route1663 : Chain :=
  ⟨⟨4792211794, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4792211794 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 4160550 (mod 8388608): B = 4792953682 (mod 9663676416), clock 30, endpoint 1729362143 + 3486784401 z. -/
def route1664 : Chain :=
  ⟨⟨4792953682, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4792953682 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 4160833 (mod 8388608): B = 4793279698 (mod 9663676416), clock 30, endpoint 192164420 + 387420489 z. -/
def route1665 : Chain :=
  ⟨⟨4793279698, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4793279698 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 4161365 (mod 8388608): B = 4793892562 (mod 9663676416), clock 30, endpoint 192188990 + 387420489 z. -/
def route1666 : Chain :=
  ⟨⟨4793892562, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4793892562 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 4161854 (mod 8388608): B = 4794455890 (mod 9663676416), clock 30, endpoint 64070525 + 129140163 z. -/
def route1667 : Chain :=
  ⟨⟨4794455890, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4794455890 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 4163141 (mod 8388608): B = 4795938514 (mod 9663676416), clock 30, endpoint 192271016 + 387420489 z. -/
def route1668 : Chain :=
  ⟨⟨4795938514, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795938514 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 4163186 (mod 8388608): B = 4795990354 (mod 9663676416), clock 30, endpoint 576819272 + 1162261467 z. -/
def route1669 : Chain :=
  ⟨⟨4795990354, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795990354 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 4163224 (mod 8388608): B = 4796034130 (mod 9663676416), clock 30, endpoint 576824537 + 1162261467 z. -/
def route1670 : Chain :=
  ⟨⟨4796034130, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4796034130 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 4163409 (mod 8388608): B = 4796247250 (mod 9663676416), clock 30, endpoint 576850169 + 1162261467 z. -/
def route1671 : Chain :=
  ⟨⟨4796247250, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4796247250 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 4163417 (mod 8388608): B = 4796256466 (mod 9663676416), clock 30, endpoint 192283760 + 387420489 z. -/
def route1672 : Chain :=
  ⟨⟨4796256466, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4796256466 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 4163551 (mod 8388608): B = 4796410834 (mod 9663676416), clock 30, endpoint 5191828589 + 10460353203 z. -/
def route1673 : Chain :=
  ⟨⟨4796410834, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4796410834 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 4163919 (mod 8388608): B = 4796834770 (mod 9663676416), clock 30, endpoint 192306944 + 387420489 z. -/
def route1674 : Chain :=
  ⟨⟨4796834770, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4796834770 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 4163947 (mod 8388608): B = 4796867026 (mod 9663676416), clock 30, endpoint 192308237 + 387420489 z. -/
def route1675 : Chain :=
  ⟨⟨4796867026, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4796867026 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 4164423 (mod 8388608): B = 4797415378 (mod 9663676416), clock 30, endpoint 21370025 + 43046721 z. -/
def route1676 : Chain :=
  ⟨⟨4797415378, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4797415378 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 4164527 (mod 8388608): B = 4797535186 (mod 9663676416), clock 30, endpoint 192335024 + 387420489 z. -/
def route1677 : Chain :=
  ⟨⟨4797535186, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4797535186 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 4164664 (mod 8388608): B = 4797693010 (mod 9663676416), clock 30, endpoint 192341351 + 387420489 z. -/
def route1678 : Chain :=
  ⟨⟨4797693010, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4797693010 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 4165218 (mod 8388608): B = 4798331218 (mod 9663676416), clock 30, endpoint 577100810 + 1162261467 z. -/
def route1679 : Chain :=
  ⟨⟨4798331218, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4798331218 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 4165293 (mod 8388608): B = 4798417618 (mod 9663676416), clock 30, endpoint 192370403 + 387420489 z. -/
def route1680 : Chain :=
  ⟨⟨4798417618, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4798417618 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 4166255 (mod 8388608): B = 4799525842 (mod 9663676416), clock 30, endpoint 64138277 + 129140163 z. -/
def route1681 : Chain :=
  ⟨⟨4799525842, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4799525842 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 4166771 (mod 8388608): B = 4800120274 (mod 9663676416), clock 30, endpoint 577315982 + 1162261467 z. -/
def route1682 : Chain :=
  ⟨⟨4800120274, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4800120274 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 4166883 (mod 8388608): B = 4800249298 (mod 9663676416), clock 30, endpoint 192443834 + 387420489 z. -/
def route1683 : Chain :=
  ⟨⟨4800249298, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4800249298 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 4167091 (mod 8388608): B = 4800488914 (mod 9663676416), clock 30, endpoint 64151147 + 129140163 z. -/
def route1684 : Chain :=
  ⟨⟨4800488914, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4800488914 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 4167523 (mod 8388608): B = 4800986578 (mod 9663676416), clock 30, endpoint 64157798 + 129140163 z. -/
def route1685 : Chain :=
  ⟨⟨4800986578, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4800986578 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 4167811 (mod 8388608): B = 4801318354 (mod 9663676416), clock 30, endpoint 1732380230 + 3486784401 z. -/
def route1686 : Chain :=
  ⟨⟨4801318354, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4801318354 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 4167982 (mod 8388608): B = 4801515346 (mod 9663676416), clock 30, endpoint 577483769 + 1162261467 z. -/
def route1687 : Chain :=
  ⟨⟨4801515346, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4801515346 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 4168149 (mod 8388608): B = 4801707730 (mod 9663676416), clock 30, endpoint 577506908 + 1162261467 z. -/
def route1688 : Chain :=
  ⟨⟨4801707730, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4801707730 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 4168407 (mod 8388608): B = 4802004946 (mod 9663676416), clock 30, endpoint 577542656 + 1162261467 z. -/
def route1689 : Chain :=
  ⟨⟨4802004946, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4802004946 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 4168464 (mod 8388608): B = 4802070610 (mod 9663676416), clock 30, endpoint 192516851 + 387420489 z. -/
def route1690 : Chain :=
  ⟨⟨4802070610, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4802070610 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 4168471 (mod 8388608): B = 4802078674 (mod 9663676416), clock 30, endpoint 192517175 + 387420489 z. -/
def route1691 : Chain :=
  ⟨⟨4802078674, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4802078674 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 4168687 (mod 8388608): B = 4802327506 (mod 9663676416), clock 30, endpoint 64175717 + 129140163 z. -/
def route1692 : Chain :=
  ⟨⟨4802327506, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4802327506 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 4169255 (mod 8388608): B = 4802981842 (mod 9663676416), clock 30, endpoint 1732980440 + 3486784401 z. -/
def route1693 : Chain :=
  ⟨⟨4802981842, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4802981842 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 4169461 (mod 8388608): B = 4803219154 (mod 9663676416), clock 30, endpoint 64187633 + 129140163 z. -/
def route1694 : Chain :=
  ⟨⟨4803219154, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803219154 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 4169551 (mod 8388608): B = 4803322834 (mod 9663676416), clock 30, endpoint 192567053 + 387420489 z. -/
def route1695 : Chain :=
  ⟨⟨4803322834, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803322834 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 4169742 (mod 8388608): B = 4803542866 (mod 9663676416), clock 30, endpoint 577727621 + 1162261467 z. -/
def route1696 : Chain :=
  ⟨⟨4803542866, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803542866 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 4169758 (mod 8388608): B = 4803561298 (mod 9663676416), clock 30, endpoint 577729838 + 1162261467 z. -/
def route1697 : Chain :=
  ⟨⟨4803561298, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803561298 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 4169910 (mod 8388608): B = 4803736402 (mod 9663676416), clock 30, endpoint 64194545 + 129140163 z. -/
def route1698 : Chain :=
  ⟨⟨4803736402, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803736402 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 4169970 (mod 8388608): B = 4803805522 (mod 9663676416), clock 30, endpoint 577759211 + 1162261467 z. -/
def route1699 : Chain :=
  ⟨⟨4803805522, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803805522 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 4170110 (mod 8388608): B = 4803966802 (mod 9663676416), clock 30, endpoint 5200007483 + 10460353203 z. -/
def route1700 : Chain :=
  ⟨⟨4803966802, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803966802 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 4170258 (mod 8388608): B = 4804137298 (mod 9663676416), clock 30, endpoint 192599705 + 387420489 z. -/
def route1701 : Chain :=
  ⟨⟨4804137298, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4804137298 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 4170579 (mod 8388608): B = 4804507090 (mod 9663676416), clock 30, endpoint 21401615 + 43046721 z. -/
def route1702 : Chain :=
  ⟨⟨4804507090, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4804507090 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 4170644 (mod 8388608): B = 4804581970 (mod 9663676416), clock 30, endpoint 577852595 + 1162261467 z. -/
def route1703 : Chain :=
  ⟨⟨4804581970, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4804581970 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 4170676 (mod 8388608): B = 4804618834 (mod 9663676416), clock 30, endpoint 192619010 + 387420489 z. -/
def route1704 : Chain :=
  ⟨⟨4804618834, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4804618834 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 4170698 (mod 8388608): B = 4804644178 (mod 9663676416), clock 30, endpoint 577860077 + 1162261467 z. -/
def route1705 : Chain :=
  ⟨⟨4804644178, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4804644178 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 4170750 (mod 8388608): B = 4804704082 (mod 9663676416), clock 30, endpoint 1733601845 + 3486784401 z. -/
def route1706 : Chain :=
  ⟨⟨4804704082, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4804704082 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 4170800 (mod 8388608): B = 4804761682 (mod 9663676416), clock 30, endpoint 21402749 + 43046721 z. -/
def route1707 : Chain :=
  ⟨⟨4804761682, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4804761682 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 4170870 (mod 8388608): B = 4804842322 (mod 9663676416), clock 30, endpoint 577883909 + 1162261467 z. -/
def route1708 : Chain :=
  ⟨⟨4804842322, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4804842322 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 4171474 (mod 8388608): B = 4805538130 (mod 9663676416), clock 30, endpoint 192655865 + 387420489 z. -/
def route1709 : Chain :=
  ⟨⟨4805538130, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4805538130 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 4171866 (mod 8388608): B = 4805989714 (mod 9663676416), clock 30, endpoint 578021906 + 1162261467 z. -/
def route1710 : Chain :=
  ⟨⟨4805989714, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4805989714 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 4171881 (mod 8388608): B = 4806006994 (mod 9663676416), clock 30, endpoint 578023985 + 1162261467 z. -/
def route1711 : Chain :=
  ⟨⟨4806006994, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4806006994 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 4172563 (mod 8388608): B = 4806792658 (mod 9663676416), clock 30, endpoint 64235387 + 129140163 z. -/
def route1712 : Chain :=
  ⟨⟨4806792658, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4806792658 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 4172603 (mod 8388608): B = 4806838738 (mod 9663676416), clock 30, endpoint 7137335 + 14348907 z. -/
def route1713 : Chain :=
  ⟨⟨4806838738, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4806838738 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 4173028 (mod 8388608): B = 4807328338 (mod 9663676416), clock 30, endpoint 578182904 + 1162261467 z. -/
def route1714 : Chain :=
  ⟨⟨4807328338, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4807328338 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 4173703 (mod 8388608): B = 4808105938 (mod 9663676416), clock 30, endpoint 64252937 + 129140163 z. -/
def route1715 : Chain :=
  ⟨⟨4808105938, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4808105938 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 4174354 (mod 8388608): B = 4808855890 (mod 9663676416), clock 30, endpoint 5205299618 + 10460353203 z. -/
def route1716 : Chain :=
  ⟨⟨4808855890, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4808855890 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 4174592 (mod 8388608): B = 4809130066 (mod 9663676416), clock 30, endpoint 578399600 + 1162261467 z. -/
def route1717 : Chain :=
  ⟨⟨4809130066, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4809130066 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 4174880 (mod 8388608): B = 4809461842 (mod 9663676416), clock 30, endpoint 578439503 + 1162261467 z. -/
def route1718 : Chain :=
  ⟨⟨4809461842, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4809461842 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 4175475 (mod 8388608): B = 4810147282 (mod 9663676416), clock 30, endpoint 1735565825 + 3486784401 z. -/
def route1719 : Chain :=
  ⟨⟨4810147282, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4810147282 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 4175546 (mod 8388608): B = 4810229074 (mod 9663676416), clock 30, endpoint 1735595336 + 3486784401 z. -/
def route1720 : Chain :=
  ⟨⟨4810229074, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4810229074 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 4175582 (mod 8388608): B = 4810270546 (mod 9663676416), clock 30, endpoint 578536769 + 1162261467 z. -/
def route1721 : Chain :=
  ⟨⟨4810270546, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4810270546 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 4175710 (mod 8388608): B = 4810418002 (mod 9663676416), clock 30, endpoint 64283834 + 129140163 z. -/
def route1722 : Chain :=
  ⟨⟨4810418002, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4810418002 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 4175856 (mod 8388608): B = 4810586194 (mod 9663676416), clock 30, endpoint 578574731 + 1162261467 z. -/
def route1723 : Chain :=
  ⟨⟨4810586194, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4810586194 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 4176078 (mod 8388608): B = 4810841938 (mod 9663676416), clock 30, endpoint 1735816466 + 3486784401 z. -/
def route1724 : Chain :=
  ⟨⟨4810841938, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4810841938 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 4176098 (mod 8388608): B = 4810864978 (mod 9663676416), clock 30, endpoint 1735824779 + 3486784401 z. -/
def route1725 : Chain :=
  ⟨⟨4810864978, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4810864978 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 4176166 (mod 8388608): B = 4810943314 (mod 9663676416), clock 30, endpoint 64290854 + 129140163 z. -/
def route1726 : Chain :=
  ⟨⟨4810943314, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4810943314 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 4176382 (mod 8388608): B = 4811192146 (mod 9663676416), clock 30, endpoint 1735942826 + 3486784401 z. -/
def route1727 : Chain :=
  ⟨⟨4811192146, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4811192146 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 4176430 (mod 8388608): B = 4811247442 (mod 9663676416), clock 30, endpoint 1735962779 + 3486784401 z. -/
def route1728 : Chain :=
  ⟨⟨4811247442, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4811247442 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 4177009 (mod 8388608): B = 4811914450 (mod 9663676416), clock 30, endpoint 578734481 + 1162261467 z. -/
def route1729 : Chain :=
  ⟨⟨4811914450, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4811914450 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 4177311 (mod 8388608): B = 4812262354 (mod 9663676416), clock 30, endpoint 192925442 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨4812262354, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4812262354 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 4177585 (mod 8388608): B = 4812578002 (mod 9663676416), clock 30, endpoint 192938096 + 387420489 z. -/
def route1731 : Chain :=
  ⟨⟨4812578002, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4812578002 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 4177747 (mod 8388608): B = 4812764626 (mod 9663676416), clock 30, endpoint 21438398 + 43046721 z. -/
def route1732 : Chain :=
  ⟨⟨4812764626, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4812764626 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 4178218 (mod 8388608): B = 4813307218 (mod 9663676416), clock 30, endpoint 1736705972 + 3486784401 z. -/
def route1733 : Chain :=
  ⟨⟨4813307218, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4813307218 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 4178729 (mod 8388608): B = 4813895890 (mod 9663676416), clock 30, endpoint 578972792 + 1162261467 z. -/
def route1734 : Chain :=
  ⟨⟨4813895890, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4813895890 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 4178904 (mod 8388608): B = 4814097490 (mod 9663676416), clock 30, endpoint 578997038 + 1162261467 z. -/
def route1735 : Chain :=
  ⟨⟨4814097490, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4814097490 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 4179512 (mod 8388608): B = 4814797906 (mod 9663676416), clock 30, endpoint 579081278 + 1162261467 z. -/
def route1736 : Chain :=
  ⟨⟨4814797906, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4814797906 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 4179779 (mod 8388608): B = 4815105490 (mod 9663676416), clock 30, endpoint 193039424 + 387420489 z. -/
def route1737 : Chain :=
  ⟨⟨4815105490, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815105490 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 4179941 (mod 8388608): B = 4815292114 (mod 9663676416), clock 30, endpoint 193046906 + 387420489 z. -/
def route1738 : Chain :=
  ⟨⟨4815292114, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815292114 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 4180135 (mod 8388608): B = 4815515602 (mod 9663676416), clock 30, endpoint 579167597 + 1162261467 z. -/
def route1739 : Chain :=
  ⟨⟨4815515602, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815515602 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 4180389 (mod 8388608): B = 4815808210 (mod 9663676416), clock 30, endpoint 193067597 + 387420489 z. -/
def route1740 : Chain :=
  ⟨⟨4815808210, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815808210 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 4180718 (mod 8388608): B = 4816187218 (mod 9663676416), clock 30, endpoint 579248372 + 1162261467 z. -/
def route1741 : Chain :=
  ⟨⟨4816187218, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4816187218 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 4181403 (mod 8388608): B = 4816976338 (mod 9663676416), clock 30, endpoint 64371476 + 129140163 z. -/
def route1742 : Chain :=
  ⟨⟨4816976338, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4816976338 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 4181423 (mod 8388608): B = 4816999378 (mod 9663676416), clock 30, endpoint 193115351 + 387420489 z. -/
def route1743 : Chain :=
  ⟨⟨4816999378, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4816999378 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 4181651 (mod 8388608): B = 4817262034 (mod 9663676416), clock 30, endpoint 193125881 + 387420489 z. -/
def route1744 : Chain :=
  ⟨⟨4817262034, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4817262034 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 4181845 (mod 8388608): B = 4817485522 (mod 9663676416), clock 30, endpoint 579404522 + 1162261467 z. -/
def route1745 : Chain :=
  ⟨⟨4817485522, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4817485522 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 4182537 (mod 8388608): B = 4818282706 (mod 9663676416), clock 30, endpoint 579500399 + 1162261467 z. -/
def route1746 : Chain :=
  ⟨⟨4818282706, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4818282706 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 4183355 (mod 8388608): B = 4819225042 (mod 9663676416), clock 30, endpoint 64401527 + 129140163 z. -/
def route1747 : Chain :=
  ⟨⟨4819225042, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4819225042 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 4183607 (mod 8388608): B = 4819515346 (mod 9663676416), clock 30, endpoint 64405406 + 129140163 z. -/
def route1748 : Chain :=
  ⟨⟨4819515346, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4819515346 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 4184144 (mod 8388608): B = 4820133970 (mod 9663676416), clock 30, endpoint 193241018 + 387420489 z. -/
def route1749 : Chain :=
  ⟨⟨4820133970, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4820133970 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 4184291 (mod 8388608): B = 4820303314 (mod 9663676416), clock 30, endpoint 64415936 + 129140163 z. -/
def route1750 : Chain :=
  ⟨⟨4820303314, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4820303314 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 4184303 (mod 8388608): B = 4820317138 (mod 9663676416), clock 30, endpoint 193248362 + 387420489 z. -/
def route1751 : Chain :=
  ⟨⟨4820317138, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4820317138 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 4184890 (mod 8388608): B = 4820993362 (mod 9663676416), clock 30, endpoint 579826412 + 1162261467 z. -/
def route1752 : Chain :=
  ⟨⟨4820993362, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4820993362 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 4184942 (mod 8388608): B = 4821053266 (mod 9663676416), clock 30, endpoint 193277873 + 387420489 z. -/
def route1753 : Chain :=
  ⟨⟨4821053266, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821053266 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 4185134 (mod 8388608): B = 4821274450 (mod 9663676416), clock 30, endpoint 579860219 + 1162261467 z. -/
def route1754 : Chain :=
  ⟨⟨4821274450, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821274450 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 4185306 (mod 8388608): B = 4821472594 (mod 9663676416), clock 30, endpoint 1739652149 + 3486784401 z. -/
def route1755 : Chain :=
  ⟨⟨4821472594, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821472594 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 4185398 (mod 8388608): B = 4821578578 (mod 9663676416), clock 30, endpoint 193298933 + 387420489 z. -/
def route1756 : Chain :=
  ⟨⟨4821578578, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821578578 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 4185543 (mod 8388608): B = 4821745618 (mod 9663676416), clock 30, endpoint 1739750663 + 3486784401 z. -/
def route1757 : Chain :=
  ⟨⟨4821745618, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821745618 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 4185704 (mod 8388608): B = 4821931090 (mod 9663676416), clock 30, endpoint 579939194 + 1162261467 z. -/
def route1758 : Chain :=
  ⟨⟨4821931090, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821931090 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 4185942 (mod 8388608): B = 4822205266 (mod 9663676416), clock 30, endpoint 579972170 + 1162261467 z. -/
def route1759 : Chain :=
  ⟨⟨4822205266, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822205266 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 4186127 (mod 8388608): B = 4822418386 (mod 9663676416), clock 30, endpoint 193332602 + 387420489 z. -/
def route1760 : Chain :=
  ⟨⟨4822418386, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822418386 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 4186424 (mod 8388608): B = 4822760530 (mod 9663676416), clock 30, endpoint 193346318 + 387420489 z. -/
def route1761 : Chain :=
  ⟨⟨4822760530, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822760530 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 4186454 (mod 8388608): B = 4822795090 (mod 9663676416), clock 30, endpoint 580043108 + 1162261467 z. -/
def route1762 : Chain :=
  ⟨⟨4822795090, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822795090 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 4186533 (mod 8388608): B = 4822886098 (mod 9663676416), clock 30, endpoint 64450451 + 129140163 z. -/
def route1763 : Chain :=
  ⟨⟨4822886098, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822886098 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 4186546 (mod 8388608): B = 4822901074 (mod 9663676416), clock 30, endpoint 193351952 + 387420489 z. -/
def route1764 : Chain :=
  ⟨⟨4822901074, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822901074 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 4186550 (mod 8388608): B = 4822905682 (mod 9663676416), clock 30, endpoint 580056410 + 1162261467 z. -/
def route1765 : Chain :=
  ⟨⟨4822905682, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822905682 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 4186888 (mod 8388608): B = 4823295058 (mod 9663676416), clock 30, endpoint 193367747 + 387420489 z. -/
def route1766 : Chain :=
  ⟨⟨4823295058, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4823295058 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 4187128 (mod 8388608): B = 4823571538 (mod 9663676416), clock 30, endpoint 5221228430 + 10460353203 z. -/
def route1767 : Chain :=
  ⟨⟨4823571538, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4823571538 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 4187141 (mod 8388608): B = 4823586514 (mod 9663676416), clock 30, endpoint 64459811 + 129140163 z. -/
def route1768 : Chain :=
  ⟨⟨4823586514, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4823586514 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 4187458 (mod 8388608): B = 4823951698 (mod 9663676416), clock 30, endpoint 193394072 + 387420489 z. -/
def route1769 : Chain :=
  ⟨⟨4823951698, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4823951698 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 4187483 (mod 8388608): B = 4823980498 (mod 9663676416), clock 30, endpoint 64465076 + 129140163 z. -/
def route1770 : Chain :=
  ⟨⟨4823980498, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4823980498 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 4187757 (mod 8388608): B = 4824296146 (mod 9663676416), clock 30, endpoint 64469297 + 129140163 z. -/
def route1771 : Chain :=
  ⟨⟨4824296146, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4824296146 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 4188366 (mod 8388608): B = 4824997714 (mod 9663676416), clock 30, endpoint 580308020 + 1162261467 z. -/
def route1772 : Chain :=
  ⟨⟨4824997714, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4824997714 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 4188819 (mod 8388608): B = 4825519570 (mod 9663676416), clock 30, endpoint 1741112354 + 3486784401 z. -/
def route1773 : Chain :=
  ⟨⟨4825519570, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4825519570 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 4188912 (mod 8388608): B = 4825626706 (mod 9663676416), clock 30, endpoint 21495692 + 43046721 z. -/
def route1774 : Chain :=
  ⟨⟨4825626706, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4825626706 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 4189667 (mod 8388608): B = 4826496466 (mod 9663676416), clock 30, endpoint 64498700 + 129140163 z. -/
def route1775 : Chain :=
  ⟨⟨4826496466, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4826496466 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 4190082 (mod 8388608): B = 4826974546 (mod 9663676416), clock 30, endpoint 580545776 + 1162261467 z. -/
def route1776 : Chain :=
  ⟨⟨4826974546, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4826974546 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 4190538 (mod 8388608): B = 4827499858 (mod 9663676416), clock 30, endpoint 580608956 + 1162261467 z. -/
def route1777 : Chain :=
  ⟨⟨4827499858, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4827499858 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 4190734 (mod 8388608): B = 4827725650 (mod 9663676416), clock 30, endpoint 193545371 + 387420489 z. -/
def route1778 : Chain :=
  ⟨⟨4827725650, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4827725650 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 4190893 (mod 8388608): B = 4827908818 (mod 9663676416), clock 30, endpoint 64517573 + 129140163 z. -/
def route1779 : Chain :=
  ⟨⟨4827908818, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4827908818 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 4191160 (mod 8388608): B = 4828216402 (mod 9663676416), clock 30, endpoint 1742085407 + 3486784401 z. -/
def route1780 : Chain :=
  ⟨⟨4828216402, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4828216402 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 4191205 (mod 8388608): B = 4828268242 (mod 9663676416), clock 30, endpoint 193567124 + 387420489 z. -/
def route1781 : Chain :=
  ⟨⟨4828268242, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4828268242 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 4191352 (mod 8388608): B = 4828437586 (mod 9663676416), clock 30, endpoint 64524638 + 129140163 z. -/
def route1782 : Chain :=
  ⟨⟨4828437586, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4828437586 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 4192169 (mod 8388608): B = 4829378770 (mod 9663676416), clock 30, endpoint 193611647 + 387420489 z. -/
def route1783 : Chain :=
  ⟨⟨4829378770, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4829378770 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 4192214 (mod 8388608): B = 4829430610 (mod 9663676416), clock 30, endpoint 1742523509 + 3486784401 z. -/
def route1784 : Chain :=
  ⟨⟨4829430610, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4829430610 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 4193062 (mod 8388608): B = 4830407506 (mod 9663676416), clock 30, endpoint 64550963 + 129140163 z. -/
def route1785 : Chain :=
  ⟨⟨4830407506, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4830407506 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 4193518 (mod 8388608): B = 4830932818 (mod 9663676416), clock 30, endpoint 64557983 + 129140163 z. -/
def route1786 : Chain :=
  ⟨⟨4830932818, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4830932818 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 4193630 (mod 8388608): B = 4831061842 (mod 9663676416), clock 30, endpoint 1743112082 + 3486784401 z. -/
def route1787 : Chain :=
  ⟨⟨4831061842, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4831061842 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 4193758 (mod 8388608): B = 4831209298 (mod 9663676416), clock 30, endpoint 193685033 + 387420489 z. -/
def route1788 : Chain :=
  ⟨⟨4831209298, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4831209298 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 4193873 (mod 8388608): B = 4831341778 (mod 9663676416), clock 30, endpoint 193690343 + 387420489 z. -/
def route1789 : Chain :=
  ⟨⟨4831341778, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4831341778 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 4194025 (mod 8388608): B = 4831516882 (mod 9663676416), clock 30, endpoint 193697363 + 387420489 z. -/
def route1790 : Chain :=
  ⟨⟨4831516882, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4831516882 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 4194035 (mod 8388608): B = 4831528402 (mod 9663676416), clock 30, endpoint 21521981 + 43046721 z. -/
def route1791 : Chain :=
  ⟨⟨4831528402, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4831528402 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 4194323 (mod 8388608): B = 4831860178 (mod 9663676416), clock 30, endpoint 581133377 + 1162261467 z. -/
def route1792 : Chain :=
  ⟨⟨4831860178, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4831860178 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 4194739 (mod 8388608): B = 4832339410 (mod 9663676416), clock 30, endpoint 193730339 + 387420489 z. -/
def route1793 : Chain :=
  ⟨⟨4832339410, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4832339410 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 4194823 (mod 8388608): B = 4832436178 (mod 9663676416), clock 30, endpoint 193734218 + 387420489 z. -/
def route1794 : Chain :=
  ⟨⟨4832436178, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4832436178 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 4194975 (mod 8388608): B = 4832611282 (mod 9663676416), clock 30, endpoint 193741238 + 387420489 z. -/
def route1795 : Chain :=
  ⟨⟨4832611282, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4832611282 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23I
