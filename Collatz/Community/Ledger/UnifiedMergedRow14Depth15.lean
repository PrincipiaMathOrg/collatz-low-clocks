import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 15: 115 merged classes

Row (2,14) is `B = 1863442 + 9437184 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately; these are the
minimal equal-clock merged classes at depth 15 that are not subclasses
of mali's largest paid row-14 class `n = 5 (mod 16)` (18 further
depth-15 minimal classes excluded as largest subclasses):
n = 95, 717, 1309, 1399, 1643, 1647, 1668, 1954, 1961, 2095, 2544, 2909, 4361, 4398, 4686, 5395, 6000, 6098, 6241, 6532, 6622, 6864, 6898, 7342, 7598, 8093, 8320, 8861, 8942, 9874, 9951, 10185, 10223, 10574, 10864, 11218, 11776, 11817, 11963, 12030, 12129, 12398, 12462, 12714, 13331, 13647, 13917, 13994, 13995, 14000, 14002, 14247, 14269, 14306, 14927, 15073, 15081, 15486, 15549, 15794, 15849, 16214, 16708, 16735, 16999, 17083, 17394, 17503, 17682, 18601, 18816, 18904, 19369, 19438, 19567, 20193, 20257, 20338, 20459, 20594, 20770, 21353, 21904, 22489, 22526, 22726, 23570, 24150, 24221, 24466, 24503, 24792, 25008, 25458, 25746, 26057, 26347, 26500, 26658, 26670, 27391, 27887, 28092, 28660, 29136, 29257, 29291, 29602, 29789, 30441, 30575, 30832, 30980, 31945, 32387 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 35, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 115/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow14Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 95 (mod 32768): B = 898395922 (mod 309237645312), clock 35, endpoint 1125533 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨898395922, 309237645312⟩, 35, [], 35⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898395922 309237645312 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 717 (mod 32768): B = 6768324370 (mod 309237645312), clock 35, endpoint 8479523 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨6768324370, 309237645312⟩, 35, [], 35⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6768324370 309237645312 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1309 (mod 32768): B = 12355137298 (mod 309237645312), clock 35, endpoint 46436456 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨12355137298, 309237645312⟩, 35, [], 35⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12355137298 309237645312 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1399 (mod 32768): B = 13204483858 (mod 309237645312), clock 35, endpoint 49628702 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨13204483858, 309237645312⟩, 35, [], 35⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13204483858 309237645312 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1643 (mod 32768): B = 15507156754 (mod 309237645312), clock 35, endpoint 58283237 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨15507156754, 309237645312⟩, 35, [], 35⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15507156754 309237645312 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1647 (mod 32768): B = 15544905490 (mod 309237645312), clock 35, endpoint 19475039 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨15544905490, 309237645312⟩, 35, [], 35⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15544905490 309237645312 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1668 (mod 32768): B = 15743086354 (mod 309237645312), clock 35, endpoint 177509915 + 3486784401 z. -/
def route6 : Chain :=
  ⟨⟨15743086354, 309237645312⟩, 35, [], 35⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15743086354 309237645312 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1954 (mod 32768): B = 18442120978 (mod 309237645312), clock 35, endpoint 69314222 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨18442120978, 309237645312⟩, 35, [], 35⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18442120978 309237645312 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1961 (mod 32768): B = 18508181266 (mod 309237645312), clock 35, endpoint 23187503 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨18508181266, 309237645312⟩, 35, [], 35⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18508181266 309237645312 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2095 (mod 32768): B = 19772763922 (mod 309237645312), clock 35, endpoint 8257268 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨19772763922, 309237645312⟩, 35, [], 35⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19772763922 309237645312 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2544 (mod 32768): B = 24010059538 (mod 309237645312), clock 35, endpoint 270723512 + 3486784401 z. -/
def route10 : Chain :=
  ⟨⟨24010059538, 309237645312⟩, 35, [], 35⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24010059538 309237645312 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2909 (mod 32768): B = 27454631698 (mod 309237645312), clock 35, endpoint 103187504 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨27454631698, 309237645312⟩, 35, [], 35⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27454631698 309237645312 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4361 (mod 32768): B = 41157422866 (mod 309237645312), clock 35, endpoint 51563027 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨41157422866, 309237645312⟩, 35, [], 35⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41157422866 309237645312 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4398 (mod 32768): B = 41506598674 (mod 309237645312), clock 35, endpoint 156001448 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨41506598674, 309237645312⟩, 35, [], 35⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41506598674 309237645312 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4686 (mod 32768): B = 44224507666 (mod 309237645312), clock 35, endpoint 166216637 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨44224507666, 309237645312⟩, 35, [], 35⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44224507666 309237645312 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 5395 (mod 32768): B = 50915471122 (mod 309237645312), clock 35, endpoint 574093334 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨50915471122, 309237645312⟩, 35, [], 35⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50915471122 309237645312 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6000 (mod 32768): B = 56624967442 (mod 309237645312), clock 35, endpoint 638470304 + 3486784401 z. -/
def route16 : Chain :=
  ⟨⟨56624967442, 309237645312⟩, 35, [], 35⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56624967442 309237645312 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 6098 (mod 32768): B = 57549811474 (mod 309237645312), clock 35, endpoint 648898310 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨57549811474, 309237645312⟩, 35, [], 35⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57549811474 309237645312 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 6241 (mod 32768): B = 58899328786 (mod 309237645312), clock 35, endpoint 221371562 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨58899328786, 309237645312⟩, 35, [], 35⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58899328786 309237645312 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 6532 (mod 32768): B = 61645549330 (mod 309237645312), clock 35, endpoint 2085238424 + 10460353203 z. -/
def route19 : Chain :=
  ⟨⟨61645549330, 309237645312⟩, 35, [], 35⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61645549330 309237645312 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 6622 (mod 32768): B = 62494895890 (mod 309237645312), clock 35, endpoint 704656214 + 3486784401 z. -/
def route20 : Chain :=
  ⟨⟨62494895890, 309237645312⟩, 35, [], 35⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62494895890 309237645312 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 6864 (mod 32768): B = 64778694418 (mod 309237645312), clock 35, endpoint 243469001 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨64778694418, 309237645312⟩, 35, [], 35⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64778694418 309237645312 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6898 (mod 32768): B = 65099558674 (mod 309237645312), clock 35, endpoint 734024882 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨65099558674, 309237645312⟩, 35, [], 35⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65099558674 309237645312 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 7342 (mod 32768): B = 69289668370 (mod 309237645312), clock 35, endpoint 781270130 + 3486784401 z. -/
def route23 : Chain :=
  ⟨⟨69289668370, 309237645312⟩, 35, [], 35⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69289668370 309237645312 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7598 (mod 32768): B = 71705587474 (mod 309237645312), clock 35, endpoint 2425531898 + 10460353203 z. -/
def route24 : Chain :=
  ⟨⟨71705587474, 309237645312⟩, 35, [], 35⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71705587474 309237645312 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 8093 (mod 32768): B = 76376993554 (mod 309237645312), clock 35, endpoint 95686967 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨76376993554, 309237645312⟩, 35, [], 35⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76376993554 309237645312 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 8320 (mod 32768): B = 78519234322 (mod 309237645312), clock 35, endpoint 885337364 + 3486784401 z. -/
def route26 : Chain :=
  ⟨⟨78519234322, 309237645312⟩, 35, [], 35⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78519234322 309237645312 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 8861 (mod 32768): B = 83624750866 (mod 309237645312), clock 35, endpoint 314301404 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨83624750866, 309237645312⟩, 35, [], 35⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83624750866 309237645312 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 8942 (mod 32768): B = 84389162770 (mod 309237645312), clock 35, endpoint 951523274 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨84389162770, 309237645312⟩, 35, [], 35⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84389162770 309237645312 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 9874 (mod 32768): B = 93184618258 (mod 309237645312), clock 35, endpoint 1050695732 + 3486784401 z. -/
def route29 : Chain :=
  ⟨⟨93184618258, 309237645312⟩, 35, [], 35⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93184618258 309237645312 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 9951 (mod 32768): B = 93911281426 (mod 309237645312), clock 35, endpoint 352963055 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨93911281426, 309237645312⟩, 35, [], 35⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93911281426 309237645312 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 10185 (mod 32768): B = 96119582482 (mod 309237645312), clock 35, endpoint 1083788687 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨96119582482, 309237645312⟩, 35, [], 35⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96119582482 309237645312 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 10223 (mod 32768): B = 96478195474 (mod 309237645312), clock 35, endpoint 120870245 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨96478195474, 309237645312⟩, 35, [], 35⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96478195474 309237645312 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 10574 (mod 32768): B = 99790647058 (mod 309237645312), clock 35, endpoint 375060494 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨99790647058, 309237645312⟩, 35, [], 35⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99790647058 309237645312 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 10864 (mod 32768): B = 102527430418 (mod 309237645312), clock 35, endpoint 3468119591 + 10460353203 z. -/
def route34 : Chain :=
  ⟨⟨102527430418, 309237645312⟩, 35, [], 35⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102527430418 309237645312 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 11218 (mod 32768): B = 105868193554 (mod 309237645312), clock 35, endpoint 397902791 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨105868193554, 309237645312⟩, 35, [], 35⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105868193554 309237645312 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 11776 (mod 32768): B = 111134142226 (mod 309237645312), clock 35, endpoint 1253084156 + 3486784401 z. -/
def route36 : Chain :=
  ⟨⟨111134142226, 309237645312⟩, 35, [], 35⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111134142226 309237645312 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 11817 (mod 32768): B = 111521066770 (mod 309237645312), clock 35, endpoint 419148965 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨111521066770, 309237645312⟩, 35, [], 35⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111521066770 309237645312 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 11963 (mod 32768): B = 112898895634 (mod 309237645312), clock 35, endpoint 1272982493 + 3486784401 z. -/
def route38 : Chain :=
  ⟨⟨112898895634, 309237645312⟩, 35, [], 35⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112898895634 309237645312 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 12030 (mod 32768): B = 113531186962 (mod 309237645312), clock 35, endpoint 1280111843 + 3486784401 z. -/
def route39 : Chain :=
  ⟨⟨113531186962, 309237645312⟩, 35, [], 35⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113531186962 309237645312 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 12129 (mod 32768): B = 114465468178 (mod 309237645312), clock 35, endpoint 430215419 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨114465468178, 309237645312⟩, 35, [], 35⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114465468178 309237645312 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 12398 (mod 32768): B = 117004070674 (mod 309237645312), clock 35, endpoint 1319270066 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨117004070674, 309237645312⟩, 35, [], 35⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117004070674 309237645312 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 12462 (mod 32768): B = 117608050450 (mod 309237645312), clock 35, endpoint 442026731 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨117608050450, 309237645312⟩, 35, [], 35⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117608050450 309237645312 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 12714 (mod 32768): B = 119986220818 (mod 309237645312), clock 35, endpoint 150321674 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨119986220818, 309237645312⟩, 35, [], 35⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119986220818 309237645312 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 13331 (mod 32768): B = 125808963346 (mod 309237645312), clock 35, endpoint 1418548931 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨125808963346, 309237645312⟩, 35, [], 35⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125808963346 309237645312 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 13647 (mod 32768): B = 128791113490 (mod 309237645312), clock 35, endpoint 161352659 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨128791113490, 309237645312⟩, 35, [], 35⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128791113490 309237645312 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 13917 (mod 32768): B = 131339153170 (mod 309237645312), clock 35, endpoint 1480904147 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨131339153170, 309237645312⟩, 35, [], 35⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131339153170 309237645312 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 13994 (mod 32768): B = 132065816338 (mod 309237645312), clock 35, endpoint 496365860 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨132065816338, 309237645312⟩, 35, [], 35⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132065816338 309237645312 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 13995 (mod 32768): B = 132075253522 (mod 309237645312), clock 35, endpoint 496401329 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨132075253522, 309237645312⟩, 35, [], 35⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132075253522 309237645312 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 14000 (mod 32768): B = 132122439442 (mod 309237645312), clock 35, endpoint 1489736027 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨132122439442, 309237645312⟩, 35, [], 35⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132122439442 309237645312 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 14002 (mod 32768): B = 132141313810 (mod 309237645312), clock 35, endpoint 165549872 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨132141313810, 309237645312⟩, 35, [], 35⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132141313810 309237645312 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 14247 (mod 32768): B = 134453423890 (mod 309237645312), clock 35, endpoint 168446540 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨134453423890, 309237645312⟩, 35, [], 35⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134453423890 309237645312 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 14269 (mod 32768): B = 134661041938 (mod 309237645312), clock 35, endpoint 168706649 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨134661041938, 309237645312⟩, 35, [], 35⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134661041938 309237645312 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 14306 (mod 32768): B = 135010217746 (mod 309237645312), clock 35, endpoint 507432314 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨135010217746, 309237645312⟩, 35, [], 35⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135010217746 309237645312 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 14927 (mod 32768): B = 140870709010 (mod 309237645312), clock 35, endpoint 529458815 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨140870709010, 309237645312⟩, 35, [], 35⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140870709010 309237645312 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 15073 (mod 32768): B = 142248537874 (mod 309237645312), clock 35, endpoint 1603912043 + 3486784401 z. -/
def route55 : Chain :=
  ⟨⟨142248537874, 309237645312⟩, 35, [], 35⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142248537874 309237645312 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 15081 (mod 32768): B = 142324035346 (mod 309237645312), clock 35, endpoint 534921104 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨142324035346, 309237645312⟩, 35, [], 35⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142324035346 309237645312 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 15486 (mod 32768): B = 146146094866 (mod 309237645312), clock 35, endpoint 1647858635 + 3486784401 z. -/
def route57 : Chain :=
  ⟨⟨146146094866, 309237645312⟩, 35, [], 35⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146146094866 309237645312 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 15549 (mod 32768): B = 146740637458 (mod 309237645312), clock 35, endpoint 551520785 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨146740637458, 309237645312⟩, 35, [], 35⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146740637458 309237645312 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 15794 (mod 32768): B = 149052747538 (mod 309237645312), clock 35, endpoint 560210789 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨149052747538, 309237645312⟩, 35, [], 35⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149052747538 309237645312 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 15849 (mod 32768): B = 149571792658 (mod 309237645312), clock 35, endpoint 1686484820 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨149571792658, 309237645312⟩, 35, [], 35⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149571792658 309237645312 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 16214 (mod 32768): B = 153016364818 (mod 309237645312), clock 35, endpoint 1725323816 + 3486784401 z. -/
def route61 : Chain :=
  ⟨⟨153016364818, 309237645312⟩, 35, [], 35⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153016364818 309237645312 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 16708 (mod 32768): B = 157678333714 (mod 309237645312), clock 35, endpoint 1777889474 + 3486784401 z. -/
def route62 : Chain :=
  ⟨⟨157678333714, 309237645312⟩, 35, [], 35⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157678333714 309237645312 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 16735 (mod 32768): B = 157933137682 (mod 309237645312), clock 35, endpoint 197862500 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨157933137682, 309237645312⟩, 35, [], 35⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157933137682 309237645312 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 16999 (mod 32768): B = 160424554258 (mod 309237645312), clock 35, endpoint 200983808 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨160424554258, 309237645312⟩, 35, [], 35⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160424554258 309237645312 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 17083 (mod 32768): B = 161217277714 (mod 309237645312), clock 35, endpoint 605930852 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨161217277714, 309237645312⟩, 35, [], 35⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161217277714 309237645312 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 17394 (mod 32768): B = 164152241938 (mod 309237645312), clock 35, endpoint 616961837 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨164152241938, 309237645312⟩, 35, [], 35⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164152241938 309237645312 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 17503 (mod 32768): B = 165180894994 (mod 309237645312), clock 35, endpoint 620828003 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨165180894994, 309237645312⟩, 35, [], 35⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165180894994 309237645312 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 17682 (mod 32768): B = 166870150930 (mod 309237645312), clock 35, endpoint 627177026 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨166870150930, 309237645312⟩, 35, [], 35⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166870150930 309237645312 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 18601 (mod 32768): B = 175542923026 (mod 309237645312), clock 35, endpoint 219924470 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨175542923026, 309237645312⟩, 35, [], 35⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175542923026 309237645312 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 18816 (mod 32768): B = 177571917586 (mod 309237645312), clock 35, endpoint 667399331 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨177571917586, 309237645312⟩, 35, [], 35⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177571917586 309237645312 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 18904 (mod 32768): B = 178402389778 (mod 309237645312), clock 35, endpoint 670520639 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨178402389778, 309237645312⟩, 35, [], 35⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178402389778 309237645312 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 19369 (mod 32768): B = 182790680338 (mod 309237645312), clock 35, endpoint 687013913 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨182790680338, 309237645312⟩, 35, [], 35⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182790680338 309237645312 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 19438 (mod 32768): B = 183441846034 (mod 309237645312), clock 35, endpoint 689461301 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨183441846034, 309237645312⟩, 35, [], 35⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183441846034 309237645312 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 19567 (mod 32768): B = 184659242770 (mod 309237645312), clock 35, endpoint 694036856 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨184659242770, 309237645312⟩, 35, [], 35⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184659242770 309237645312 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 20193 (mod 32768): B = 190566919954 (mod 309237645312), clock 35, endpoint 716240702 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨190566919954, 309237645312⟩, 35, [], 35⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190566919954 309237645312 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 20257 (mod 32768): B = 191170899730 (mod 309237645312), clock 35, endpoint 2155532231 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨191170899730, 309237645312⟩, 35, [], 35⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191170899730 309237645312 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 20338 (mod 32768): B = 191935311634 (mod 309237645312), clock 35, endpoint 2164151297 + 3486784401 z. -/
def route77 : Chain :=
  ⟨⟨191935311634, 309237645312⟩, 35, [], 35⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191935311634 309237645312 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 20459 (mod 32768): B = 193077210898 (mod 309237645312), clock 35, endpoint 725675564 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨193077210898, 309237645312⟩, 35, [], 35⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193077210898 309237645312 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 20594 (mod 32768): B = 194351230738 (mod 309237645312), clock 35, endpoint 6574175399 + 10460353203 z. -/
def route79 : Chain :=
  ⟨⟨194351230738, 309237645312⟩, 35, [], 35⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194351230738 309237645312 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 20770 (mod 32768): B = 196012175122 (mod 309237645312), clock 35, endpoint 736706549 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨196012175122, 309237645312⟩, 35, [], 35⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196012175122 309237645312 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 21353 (mod 32768): B = 201514053394 (mod 309237645312), clock 35, endpoint 252461738 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨201514053394, 309237645312⟩, 35, [], 35⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201514053394 309237645312 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 21904 (mod 32768): B = 206713941778 (mod 309237645312), clock 35, endpoint 776928854 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨206713941778, 309237645312⟩, 35, [], 35⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206713941778 309237645312 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 22489 (mod 32768): B = 212234694418 (mod 309237645312), clock 35, endpoint 88630940 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨212234694418, 309237645312⟩, 35, [], 35⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212234694418 309237645312 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 22526 (mod 32768): B = 212583870226 (mod 309237645312), clock 35, endpoint 798990824 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨212583870226, 309237645312⟩, 35, [], 35⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212583870226 309237645312 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 22726 (mod 32768): B = 214471307026 (mod 309237645312), clock 35, endpoint 806084705 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨214471307026, 309237645312⟩, 35, [], 35⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214471307026 309237645312 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 23570 (mod 32768): B = 222436290322 (mod 309237645312), clock 35, endpoint 836020883 + 1162261467 z. -/
def route86 : Chain :=
  ⟨⟨222436290322, 309237645312⟩, 35, [], 35⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222436290322 309237645312 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 24150 (mod 32768): B = 227909857042 (mod 309237645312), clock 35, endpoint 2569779413 + 3486784401 z. -/
def route87 : Chain :=
  ⟨⟨227909857042, 309237645312⟩, 35, [], 35⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227909857042 309237645312 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 24221 (mod 32768): B = 228579897106 (mod 309237645312), clock 35, endpoint 286370489 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨228579897106, 309237645312⟩, 35, [], 35⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228579897106 309237645312 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 24466 (mod 32768): B = 230892007186 (mod 309237645312), clock 35, endpoint 289267157 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨230892007186, 309237645312⟩, 35, [], 35⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230892007186 309237645312 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 24503 (mod 32768): B = 231241182994 (mod 309237645312), clock 35, endpoint 869113838 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨231241182994, 309237645312⟩, 35, [], 35⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231241182994 309237645312 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 24792 (mod 32768): B = 233968529170 (mod 309237645312), clock 35, endpoint 879364496 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨233968529170, 309237645312⟩, 35, [], 35⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233968529170 309237645312 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 25008 (mod 32768): B = 236006960914 (mod 309237645312), clock 35, endpoint 7983232985 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨236006960914, 309237645312⟩, 35, [], 35⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236006960914 309237645312 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 25458 (mod 32768): B = 240253693714 (mod 309237645312), clock 35, endpoint 902987120 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨240253693714, 309237645312⟩, 35, [], 35⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240253693714 309237645312 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 25746 (mod 32768): B = 242971602706 (mod 309237645312), clock 35, endpoint 913202309 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨242971602706, 309237645312⟩, 35, [], 35⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242971602706 309237645312 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 26057 (mod 32768): B = 245906566930 (mod 309237645312), clock 35, endpoint 924233294 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨245906566930, 309237645312⟩, 35, [], 35⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245906566930 309237645312 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 26347 (mod 32768): B = 248643350290 (mod 309237645312), clock 35, endpoint 934519421 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨248643350290, 309237645312⟩, 35, [], 35⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248643350290 309237645312 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 26500 (mod 32768): B = 250087239442 (mod 309237645312), clock 35, endpoint 2819838719 + 3486784401 z. -/
def route97 : Chain :=
  ⟨⟨250087239442, 309237645312⟩, 35, [], 35⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250087239442 309237645312 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 26658 (mod 32768): B = 251578314514 (mod 309237645312), clock 35, endpoint 945550406 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨251578314514, 309237645312⟩, 35, [], 35⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251578314514 309237645312 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 26670 (mod 32768): B = 251691560722 (mod 309237645312), clock 35, endpoint 2837928116 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨251691560722, 309237645312⟩, 35, [], 35⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251691560722 309237645312 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 27391 (mod 32768): B = 258495770386 (mod 309237645312), clock 35, endpoint 971549480 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨258495770386, 309237645312⟩, 35, [], 35⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258495770386 309237645312 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 27887 (mod 32768): B = 263176613650 (mod 309237645312), clock 35, endpoint 329714102 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨263176613650, 309237645312⟩, 35, [], 35⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263176613650 309237645312 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 28092 (mod 32768): B = 265111236370 (mod 309237645312), clock 35, endpoint 2989240598 + 3486784401 z. -/
def route102 : Chain :=
  ⟨⟨265111236370, 309237645312⟩, 35, [], 35⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265111236370 309237645312 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 28660 (mod 32768): B = 270471556882 (mod 309237645312), clock 35, endpoint 3049680464 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨270471556882, 309237645312⟩, 35, [], 35⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270471556882 309237645312 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 29136 (mod 32768): B = 274963656466 (mod 309237645312), clock 35, endpoint 3100330775 + 3486784401 z. -/
def route104 : Chain :=
  ⟨⟨274963656466, 309237645312⟩, 35, [], 35⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274963656466 309237645312 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 29257 (mod 32768): B = 276105555730 (mod 309237645312), clock 35, endpoint 1037735390 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨276105555730, 309237645312⟩, 35, [], 35⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276105555730 309237645312 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 29291 (mod 32768): B = 276426419986 (mod 309237645312), clock 35, endpoint 3116824049 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨276426419986, 309237645312⟩, 35, [], 35⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276426419986 309237645312 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 29602 (mod 32768): B = 279361384210 (mod 309237645312), clock 35, endpoint 3149917004 + 3486784401 z. -/
def route107 : Chain :=
  ⟨⟨279361384210, 309237645312⟩, 35, [], 35⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279361384210 309237645312 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 29789 (mod 32768): B = 281126137618 (mod 309237645312), clock 35, endpoint 1056605114 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨281126137618, 309237645312⟩, 35, [], 35⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281126137618 309237645312 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 30441 (mod 32768): B = 287279181586 (mod 309237645312), clock 35, endpoint 359910389 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨287279181586, 309237645312⟩, 35, [], 35⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287279181586 309237645312 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 30575 (mod 32768): B = 288543764242 (mod 309237645312), clock 35, endpoint 120498230 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨288543764242, 309237645312⟩, 35, [], 35⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288543764242 309237645312 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 30832 (mod 32768): B = 290969120530 (mod 309237645312), clock 35, endpoint 3280799108 + 3486784401 z. -/
def route111 : Chain :=
  ⟨⟨290969120530, 309237645312⟩, 35, [], 35⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290969120530 309237645312 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 30980 (mod 32768): B = 292365823762 (mod 309237645312), clock 35, endpoint 3296547524 + 3486784401 z. -/
def route112 : Chain :=
  ⟨⟨292365823762, 309237645312⟩, 35, [], 35⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292365823762 309237645312 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 31945 (mod 32768): B = 301472706322 (mod 309237645312), clock 35, endpoint 1133077151 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨301472706322, 309237645312⟩, 35, [], 35⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301472706322 309237645312 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 32387 (mod 32768): B = 305643941650 (mod 309237645312), clock 35, endpoint 3446263883 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨305643941650, 309237645312⟩, 35, [], 35⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305643941650 309237645312 :=
  path (face J) hinv route114 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth15
