import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 N: 2278 of 34173 merged classes

Row (2,14) is `B = 1863442 + 9437184 n` (mali's V J map n-70e7a5cbda).
Depth <= 22 merged classes were formalized separately
(through UnifiedMergedRow14Depth22 n-03dff6de46 and earlier batches);
these are the minimal equal-clock merged classes at depth 23,
excluding largest subclasses:
n mod 8388608: 96, 107, 274, 308, ... (full list in summary.json).
Arms `B` and `9B-1` meet at equal clock 43, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 34173/8388608 of row parameter,
pairwise disjoint, disjoint from depth <= 22 classes and from mali's
largest paid row-14 class `n = 5 (mod 16)` (excluded largest
subclasses: 2571 residues, full list in summary.json). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow14Depth23N
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 7280892 (mod 8388608): B = 68711119351570 (mod 79164837199872), clock 43, endpoint 245134712279 + 282429536481 z. -/
def route0 : Chain :=
  ⟨⟨68711119351570, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68711119351570 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 7280950 (mod 8388608): B = 68711666708242 (mod 79164837199872), clock 43, endpoint 81712221680 + 94143178827 z. -/
def route1 : Chain :=
  ⟨⟨68711666708242, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68711666708242 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 7281043 (mod 8388608): B = 68712544366354 (mod 79164837199872), clock 43, endpoint 245139796181 + 282429536481 z. -/
def route2 : Chain :=
  ⟨⟨68712544366354, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68712544366354 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 7281914 (mod 8388608): B = 68720764153618 (mod 79164837199872), clock 43, endpoint 27241013468 + 31381059609 z. -/
def route3 : Chain :=
  ⟨⟨68720764153618, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68720764153618 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 7282333 (mod 8388608): B = 68724718333714 (mod 79164837199872), clock 43, endpoint 9080860304 + 10460353203 z. -/
def route4 : Chain :=
  ⟨⟨68724718333714, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68724718333714 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 7282850 (mod 8388608): B = 68729597357842 (mod 79164837199872), clock 43, endpoint 27244514963 + 31381059609 z. -/
def route5 : Chain :=
  ⟨⟨68729597357842, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68729597357842 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 7284163 (mod 8388608): B = 68741988380434 (mod 79164837199872), clock 43, endpoint 735734523122 + 847288609443 z. -/
def route6 : Chain :=
  ⟨⟨68741988380434, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68741988380434 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 7284346 (mod 8388608): B = 68743715385106 (mod 79164837199872), clock 43, endpoint 27250111370 + 31381059609 z. -/
def route7 : Chain :=
  ⟨⟨68743715385106, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68743715385106 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 7284696 (mod 8388608): B = 68747018399506 (mod 79164837199872), clock 43, endpoint 27251420690 + 31381059609 z. -/
def route8 : Chain :=
  ⟨⟨68747018399506, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68747018399506 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 7284720 (mod 8388608): B = 68747244891922 (mod 79164837199872), clock 43, endpoint 735790782725 + 847288609443 z. -/
def route9 : Chain :=
  ⟨⟨68747244891922, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68747244891922 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 7284894 (mod 8388608): B = 68748886961938 (mod 79164837199872), clock 43, endpoint 735808357538 + 847288609443 z. -/
def route10 : Chain :=
  ⟨⟨68748886961938, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68748886961938 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 7285089 (mod 8388608): B = 68750727212818 (mod 79164837199872), clock 43, endpoint 81758672606 + 94143178827 z. -/
def route11 : Chain :=
  ⟨⟨68750727212818, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68750727212818 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 7285214 (mod 8388608): B = 68751906860818 (mod 79164837199872), clock 43, endpoint 735840679034 + 847288609443 z. -/
def route12 : Chain :=
  ⟨⟨68751906860818, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68751906860818 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 7285218 (mod 8388608): B = 68751944609554 (mod 79164837199872), clock 43, endpoint 27253373447 + 31381059609 z. -/
def route13 : Chain :=
  ⟨⟨68751944609554, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68751944609554 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 7285578 (mod 8388608): B = 68755341995794 (mod 79164837199872), clock 43, endpoint 81764160527 + 94143178827 z. -/
def route14 : Chain :=
  ⟨⟨68755341995794, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68755341995794 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 7285906 (mod 8388608): B = 68758437392146 (mod 79164837199872), clock 43, endpoint 2207731722815 + 2541865828329 z. -/
def route15 : Chain :=
  ⟨⟨68758437392146, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68758437392146 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 7286030 (mod 8388608): B = 68759607602962 (mod 79164837199872), clock 43, endpoint 81769233206 + 94143178827 z. -/
def route16 : Chain :=
  ⟨⟨68759607602962, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68759607602962 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 7286084 (mod 8388608): B = 68760117210898 (mod 79164837199872), clock 43, endpoint 735928553099 + 847288609443 z. -/
def route17 : Chain :=
  ⟨⟨68760117210898, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68760117210898 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 7286135 (mod 8388608): B = 68760598507282 (mod 79164837199872), clock 43, endpoint 81770411594 + 94143178827 z. -/
def route18 : Chain :=
  ⟨⟨68760598507282, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68760598507282 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7286305 (mod 8388608): B = 68762202828562 (mod 79164837199872), clock 43, endpoint 735950875133 + 847288609443 z. -/
def route19 : Chain :=
  ⟨⟨68762202828562, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68762202828562 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7286367 (mod 8388608): B = 68762787933970 (mod 79164837199872), clock 43, endpoint 27257671757 + 31381059609 z. -/
def route20 : Chain :=
  ⟨⟨68762787933970, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68762787933970 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7286477 (mod 8388608): B = 68763826024210 (mod 79164837199872), clock 43, endpoint 9086027753 + 10460353203 z. -/
def route21 : Chain :=
  ⟨⟨68763826024210, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68763826024210 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 7286567 (mod 8388608): B = 68764675370770 (mod 79164837199872), clock 43, endpoint 245325779453 + 282429536481 z. -/
def route22 : Chain :=
  ⟨⟨68764675370770, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68764675370770 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 7286657 (mod 8388608): B = 68765524717330 (mod 79164837199872), clock 43, endpoint 81776269865 + 94143178827 z. -/
def route23 : Chain :=
  ⟨⟨68765524717330, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68765524717330 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7286830 (mod 8388608): B = 68767157350162 (mod 79164837199872), clock 43, endpoint 81778211399 + 94143178827 z. -/
def route24 : Chain :=
  ⟨⟨68767157350162, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68767157350162 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7287410 (mod 8388608): B = 68772630916882 (mod 79164837199872), clock 43, endpoint 3029063726 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨68772630916882, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68772630916882 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7287419 (mod 8388608): B = 68772715851538 (mod 79164837199872), clock 43, endpoint 736063394339 + 847288609443 z. -/
def route26 : Chain :=
  ⟨⟨68772715851538, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68772715851538 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7287531 (mod 8388608): B = 68773772816146 (mod 79164837199872), clock 43, endpoint 736074706862 + 847288609443 z. -/
def route27 : Chain :=
  ⟨⟨68773772816146, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68773772816146 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7287634 (mod 8388608): B = 68774744846098 (mod 79164837199872), clock 43, endpoint 81787234484 + 94143178827 z. -/
def route28 : Chain :=
  ⟨⟨68774744846098, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68774744846098 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7287723 (mod 8388608): B = 68775584755474 (mod 79164837199872), clock 43, endpoint 27262744436 + 31381059609 z. -/
def route29 : Chain :=
  ⟨⟨68775584755474, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68775584755474 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7287767 (mod 8388608): B = 68775999991570 (mod 79164837199872), clock 43, endpoint 736098543965 + 847288609443 z. -/
def route30 : Chain :=
  ⟨⟨68775999991570, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68775999991570 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7288218 (mod 8388608): B = 68780256161554 (mod 79164837199872), clock 43, endpoint 245381365691 + 282429536481 z. -/
def route31 : Chain :=
  ⟨⟨68780256161554, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68780256161554 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7288605 (mod 8388608): B = 68783908351762 (mod 79164837199872), clock 43, endpoint 81798131765 + 94143178827 z. -/
def route32 : Chain :=
  ⟨⟨68783908351762, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68783908351762 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7288771 (mod 8388608): B = 68785474924306 (mod 79164837199872), clock 43, endpoint 245399984219 + 282429536481 z. -/
def route33 : Chain :=
  ⟨⟨68785474924306, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68785474924306 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7288961 (mod 8388608): B = 68787267989266 (mod 79164837199872), clock 43, endpoint 81802127063 + 94143178827 z. -/
def route34 : Chain :=
  ⟨⟨68787267989266, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68787267989266 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7289960 (mod 8388608): B = 68796695736082 (mod 79164837199872), clock 43, endpoint 736320047213 + 847288609443 z. -/
def route35 : Chain :=
  ⟨⟨68796695736082, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68796695736082 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7290002 (mod 8388608): B = 68797092097810 (mod 79164837199872), clock 43, endpoint 81813809936 + 94143178827 z. -/
def route36 : Chain :=
  ⟨⟨68797092097810, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68797092097810 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7290591 (mod 8388608): B = 68802650599186 (mod 79164837199872), clock 43, endpoint 81820420130 + 94143178827 z. -/
def route37 : Chain :=
  ⟨⟨68802650599186, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68802650599186 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7290623 (mod 8388608): B = 68802952589074 (mod 79164837199872), clock 43, endpoint 736387013315 + 847288609443 z. -/
def route38 : Chain :=
  ⟨⟨68802952589074, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68802952589074 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 7290779 (mod 8388608): B = 68804424789778 (mod 79164837199872), clock 43, endpoint 245467590014 + 282429536481 z. -/
def route39 : Chain :=
  ⟨⟨68804424789778, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68804424789778 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7290812 (mod 8388608): B = 68804736216850 (mod 79164837199872), clock 43, endpoint 736406103194 + 847288609443 z. -/
def route40 : Chain :=
  ⟨⟨68804736216850, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68804736216850 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7291053 (mod 8388608): B = 68807010578194 (mod 79164837199872), clock 43, endpoint 81825605036 + 94143178827 z. -/
def route41 : Chain :=
  ⟨⟨68807010578194, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68807010578194 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 7291300 (mod 8388608): B = 68809341562642 (mod 79164837199872), clock 43, endpoint 2209366180424 + 2541865828329 z. -/
def route42 : Chain :=
  ⟨⟨68809341562642, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68809341562642 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7291615 (mod 8388608): B = 68812314275602 (mod 79164837199872), clock 43, endpoint 245495736650 + 282429536481 z. -/
def route43 : Chain :=
  ⟨⟨68812314275602, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68812314275602 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7291738 (mod 8388608): B = 68813475049234 (mod 79164837199872), clock 43, endpoint 81833292614 + 94143178827 z. -/
def route44 : Chain :=
  ⟨⟨68813475049234, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68813475049234 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7291998 (mod 8388608): B = 68815928717074 (mod 79164837199872), clock 43, endpoint 245508631580 + 282429536481 z. -/
def route45 : Chain :=
  ⟨⟨68815928717074, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68815928717074 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7292295 (mod 8388608): B = 68818731560722 (mod 79164837199872), clock 43, endpoint 81839543681 + 94143178827 z. -/
def route46 : Chain :=
  ⟨⟨68818731560722, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68818731560722 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7292624 (mod 8388608): B = 68821836394258 (mod 79164837199872), clock 43, endpoint 245529707888 + 282429536481 z. -/
def route47 : Chain :=
  ⟨⟨68821836394258, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68821836394258 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7292666 (mod 8388608): B = 68822232755986 (mod 79164837199872), clock 43, endpoint 27281235773 + 31381059609 z. -/
def route48 : Chain :=
  ⟨⟨68822232755986, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68822232755986 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7292820 (mod 8388608): B = 68823686082322 (mod 79164837199872), clock 43, endpoint 2209826761733 + 2541865828329 z. -/
def route49 : Chain :=
  ⟨⟨68823686082322, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68823686082322 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7293167 (mod 8388608): B = 68826960785170 (mod 79164837199872), clock 43, endpoint 81849329912 + 94143178827 z. -/
def route50 : Chain :=
  ⟨⟨68826960785170, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68826960785170 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7293543 (mod 8388608): B = 68830509166354 (mod 79164837199872), clock 43, endpoint 9094838852 + 10460353203 z. -/
def route51 : Chain :=
  ⟨⟨68830509166354, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68830509166354 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7293821 (mod 8388608): B = 68833132703506 (mod 79164837199872), clock 43, endpoint 27285556529 + 31381059609 z. -/
def route52 : Chain :=
  ⟨⟨68833132703506, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68833132703506 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 7294025 (mod 8388608): B = 68835057889042 (mod 79164837199872), clock 43, endpoint 27286319675 + 31381059609 z. -/
def route53 : Chain :=
  ⟨⟨68835057889042, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68835057889042 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 7294095 (mod 8388608): B = 68835718491922 (mod 79164837199872), clock 43, endpoint 27286581539 + 31381059609 z. -/
def route54 : Chain :=
  ⟨⟨68835718491922, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68835718491922 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 7294523 (mod 8388608): B = 68839757606674 (mod 79164837199872), clock 43, endpoint 81864547949 + 94143178827 z. -/
def route55 : Chain :=
  ⟨⟨68839757606674, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68839757606674 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7294590 (mod 8388608): B = 68840389898002 (mod 79164837199872), clock 43, endpoint 736787698850 + 847288609443 z. -/
def route56 : Chain :=
  ⟨⟨68840389898002, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68840389898002 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7294625 (mod 8388608): B = 68840720199442 (mod 79164837199872), clock 43, endpoint 736791234014 + 847288609443 z. -/
def route57 : Chain :=
  ⟨⟨68840720199442, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68840720199442 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 7294640 (mod 8388608): B = 68840861757202 (mod 79164837199872), clock 43, endpoint 736792749083 + 847288609443 z. -/
def route58 : Chain :=
  ⟨⟨68840861757202, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68840861757202 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 7295184 (mod 8388608): B = 68845995585298 (mod 79164837199872), clock 43, endpoint 81871966181 + 94143178827 z. -/
def route59 : Chain :=
  ⟨⟨68845995585298, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68845995585298 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 7295228 (mod 8388608): B = 68846410821394 (mod 79164837199872), clock 43, endpoint 736852139831 + 847288609443 z. -/
def route60 : Chain :=
  ⟨⟨68846410821394, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68846410821394 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 7295305 (mod 8388608): B = 68847137484562 (mod 79164837199872), clock 43, endpoint 245619972398 + 282429536481 z. -/
def route61 : Chain :=
  ⟨⟨68847137484562, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68847137484562 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 7295664 (mod 8388608): B = 68850525433618 (mod 79164837199872), clock 43, endpoint 245632059290 + 282429536481 z. -/
def route62 : Chain :=
  ⟨⟨68850525433618, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68850525433618 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 7295931 (mod 8388608): B = 68853045161746 (mod 79164837199872), clock 43, endpoint 245641048706 + 282429536481 z. -/
def route63 : Chain :=
  ⟨⟨68853045161746, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68853045161746 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 7295990 (mod 8388608): B = 68853601955602 (mod 79164837199872), clock 43, endpoint 736929105392 + 847288609443 z. -/
def route64 : Chain :=
  ⟨⟨68853601955602, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68853601955602 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 7296183 (mod 8388608): B = 68855423332114 (mod 79164837199872), clock 43, endpoint 27294392567 + 31381059609 z. -/
def route65 : Chain :=
  ⟨⟨68855423332114, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68855423332114 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 7296361 (mod 8388608): B = 68857103150866 (mod 79164837199872), clock 43, endpoint 27295058450 + 31381059609 z. -/
def route66 : Chain :=
  ⟨⟨68857103150866, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68857103150866 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 7296534 (mod 8388608): B = 68858735783698 (mod 79164837199872), clock 43, endpoint 245661350645 + 282429536481 z. -/
def route67 : Chain :=
  ⟨⟨68858735783698, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68858735783698 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 7296775 (mod 8388608): B = 68861010145042 (mod 79164837199872), clock 43, endpoint 27296607188 + 31381059609 z. -/
def route68 : Chain :=
  ⟨⟨68861010145042, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68861010145042 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7296990 (mod 8388608): B = 68863039139602 (mod 79164837199872), clock 43, endpoint 2211090330194 + 2541865828329 z. -/
def route69 : Chain :=
  ⟨⟨68863039139602, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68863039139602 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7297335 (mod 8388608): B = 68866294968082 (mod 79164837199872), clock 43, endpoint 27298702100 + 31381059609 z. -/
def route70 : Chain :=
  ⟨⟨68866294968082, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68866294968082 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7297392 (mod 8388608): B = 68866832887570 (mod 79164837199872), clock 43, endpoint 2211212141831 + 2541865828329 z. -/
def route71 : Chain :=
  ⟨⟨68866832887570, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68866832887570 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7297647 (mod 8388608): B = 68869239369490 (mod 79164837199872), clock 43, endpoint 27299869265 + 31381059609 z. -/
def route72 : Chain :=
  ⟨⟨68869239369490, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68869239369490 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 7297822 (mod 8388608): B = 68870890876690 (mod 79164837199872), clock 43, endpoint 245704715318 + 282429536481 z. -/
def route73 : Chain :=
  ⟨⟨68870890876690, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68870890876690 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 7298176 (mod 8388608): B = 68874231639826 (mod 79164837199872), clock 43, endpoint 737149901609 + 847288609443 z. -/
def route74 : Chain :=
  ⟨⟨68874231639826, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68874231639826 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 7298242 (mod 8388608): B = 68874854493970 (mod 79164837199872), clock 43, endpoint 27302095109 + 31381059609 z. -/
def route75 : Chain :=
  ⟨⟨68874854493970, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68874854493970 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 7298512 (mod 8388608): B = 68877402533650 (mod 79164837199872), clock 43, endpoint 737183839178 + 847288609443 z. -/
def route76 : Chain :=
  ⟨⟨68877402533650, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68877402533650 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 7298522 (mod 8388608): B = 68877496905490 (mod 79164837199872), clock 43, endpoint 245728283075 + 282429536481 z. -/
def route77 : Chain :=
  ⟨⟨68877496905490, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68877496905490 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 7298526 (mod 8388608): B = 68877534654226 (mod 79164837199872), clock 43, endpoint 81909472583 + 94143178827 z. -/
def route78 : Chain :=
  ⟨⟨68877534654226, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68877534654226 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 7298841 (mod 8388608): B = 68880507367186 (mod 79164837199872), clock 43, endpoint 81913007747 + 94143178827 z. -/
def route79 : Chain :=
  ⟨⟨68880507367186, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68880507367186 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 7298874 (mod 8388608): B = 68880818794258 (mod 79164837199872), clock 43, endpoint 81913378097 + 94143178827 z. -/
def route80 : Chain :=
  ⟨⟨68880818794258, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68880818794258 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 7298944 (mod 8388608): B = 68881479397138 (mod 79164837199872), clock 43, endpoint 81914163689 + 94143178827 z. -/
def route81 : Chain :=
  ⟨⟨68881479397138, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68881479397138 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 7298971 (mod 8388608): B = 68881734201106 (mod 79164837199872), clock 43, endpoint 245743400108 + 282429536481 z. -/
def route82 : Chain :=
  ⟨⟨68881734201106, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68881734201106 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 7299006 (mod 8388608): B = 68882064502546 (mod 79164837199872), clock 43, endpoint 27304953167 + 31381059609 z. -/
def route83 : Chain :=
  ⟨⟨68882064502546, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68882064502546 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 7299118 (mod 8388608): B = 68883121467154 (mod 79164837199872), clock 43, endpoint 81916116446 + 94143178827 z. -/
def route84 : Chain :=
  ⟨⟨68883121467154, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68883121467154 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 7299169 (mod 8388608): B = 68883602763538 (mod 79164837199872), clock 43, endpoint 2211750597755 + 2541865828329 z. -/
def route85 : Chain :=
  ⟨⟨68883602763538, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68883602763538 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 7299177 (mod 8388608): B = 68883678261010 (mod 79164837199872), clock 43, endpoint 9101864288 + 10460353203 z. -/
def route86 : Chain :=
  ⟨⟨68883678261010, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68883678261010 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 7299574 (mod 8388608): B = 68887424823058 (mod 79164837199872), clock 43, endpoint 245763702047 + 282429536481 z. -/
def route87 : Chain :=
  ⟨⟨68887424823058, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68887424823058 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 7299707 (mod 8388608): B = 68888679968530 (mod 79164837199872), clock 43, endpoint 6635740857860 + 7625597484987 z. -/
def route88 : Chain :=
  ⟨⟨68888679968530, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68888679968530 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 7299988 (mod 8388608): B = 68891331817234 (mod 79164837199872), clock 43, endpoint 81925880231 + 94143178827 z. -/
def route89 : Chain :=
  ⟨⟨68891331817234, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68891331817234 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 7300711 (mod 8388608): B = 68898154901266 (mod 79164837199872), clock 43, endpoint 3034592381 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨68898154901266, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68898154901266 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 7300910 (mod 8388608): B = 68900032900882 (mod 79164837199872), clock 43, endpoint 245808682796 + 282429536481 z. -/
def route91 : Chain :=
  ⟨⟨68900032900882, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68900032900882 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 7300961 (mod 8388608): B = 68900514197266 (mod 79164837199872), clock 43, endpoint 737431199624 + 847288609443 z. -/
def route92 : Chain :=
  ⟨⟨68900514197266, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68900514197266 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 7302065 (mod 8388608): B = 68910932848402 (mod 79164837199872), clock 43, endpoint 27316396622 + 31381059609 z. -/
def route93 : Chain :=
  ⟨⟨68910932848402, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68910932848402 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 7302104 (mod 8388608): B = 68911300898578 (mod 79164837199872), clock 43, endpoint 245848882655 + 282429536481 z. -/
def route94 : Chain :=
  ⟨⟨68911300898578, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68911300898578 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 7302615 (mod 8388608): B = 68916123299602 (mod 79164837199872), clock 43, endpoint 245866087118 + 282429536481 z. -/
def route95 : Chain :=
  ⟨⟨68916123299602, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68916123299602 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 7302974 (mod 8388608): B = 68919511248658 (mod 79164837199872), clock 43, endpoint 245878174010 + 282429536481 z. -/
def route96 : Chain :=
  ⟨⟨68919511248658, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68919511248658 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 7303265 (mod 8388608): B = 68922257469202 (mod 79164837199872), clock 43, endpoint 81962657156 + 94143178827 z. -/
def route97 : Chain :=
  ⟨⟨68922257469202, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68922257469202 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 7303367 (mod 8388608): B = 68923220061970 (mod 79164837199872), clock 43, endpoint 81963801875 + 94143178827 z. -/
def route98 : Chain :=
  ⟨⟨68923220061970, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68923220061970 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 7303470 (mod 8388608): B = 68924192091922 (mod 79164837199872), clock 43, endpoint 81964957817 + 94143178827 z. -/
def route99 : Chain :=
  ⟨⟨68924192091922, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68924192091922 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 7303502 (mod 8388608): B = 68924494081810 (mod 79164837199872), clock 43, endpoint 737687852498 + 847288609443 z. -/
def route100 : Chain :=
  ⟨⟨68924494081810, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68924494081810 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 7303696 (mod 8388608): B = 68926324895506 (mod 79164837199872), clock 43, endpoint 737707447403 + 847288609443 z. -/
def route101 : Chain :=
  ⟨⟨68926324895506, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68926324895506 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 7303854 (mod 8388608): B = 68927815970578 (mod 79164837199872), clock 43, endpoint 81969267350 + 94143178827 z. -/
def route102 : Chain :=
  ⟨⟨68927815970578, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68927815970578 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 7305385 (mod 8388608): B = 68942264299282 (mod 79164837199872), clock 43, endpoint 737878044305 + 847288609443 z. -/
def route103 : Chain :=
  ⟨⟨68942264299282, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68942264299282 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 7306672 (mod 8388608): B = 68954409955090 (mod 79164837199872), clock 43, endpoint 82000893035 + 94143178827 z. -/
def route104 : Chain :=
  ⟨⟨68954409955090, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68954409955090 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 7307524 (mod 8388608): B = 68962450435858 (mod 79164837199872), clock 43, endpoint 246031364432 + 282429536481 z. -/
def route105 : Chain :=
  ⟨⟨68962450435858, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68962450435858 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 7307593 (mod 8388608): B = 68963101601554 (mod 79164837199872), clock 43, endpoint 246033687539 + 282429536481 z. -/
def route106 : Chain :=
  ⟨⟨68963101601554, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68963101601554 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 7308106 (mod 8388608): B = 68967942876946 (mod 79164837199872), clock 43, endpoint 82016986448 + 94143178827 z. -/
def route107 : Chain :=
  ⟨⟨68967942876946, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68967942876946 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 7308240 (mod 8388608): B = 68969207459602 (mod 79164837199872), clock 43, endpoint 82018490294 + 94143178827 z. -/
def route108 : Chain :=
  ⟨⟨68969207459602, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68969207459602 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 7308275 (mod 8388608): B = 68969537761042 (mod 79164837199872), clock 43, endpoint 82018883090 + 94143178827 z. -/
def route109 : Chain :=
  ⟨⟨68969537761042, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68969537761042 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 7308383 (mod 8388608): B = 68970556976914 (mod 79164837199872), clock 43, endpoint 82020095147 + 94143178827 z. -/
def route110 : Chain :=
  ⟨⟨68970556976914, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68970556976914 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 7308672 (mod 8388608): B = 68973284323090 (mod 79164837199872), clock 43, endpoint 246070015553 + 282429536481 z. -/
def route111 : Chain :=
  ⟨⟨68973284323090, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68973284323090 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 7309074 (mod 8388608): B = 68977078071058 (mod 79164837199872), clock 43, endpoint 82027850060 + 94143178827 z. -/
def route112 : Chain :=
  ⟨⟨68977078071058, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68977078071058 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 7309136 (mod 8388608): B = 68977663176466 (mod 79164837199872), clock 43, endpoint 246085637609 + 282429536481 z. -/
def route113 : Chain :=
  ⟨⟨68977663176466, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68977663176466 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 7309160 (mod 8388608): B = 68977889668882 (mod 79164837199872), clock 43, endpoint 246086445647 + 282429536481 z. -/
def route114 : Chain :=
  ⟨⟨68977889668882, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68977889668882 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 7309739 (mod 8388608): B = 68983353798418 (mod 79164837199872), clock 43, endpoint 82035313184 + 94143178827 z. -/
def route115 : Chain :=
  ⟨⟨68983353798418, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68983353798418 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 7310119 (mod 8388608): B = 68986939928338 (mod 79164837199872), clock 43, endpoint 82039577825 + 94143178827 z. -/
def route116 : Chain :=
  ⟨⟨68986939928338, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68986939928338 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 7310938 (mod 8388608): B = 68994668982034 (mod 79164837199872), clock 43, endpoint 246146307749 + 282429536481 z. -/
def route117 : Chain :=
  ⟨⟨68994668982034, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68994668982034 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 7311066 (mod 8388608): B = 68995876941586 (mod 79164837199872), clock 43, endpoint 82050205763 + 94143178827 z. -/
def route118 : Chain :=
  ⟨⟨68995876941586, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68995876941586 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 7311120 (mod 8388608): B = 68996386549522 (mod 79164837199872), clock 43, endpoint 246152435366 + 282429536481 z. -/
def route119 : Chain :=
  ⟨⟨68996386549522, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68996386549522 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 7311474 (mod 8388608): B = 68999727312658 (mod 79164837199872), clock 43, endpoint 738493061753 + 847288609443 z. -/
def route120 : Chain :=
  ⟨⟨68999727312658, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68999727312658 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 7311617 (mod 8388608): B = 69001076829970 (mod 79164837199872), clock 43, endpoint 82056389492 + 94143178827 z. -/
def route121 : Chain :=
  ⟨⟨69001076829970, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69001076829970 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 7311849 (mod 8388608): B = 69003266256658 (mod 79164837199872), clock 43, endpoint 27352997723 + 31381059609 z. -/
def route122 : Chain :=
  ⟨⟨69003266256658, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69003266256658 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 7311894 (mod 8388608): B = 69003690929938 (mod 79164837199872), clock 43, endpoint 82059498191 + 94143178827 z. -/
def route123 : Chain :=
  ⟨⟨69003690929938, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69003690929938 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 7312430 (mod 8388608): B = 69008749260562 (mod 79164837199872), clock 43, endpoint 738589622219 + 847288609443 z. -/
def route124 : Chain :=
  ⟨⟨69008749260562, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69008749260562 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 7312582 (mod 8388608): B = 69010183712530 (mod 79164837199872), clock 43, endpoint 246201658310 + 282429536481 z. -/
def route125 : Chain :=
  ⟨⟨69010183712530, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69010183712530 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 7312607 (mod 8388608): B = 69010419642130 (mod 79164837199872), clock 43, endpoint 246202500017 + 282429536481 z. -/
def route126 : Chain :=
  ⟨⟨69010419642130, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69010419642130 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 7313352 (mod 8388608): B = 69017450344210 (mod 79164837199872), clock 43, endpoint 246227582843 + 282429536481 z. -/
def route127 : Chain :=
  ⟨⟨69017450344210, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69017450344210 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 7313529 (mod 8388608): B = 69019120725778 (mod 79164837199872), clock 43, endpoint 27359282459 + 31381059609 z. -/
def route128 : Chain :=
  ⟨⟨69019120725778, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69019120725778 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 7313812 (mod 8388608): B = 69021791448850 (mod 79164837199872), clock 43, endpoint 246243070226 + 282429536481 z. -/
def route129 : Chain :=
  ⟨⟨69021791448850, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69021791448850 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 7314030 (mod 8388608): B = 69023848754962 (mod 79164837199872), clock 43, endpoint 738751229696 + 847288609443 z. -/
def route130 : Chain :=
  ⟨⟨69023848754962, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69023848754962 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 7314287 (mod 8388608): B = 69026274111250 (mod 79164837199872), clock 43, endpoint 27362118071 + 31381059609 z. -/
def route131 : Chain :=
  ⟨⟨69026274111250, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69026274111250 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 7314369 (mod 8388608): B = 69027047960338 (mod 79164837199872), clock 43, endpoint 246261823427 + 282429536481 z. -/
def route132 : Chain :=
  ⟨⟨69027047960338, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69027047960338 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 7314620 (mod 8388608): B = 69029416693522 (mod 79164837199872), clock 43, endpoint 2216432467358 + 2541865828329 z. -/
def route133 : Chain :=
  ⟨⟨69029416693522, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69029416693522 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 7314637 (mod 8388608): B = 69029577125650 (mod 79164837199872), clock 43, endpoint 27363427391 + 31381059609 z. -/
def route134 : Chain :=
  ⟨⟨69029577125650, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69029577125650 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 7314738 (mod 8388608): B = 69030530281234 (mod 79164837199872), clock 43, endpoint 738822741005 + 847288609443 z. -/
def route135 : Chain :=
  ⟨⟨69030530281234, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69030530281234 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 7315051 (mod 8388608): B = 69033484119826 (mod 79164837199872), clock 43, endpoint 27364976129 + 31381059609 z. -/
def route136 : Chain :=
  ⟨⟨69033484119826, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69033484119826 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 7315286 (mod 8388608): B = 69035701858066 (mod 79164837199872), clock 43, endpoint 246292697189 + 282429536481 z. -/
def route137 : Chain :=
  ⟨⟨69035701858066, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69035701858066 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 7316359 (mod 8388608): B = 69045827956498 (mod 79164837199872), clock 43, endpoint 738986469581 + 847288609443 z. -/
def route138 : Chain :=
  ⟨⟨69045827956498, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69045827956498 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 7316435 (mod 8388608): B = 69046545182482 (mod 79164837199872), clock 43, endpoint 246331381979 + 282429536481 z. -/
def route139 : Chain :=
  ⟨⟨69046545182482, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69046545182482 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 7316556 (mod 8388608): B = 69047687081746 (mod 79164837199872), clock 43, endpoint 739006367501 + 847288609443 z. -/
def route140 : Chain :=
  ⟨⟨69047687081746, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69047687081746 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 7316698 (mod 8388608): B = 69049027161874 (mod 79164837199872), clock 43, endpoint 82113412241 + 94143178827 z. -/
def route141 : Chain :=
  ⟨⟨69049027161874, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69049027161874 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 7316958 (mod 8388608): B = 69051480829714 (mod 79164837199872), clock 43, endpoint 246348990461 + 282429536481 z. -/
def route142 : Chain :=
  ⟨⟨69051480829714, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69051480829714 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 7317277 (mod 8388608): B = 69054491291410 (mod 79164837199872), clock 43, endpoint 739079191871 + 847288609443 z. -/
def route143 : Chain :=
  ⟨⟨69054491291410, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69054491291410 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 7317483 (mod 8388608): B = 69056435351314 (mod 79164837199872), clock 43, endpoint 246366666281 + 282429536481 z. -/
def route144 : Chain :=
  ⟨⟨69056435351314, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69056435351314 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 7317550 (mod 8388608): B = 69057067642642 (mod 79164837199872), clock 43, endpoint 246368922050 + 282429536481 z. -/
def route145 : Chain :=
  ⟨⟨69057067642642, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69057067642642 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 7317814 (mod 8388608): B = 69059559059218 (mod 79164837199872), clock 43, endpoint 82125936821 + 94143178827 z. -/
def route146 : Chain :=
  ⟨⟨69059559059218, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69059559059218 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 7317865 (mod 8388608): B = 69060040355602 (mod 79164837199872), clock 43, endpoint 246379527542 + 282429536481 z. -/
def route147 : Chain :=
  ⟨⟨69060040355602, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69060040355602 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 7318094 (mod 8388608): B = 69062201470738 (mod 79164837199872), clock 43, endpoint 82129079189 + 94143178827 z. -/
def route148 : Chain :=
  ⟨⟨69062201470738, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69062201470738 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 7318139 (mod 8388608): B = 69062626144018 (mod 79164837199872), clock 43, endpoint 739166257898 + 847288609443 z. -/
def route149 : Chain :=
  ⟨⟨69062626144018, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69062626144018 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 7318183 (mod 8388608): B = 69063041380114 (mod 79164837199872), clock 43, endpoint 27376692671 + 31381059609 z. -/
def route150 : Chain :=
  ⟨⟨69063041380114, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69063041380114 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 7318301 (mod 8388608): B = 69064154967826 (mod 79164837199872), clock 43, endpoint 82131402296 + 94143178827 z. -/
def route151 : Chain :=
  ⟨⟨69064154967826, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69064154967826 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 7318880 (mod 8388608): B = 69069619097362 (mod 79164837199872), clock 43, endpoint 27379300088 + 31381059609 z. -/
def route152 : Chain :=
  ⟨⟨69069619097362, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69069619097362 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 7319448 (mod 8388608): B = 69074979417874 (mod 79164837199872), clock 43, endpoint 82144274780 + 94143178827 z. -/
def route153 : Chain :=
  ⟨⟨69074979417874, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69074979417874 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 7319812 (mod 8388608): B = 69078414552850 (mod 79164837199872), clock 43, endpoint 246445079573 + 282429536481 z. -/
def route154 : Chain :=
  ⟨⟨69078414552850, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69078414552850 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 7319970 (mod 8388608): B = 69079905627922 (mod 79164837199872), clock 43, endpoint 82150133051 + 94143178827 z. -/
def route155 : Chain :=
  ⟨⟨69079905627922, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69079905627922 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 7320031 (mod 8388608): B = 69080481296146 (mod 79164837199872), clock 43, endpoint 9127868627 + 10460353203 z. -/
def route156 : Chain :=
  ⟨⟨69080481296146, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69080481296146 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 7320158 (mod 8388608): B = 69081679818514 (mod 79164837199872), clock 43, endpoint 739370186333 + 847288609443 z. -/
def route157 : Chain :=
  ⟨⟨69081679818514, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69081679818514 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 7320562 (mod 8388608): B = 69085492440850 (mod 79164837199872), clock 43, endpoint 82156776914 + 94143178827 z. -/
def route158 : Chain :=
  ⟨⟨69085492440850, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69085492440850 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 7320666 (mod 8388608): B = 69086473907986 (mod 79164837199872), clock 43, endpoint 82157944079 + 94143178827 z. -/
def route159 : Chain :=
  ⟨⟨69086473907986, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69086473907986 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 7320669 (mod 8388608): B = 69086502219538 (mod 79164837199872), clock 43, endpoint 82157977748 + 94143178827 z. -/
def route160 : Chain :=
  ⟨⟨69086502219538, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69086502219538 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 7320820 (mod 8388608): B = 69087927234322 (mod 79164837199872), clock 43, endpoint 2218311154280 + 2541865828329 z. -/
def route161 : Chain :=
  ⟨⟨69087927234322, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69087927234322 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 7321560 (mod 8388608): B = 69094910750482 (mod 79164837199872), clock 43, endpoint 27389325737 + 31381059609 z. -/
def route162 : Chain :=
  ⟨⟨69094910750482, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69094910750482 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 7321584 (mod 8388608): B = 69095137242898 (mod 79164837199872), clock 43, endpoint 739514218997 + 847288609443 z. -/
def route163 : Chain :=
  ⟨⟨69095137242898, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69095137242898 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 7321735 (mod 8388608): B = 69096562257682 (mod 79164837199872), clock 43, endpoint 27389980397 + 31381059609 z. -/
def route164 : Chain :=
  ⟨⟨69096562257682, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69096562257682 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 7322300 (mod 8388608): B = 69101894266642 (mod 79164837199872), clock 43, endpoint 739586538344 + 847288609443 z. -/
def route165 : Chain :=
  ⟨⟨69101894266642, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69101894266642 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 7322875 (mod 8388608): B = 69107320647442 (mod 79164837199872), clock 43, endpoint 246548205344 + 282429536481 z. -/
def route166 : Chain :=
  ⟨⟨69107320647442, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69107320647442 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 7322887 (mod 8388608): B = 69107433893650 (mod 79164837199872), clock 43, endpoint 27394289930 + 31381059609 z. -/
def route167 : Chain :=
  ⟨⟨69107433893650, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69107433893650 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 7323222 (mod 8388608): B = 69110595350290 (mod 79164837199872), clock 43, endpoint 19971350945597 + 22876792454961 z. -/
def route168 : Chain :=
  ⟨⟨69110595350290, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69110595350290 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 7323801 (mod 8388608): B = 69116059479826 (mod 79164837199872), clock 43, endpoint 82193127374 + 94143178827 z. -/
def route169 : Chain :=
  ⟨⟨69116059479826, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69116059479826 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 7324138 (mod 8388608): B = 69119239810834 (mod 79164837199872), clock 43, endpoint 27398969813 + 31381059609 z. -/
def route170 : Chain :=
  ⟨⟨69119239810834, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69119239810834 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 7324222 (mod 8388608): B = 69120032534290 (mod 79164837199872), clock 43, endpoint 739780669325 + 847288609443 z. -/
def route171 : Chain :=
  ⟨⟨69120032534290, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69120032534290 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 7324476 (mod 8388608): B = 69122429579026 (mod 79164837199872), clock 43, endpoint 246602108171 + 282429536481 z. -/
def route172 : Chain :=
  ⟨⟨69122429579026, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69122429579026 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 7324603 (mod 8388608): B = 69123628101394 (mod 79164837199872), clock 43, endpoint 2219457456317 + 2541865828329 z. -/
def route173 : Chain :=
  ⟨⟨69123628101394, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69123628101394 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 7324762 (mod 8388608): B = 69125128613650 (mod 79164837199872), clock 43, endpoint 27401304143 + 31381059609 z. -/
def route174 : Chain :=
  ⟨⟨69125128613650, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69125128613650 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 7324895 (mod 8388608): B = 69126383759122 (mod 79164837199872), clock 43, endpoint 246616215158 + 282429536481 z. -/
def route175 : Chain :=
  ⟨⟨69126383759122, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69126383759122 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 7325921 (mod 8388608): B = 69136066309906 (mod 79164837199872), clock 43, endpoint 739952276267 + 847288609443 z. -/
def route176 : Chain :=
  ⟨⟨69136066309906, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69136066309906 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 7325946 (mod 8388608): B = 69136302239506 (mod 79164837199872), clock 43, endpoint 27405733385 + 31381059609 z. -/
def route177 : Chain :=
  ⟨⟨69136302239506, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69136302239506 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 7326147 (mod 8388608): B = 69138199113490 (mod 79164837199872), clock 43, endpoint 246658367774 + 282429536481 z. -/
def route178 : Chain :=
  ⟨⟨69138199113490, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69138199113490 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 7326396 (mod 8388608): B = 69140548972306 (mod 79164837199872), clock 43, endpoint 740000253485 + 847288609443 z. -/
def route179 : Chain :=
  ⟨⟨69140548972306, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69140548972306 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 7326439 (mod 8388608): B = 69140954771218 (mod 79164837199872), clock 43, endpoint 27407577656 + 31381059609 z. -/
def route180 : Chain :=
  ⟨⟨69140954771218, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69140954771218 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 7326697 (mod 8388608): B = 69143389564690 (mod 79164837199872), clock 43, endpoint 82225628435 + 94143178827 z. -/
def route181 : Chain :=
  ⟨⟨69143389564690, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69143389564690 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 7327143 (mod 8388608): B = 69147598548754 (mod 79164837199872), clock 43, endpoint 82230633776 + 94143178827 z. -/
def route182 : Chain :=
  ⟨⟨69147598548754, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69147598548754 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 7327146 (mod 8388608): B = 69147626860306 (mod 79164837199872), clock 43, endpoint 82230667445 + 94143178827 z. -/
def route183 : Chain :=
  ⟨⟨69147626860306, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69147626860306 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 7327665 (mod 8388608): B = 69152524758802 (mod 79164837199872), clock 43, endpoint 82236492047 + 94143178827 z. -/
def route184 : Chain :=
  ⟨⟨69152524758802, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69152524758802 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 7327828 (mod 8388608): B = 69154063019794 (mod 79164837199872), clock 43, endpoint 740144892176 + 847288609443 z. -/
def route185 : Chain :=
  ⟨⟨69154063019794, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69154063019794 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 7328380 (mod 8388608): B = 69159272345362 (mod 79164837199872), clock 43, endpoint 740200646756 + 847288609443 z. -/
def route186 : Chain :=
  ⟨⟨69159272345362, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69159272345362 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 7328740 (mod 8388608): B = 69162669731602 (mod 79164837199872), clock 43, endpoint 740237008439 + 847288609443 z. -/
def route187 : Chain :=
  ⟨⟨69162669731602, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69162669731602 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 7328851 (mod 8388608): B = 69163717259026 (mod 79164837199872), clock 43, endpoint 246749406653 + 282429536481 z. -/
def route188 : Chain :=
  ⟨⟨69163717259026, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69163717259026 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 7329222 (mod 8388608): B = 69167218454290 (mod 79164837199872), clock 43, endpoint 246761897564 + 282429536481 z. -/
def route189 : Chain :=
  ⟨⟨69167218454290, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69167218454290 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 7329750 (mod 8388608): B = 69172201287442 (mod 79164837199872), clock 43, endpoint 740339023160 + 847288609443 z. -/
def route190 : Chain :=
  ⟨⟨69172201287442, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69172201287442 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 7329788 (mod 8388608): B = 69172559900434 (mod 79164837199872), clock 43, endpoint 82260317927 + 94143178827 z. -/
def route191 : Chain :=
  ⟨⟨69172559900434, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69172559900434 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 7330057 (mod 8388608): B = 69175098502930 (mod 79164837199872), clock 43, endpoint 9140370761 + 10460353203 z. -/
def route192 : Chain :=
  ⟨⟨69175098502930, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69175098502930 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 7330098 (mod 8388608): B = 69175485427474 (mod 79164837199872), clock 43, endpoint 740374172786 + 847288609443 z. -/
def route193 : Chain :=
  ⟨⟨69175485427474, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69175485427474 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 7330159 (mod 8388608): B = 69176061095698 (mod 79164837199872), clock 43, endpoint 3046832651 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨69176061095698, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69176061095698 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 7330290 (mod 8388608): B = 69177297366802 (mod 79164837199872), clock 43, endpoint 246797855228 + 282429536481 z. -/
def route195 : Chain :=
  ⟨⟨69177297366802, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69177297366802 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 7330318 (mod 8388608): B = 69177561607954 (mod 79164837199872), clock 43, endpoint 740396393813 + 847288609443 z. -/
def route196 : Chain :=
  ⟨⟨69177561607954, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69177561607954 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 7330778 (mod 8388608): B = 69181902712594 (mod 79164837199872), clock 43, endpoint 246814285322 + 282429536481 z. -/
def route197 : Chain :=
  ⟨⟨69181902712594, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69181902712594 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 7330927 (mod 8388608): B = 69183308853010 (mod 79164837199872), clock 43, endpoint 27424366877 + 31381059609 z. -/
def route198 : Chain :=
  ⟨⟨69183308853010, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69183308853010 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 7331067 (mod 8388608): B = 69184630058770 (mod 79164837199872), clock 43, endpoint 246824015438 + 282429536481 z. -/
def route199 : Chain :=
  ⟨⟨69184630058770, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69184630058770 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 7331242 (mod 8388608): B = 69186281565970 (mod 79164837199872), clock 43, endpoint 27425545265 + 31381059609 z. -/
def route200 : Chain :=
  ⟨⟨69186281565970, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69186281565970 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 7331551 (mod 8388608): B = 69189197655826 (mod 79164837199872), clock 43, endpoint 27426701207 + 31381059609 z. -/
def route201 : Chain :=
  ⟨⟨69189197655826, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69189197655826 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 7331613 (mod 8388608): B = 69189782761234 (mod 79164837199872), clock 43, endpoint 246842398289 + 282429536481 z. -/
def route202 : Chain :=
  ⟨⟨69189782761234, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69189782761234 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 7331761 (mod 8388608): B = 69191179464466 (mod 79164837199872), clock 43, endpoint 27427486799 + 31381059609 z. -/
def route203 : Chain :=
  ⟨⟨69191179464466, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69191179464466 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 7331888 (mod 8388608): B = 69192377986834 (mod 79164837199872), clock 43, endpoint 6664994740343 + 7625597484987 z. -/
def route204 : Chain :=
  ⟨⟨69192377986834, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69192377986834 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 7332026 (mod 8388608): B = 69193680318226 (mod 79164837199872), clock 43, endpoint 82285434422 + 94143178827 z. -/
def route205 : Chain :=
  ⟨⟨69193680318226, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69193680318226 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 7332449 (mod 8388608): B = 69197672247058 (mod 79164837199872), clock 43, endpoint 246870544925 + 282429536481 z. -/
def route206 : Chain :=
  ⟨⟨69197672247058, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69197672247058 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 7332816 (mod 8388608): B = 69201135693586 (mod 79164837199872), clock 43, endpoint 82294300388 + 94143178827 z. -/
def route207 : Chain :=
  ⟨⟨69201135693586, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69201135693586 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 7332830 (mod 8388608): B = 69201267814162 (mod 79164837199872), clock 43, endpoint 2221950352655 + 2541865828329 z. -/
def route208 : Chain :=
  ⟨⟨69201267814162, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69201267814162 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 7333129 (mod 8388608): B = 69204089532178 (mod 79164837199872), clock 43, endpoint 82297813106 + 94143178827 z. -/
def route209 : Chain :=
  ⟨⟨69204089532178, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69204089532178 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 7333303 (mod 8388608): B = 69205731602194 (mod 79164837199872), clock 43, endpoint 82299765863 + 94143178827 z. -/
def route210 : Chain :=
  ⟨⟨69205731602194, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69205731602194 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 7334217 (mod 8388608): B = 69214357188370 (mod 79164837199872), clock 43, endpoint 740790211034 + 847288609443 z. -/
def route211 : Chain :=
  ⟨⟨69214357188370, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69214357188370 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 7334303 (mod 8388608): B = 69215168786194 (mod 79164837199872), clock 43, endpoint 3048555134 + 3486784401 z. -/
def route212 : Chain :=
  ⟨⟨69215168786194, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69215168786194 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 7334441 (mod 8388608): B = 69216471117586 (mod 79164837199872), clock 43, endpoint 27437512448 + 31381059609 z. -/
def route213 : Chain :=
  ⟨⟨69216471117586, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69216471117586 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 7334823 (mod 8388608): B = 69220076121874 (mod 79164837199872), clock 43, endpoint 27438941477 + 31381059609 z. -/
def route214 : Chain :=
  ⟨⟨69220076121874, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69220076121874 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 7335167 (mod 8388608): B = 69223322513170 (mod 79164837199872), clock 43, endpoint 246962055161 + 282429536481 z. -/
def route215 : Chain :=
  ⟨⟨69223322513170, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69223322513170 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 7335426 (mod 8388608): B = 69225766743826 (mod 79164837199872), clock 43, endpoint 82323591743 + 94143178827 z. -/
def route216 : Chain :=
  ⟨⟨69225766743826, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69225766743826 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 7335582 (mod 8388608): B = 69227238944530 (mod 79164837199872), clock 43, endpoint 740928082412 + 847288609443 z. -/
def route217 : Chain :=
  ⟨⟨69227238944530, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69227238944530 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 7335625 (mod 8388608): B = 69227644743442 (mod 79164837199872), clock 43, endpoint 27441941690 + 31381059609 z. -/
def route218 : Chain :=
  ⟨⟨69227644743442, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69227644743442 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 7335662 (mod 8388608): B = 69227993919250 (mod 79164837199872), clock 43, endpoint 246978720929 + 282429536481 z. -/
def route219 : Chain :=
  ⟨⟨69227993919250, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69227993919250 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 7335778 (mod 8388608): B = 69229088632594 (mod 79164837199872), clock 43, endpoint 82327542149 + 94143178827 z. -/
def route220 : Chain :=
  ⟨⟨69229088632594, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69229088632594 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 7335906 (mod 8388608): B = 69230296592146 (mod 79164837199872), clock 43, endpoint 246986935976 + 282429536481 z. -/
def route221 : Chain :=
  ⟨⟨69230296592146, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69230296592146 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 7335985 (mod 8388608): B = 69231042129682 (mod 79164837199872), clock 43, endpoint 82329865256 + 94143178827 z. -/
def route222 : Chain :=
  ⟨⟨69231042129682, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69231042129682 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 7336111 (mod 8388608): B = 69232231214866 (mod 79164837199872), clock 43, endpoint 9147919925 + 10460353203 z. -/
def route223 : Chain :=
  ⟨⟨69232231214866, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69232231214866 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 7336847 (mod 8388608): B = 69239176982290 (mod 79164837199872), clock 43, endpoint 27446513087 + 31381059609 z. -/
def route224 : Chain :=
  ⟨⟨69239176982290, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69239176982290 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 7336963 (mod 8388608): B = 69240271695634 (mod 79164837199872), clock 43, endpoint 741067569866 + 847288609443 z. -/
def route225 : Chain :=
  ⟨⟨69240271695634, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69240271695634 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 7336974 (mod 8388608): B = 69240375504658 (mod 79164837199872), clock 43, endpoint 247022893640 + 282429536481 z. -/
def route226 : Chain :=
  ⟨⟨69240375504658, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69240375504658 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 7337134 (mod 8388608): B = 69241885454098 (mod 79164837199872), clock 43, endpoint 82342760186 + 94143178827 z. -/
def route227 : Chain :=
  ⟨⟨69241885454098, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69241885454098 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 7337794 (mod 8388608): B = 69248113995538 (mod 79164837199872), clock 43, endpoint 82350167195 + 94143178827 z. -/
def route228 : Chain :=
  ⟨⟨69248113995538, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69248113995538 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 7337872 (mod 8388608): B = 69248850095890 (mod 79164837199872), clock 43, endpoint 741159383114 + 847288609443 z. -/
def route229 : Chain :=
  ⟨⟨69248850095890, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69248850095890 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 7338100 (mod 8388608): B = 69251001773842 (mod 79164837199872), clock 43, endpoint 741182412179 + 847288609443 z. -/
def route230 : Chain :=
  ⟨⟨69251001773842, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69251001773842 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 7338371 (mod 8388608): B = 69253559250706 (mod 79164837199872), clock 43, endpoint 741209784446 + 847288609443 z. -/
def route231 : Chain :=
  ⟨⟨69253559250706, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69253559250706 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 7339184 (mod 8388608): B = 69261231681298 (mod 79164837199872), clock 43, endpoint 741291901247 + 847288609443 z. -/
def route232 : Chain :=
  ⟨⟨69261231681298, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69261231681298 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 7339225 (mod 8388608): B = 69261618605842 (mod 79164837199872), clock 43, endpoint 82366226939 + 94143178827 z. -/
def route233 : Chain :=
  ⟨⟨69261618605842, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69261618605842 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 7339378 (mod 8388608): B = 69263062494994 (mod 79164837199872), clock 43, endpoint 247103832053 + 282429536481 z. -/
def route234 : Chain :=
  ⟨⟨69263062494994, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69263062494994 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 7339462 (mod 8388608): B = 69263855218450 (mod 79164837199872), clock 43, endpoint 741319980545 + 847288609443 z. -/
def route235 : Chain :=
  ⟨⟨69263855218450, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69263855218450 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 7339987 (mod 8388608): B = 69268809740050 (mod 79164837199872), clock 43, endpoint 82374778667 + 94143178827 z. -/
def route236 : Chain :=
  ⟨⟨69268809740050, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69268809740050 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 7340092 (mod 8388608): B = 69269800644370 (mod 79164837199872), clock 43, endpoint 741383613488 + 847288609443 z. -/
def route237 : Chain :=
  ⟨⟨69269800644370, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69269800644370 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 7340317 (mod 8388608): B = 69271924010770 (mod 79164837199872), clock 43, endpoint 247135446515 + 282429536481 z. -/
def route238 : Chain :=
  ⟨⟨69271924010770, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69271924010770 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 7340655 (mod 8388608): B = 69275113778962 (mod 79164837199872), clock 43, endpoint 9153586163 + 10460353203 z. -/
def route239 : Chain :=
  ⟨⟨69275113778962, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69275113778962 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 7340814 (mod 8388608): B = 69276614291218 (mod 79164837199872), clock 43, endpoint 247152179621 + 282429536481 z. -/
def route240 : Chain :=
  ⟨⟨69276614291218, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69276614291218 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 7341380 (mod 8388608): B = 69281955737362 (mod 79164837199872), clock 43, endpoint 741513707507 + 847288609443 z. -/
def route241 : Chain :=
  ⟨⟨69281955737362, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69281955737362 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 7341678 (mod 8388608): B = 69284768018194 (mod 79164837199872), clock 43, endpoint 741543806900 + 847288609443 z. -/
def route242 : Chain :=
  ⟨⟨69284768018194, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69284768018194 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 7341778 (mod 8388608): B = 69285711736594 (mod 79164837199872), clock 43, endpoint 247184635790 + 282429536481 z. -/
def route243 : Chain :=
  ⟨⟨69285711736594, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69285711736594 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 7341883 (mod 8388608): B = 69286702640914 (mod 79164837199872), clock 43, endpoint 247188170954 + 282429536481 z. -/
def route244 : Chain :=
  ⟨⟨69286702640914, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69286702640914 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 7342013 (mod 8388608): B = 69287929474834 (mod 79164837199872), clock 43, endpoint 82397515943 + 94143178827 z. -/
def route245 : Chain :=
  ⟨⟨69287929474834, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69287929474834 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 7342169 (mod 8388608): B = 69289401675538 (mod 79164837199872), clock 43, endpoint 27466422230 + 31381059609 z. -/
def route246 : Chain :=
  ⟨⟨69289401675538, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69289401675538 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 7342250 (mod 8388608): B = 69290166087442 (mod 79164837199872), clock 43, endpoint 82400175731 + 94143178827 z. -/
def route247 : Chain :=
  ⟨⟨69290166087442, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69290166087442 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 7342761 (mod 8388608): B = 69294988488466 (mod 79164837199872), clock 43, endpoint 27468636851 + 31381059609 z. -/
def route248 : Chain :=
  ⟨⟨69294988488466, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69294988488466 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 7342969 (mod 8388608): B = 69296951422738 (mod 79164837199872), clock 43, endpoint 27469414961 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨69296951422738, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69296951422738 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 7343038 (mod 8388608): B = 69297602588434 (mod 79164837199872), clock 43, endpoint 27469673084 + 31381059609 z. -/
def route250 : Chain :=
  ⟨⟨69297602588434, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69297602588434 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 7343251 (mod 8388608): B = 69299612708626 (mod 79164837199872), clock 43, endpoint 247234229084 + 282429536481 z. -/
def route251 : Chain :=
  ⟨⟨69299612708626, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69299612708626 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 7343665 (mod 8388608): B = 69303519702802 (mod 79164837199872), clock 43, endpoint 27472018637 + 31381059609 z. -/
def route252 : Chain :=
  ⟨⟨69303519702802, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69303519702802 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 7343851 (mod 8388608): B = 69305275019026 (mod 79164837199872), clock 43, endpoint 82418143340 + 94143178827 z. -/
def route253 : Chain :=
  ⟨⟨69305275019026, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69305275019026 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 7344505 (mod 8388608): B = 69311446937362 (mod 79164837199872), clock 43, endpoint 27475161005 + 31381059609 z. -/
def route254 : Chain :=
  ⟨⟨69311446937362, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69311446937362 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 7344814 (mod 8388608): B = 69314363027218 (mod 79164837199872), clock 43, endpoint 27476316947 + 31381059609 z. -/
def route255 : Chain :=
  ⟨⟨69314363027218, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69314363027218 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 7344827 (mod 8388608): B = 69314485710610 (mod 79164837199872), clock 43, endpoint 82429096736 + 94143178827 z. -/
def route256 : Chain :=
  ⟨⟨69314485710610, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69314485710610 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 7344830 (mod 8388608): B = 69314514022162 (mod 79164837199872), clock 43, endpoint 82429130405 + 94143178827 z. -/
def route257 : Chain :=
  ⟨⟨69314514022162, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69314514022162 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 7344878 (mod 8388608): B = 69314967006994 (mod 79164837199872), clock 43, endpoint 247289007287 + 282429536481 z. -/
def route258 : Chain :=
  ⟨⟨69314967006994, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69314967006994 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 7344930 (mod 8388608): B = 69315457740562 (mod 79164837199872), clock 43, endpoint 82430252678 + 94143178827 z. -/
def route259 : Chain :=
  ⟨⟨69315457740562, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69315457740562 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 7345420 (mod 8388608): B = 69320081960722 (mod 79164837199872), clock 43, endpoint 2225765299160 + 2541865828329 z. -/
def route260 : Chain :=
  ⟨⟨69320081960722, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69320081960722 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 7345572 (mod 8388608): B = 69321516412690 (mod 79164837199872), clock 43, endpoint 247312373033 + 282429536481 z. -/
def route261 : Chain :=
  ⟨⟨69321516412690, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69321516412690 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 7345938 (mod 8388608): B = 69324970422034 (mod 79164837199872), clock 43, endpoint 741974086811 + 847288609443 z. -/
def route262 : Chain :=
  ⟨⟨69324970422034, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69324970422034 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 7346304 (mod 8388608): B = 69328424431378 (mod 79164837199872), clock 43, endpoint 247337018174 + 282429536481 z. -/
def route263 : Chain :=
  ⟨⟨69328424431378, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69328424431378 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 7346371 (mod 8388608): B = 69329056722706 (mod 79164837199872), clock 43, endpoint 742017821831 + 847288609443 z. -/
def route264 : Chain :=
  ⟨⟨69329056722706, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69329056722706 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 7346384 (mod 8388608): B = 69329179406098 (mod 79164837199872), clock 43, endpoint 247339711631 + 282429536481 z. -/
def route265 : Chain :=
  ⟨⟨69329179406098, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69329179406098 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 7347785 (mod 8388608): B = 69342400900882 (mod 79164837199872), clock 43, endpoint 82462293605 + 94143178827 z. -/
def route266 : Chain :=
  ⟨⟨69342400900882, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69342400900882 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 7348096 (mod 8388608): B = 69345335865106 (mod 79164837199872), clock 43, endpoint 742192054895 + 847288609443 z. -/
def route267 : Chain :=
  ⟨⟨69345335865106, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69345335865106 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 7348416 (mod 8388608): B = 69348355763986 (mod 79164837199872), clock 43, endpoint 742224376388 + 847288609443 z. -/
def route268 : Chain :=
  ⟨⟨69348355763986, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69348355763986 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 7348566 (mod 8388608): B = 69349771341586 (mod 79164837199872), clock 43, endpoint 247413175697 + 282429536481 z. -/
def route269 : Chain :=
  ⟨⟨69349771341586, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69349771341586 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 7348926 (mod 8388608): B = 69353168727826 (mod 79164837199872), clock 43, endpoint 27491699585 + 31381059609 z. -/
def route270 : Chain :=
  ⟨⟨69353168727826, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69353168727826 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 7349267 (mod 8388608): B = 69356386807570 (mod 79164837199872), clock 43, endpoint 742310331365 + 847288609443 z. -/
def route271 : Chain :=
  ⟨⟨69356386807570, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69356386807570 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 7350237 (mod 8388608): B = 69365540876050 (mod 79164837199872), clock 43, endpoint 247469435300 + 282429536481 z. -/
def route272 : Chain :=
  ⟨⟨69365540876050, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69365540876050 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 7350391 (mod 8388608): B = 69366994202386 (mod 79164837199872), clock 43, endpoint 247474620206 + 282429536481 z. -/
def route273 : Chain :=
  ⟨⟨69366994202386, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69366994202386 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 7350524 (mod 8388608): B = 69368249347858 (mod 79164837199872), clock 43, endpoint 742437294239 + 847288609443 z. -/
def route274 : Chain :=
  ⟨⟨69368249347858, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69368249347858 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 7350908 (mod 8388608): B = 69371873226514 (mod 79164837199872), clock 43, endpoint 742476080033 + 847288609443 z. -/
def route275 : Chain :=
  ⟨⟨69371873226514, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69371873226514 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 7351022 (mod 8388608): B = 69372949065490 (mod 79164837199872), clock 43, endpoint 82498621619 + 94143178827 z. -/
def route276 : Chain :=
  ⟨⟨69372949065490, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69372949065490 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 7351188 (mod 8388608): B = 69374515638034 (mod 79164837199872), clock 43, endpoint 247501453781 + 282429536481 z. -/
def route277 : Chain :=
  ⟨⟨69374515638034, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69374515638034 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 7351201 (mod 8388608): B = 69374638321426 (mod 79164837199872), clock 43, endpoint 742505674403 + 847288609443 z. -/
def route278 : Chain :=
  ⟨⟨69374638321426, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69374638321426 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 7352449 (mod 8388608): B = 69386415927058 (mod 79164837199872), clock 43, endpoint 27504878825 + 31381059609 z. -/
def route279 : Chain :=
  ⟨⟨69386415927058, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69386415927058 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 7352605 (mod 8388608): B = 69387888127762 (mod 79164837199872), clock 43, endpoint 247549161656 + 282429536481 z. -/
def route280 : Chain :=
  ⟨⟨69387888127762, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69387888127762 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 7352754 (mod 8388608): B = 69389294268178 (mod 79164837199872), clock 43, endpoint 9168673268 + 10460353203 z. -/
def route281 : Chain :=
  ⟨⟨69389294268178, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69389294268178 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 7352793 (mod 8388608): B = 69389662318354 (mod 79164837199872), clock 43, endpoint 27506165699 + 31381059609 z. -/
def route282 : Chain :=
  ⟨⟨69389662318354, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69389662318354 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 7352870 (mod 8388608): B = 69390388981522 (mod 79164837199872), clock 43, endpoint 82519361246 + 94143178827 z. -/
def route283 : Chain :=
  ⟨⟨69390388981522, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69390388981522 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 7353180 (mod 8388608): B = 69393314508562 (mod 79164837199872), clock 43, endpoint 82522840295 + 94143178827 z. -/
def route284 : Chain :=
  ⟨⟨69393314508562, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69393314508562 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 7353310 (mod 8388608): B = 69394541342482 (mod 79164837199872), clock 43, endpoint 742718693258 + 847288609443 z. -/
def route285 : Chain :=
  ⟨⟨69394541342482, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69394541342482 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 7353773 (mod 8388608): B = 69398910758674 (mod 79164837199872), clock 43, endpoint 82529495381 + 94143178827 z. -/
def route286 : Chain :=
  ⟨⟨69398910758674, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69398910758674 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 7353787 (mod 8388608): B = 69399042879250 (mod 79164837199872), clock 43, endpoint 2228300617466 + 2541865828329 z. -/
def route287 : Chain :=
  ⟨⟨69399042879250, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69399042879250 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 7353825 (mod 8388608): B = 69399401492242 (mod 79164837199872), clock 43, endpoint 247590236891 + 282429536481 z. -/
def route288 : Chain :=
  ⟨⟨69399401492242, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69399401492242 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 7353886 (mod 8388608): B = 69399977160466 (mod 79164837199872), clock 43, endpoint 2228330615849 + 2541865828329 z. -/
def route289 : Chain :=
  ⟨⟨69399977160466, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69399977160466 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 7354066 (mod 8388608): B = 69401675853586 (mod 79164837199872), clock 43, endpoint 247598350931 + 282429536481 z. -/
def route290 : Chain :=
  ⟨⟨69401675853586, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69401675853586 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 7354178 (mod 8388608): B = 69402732818194 (mod 79164837199872), clock 43, endpoint 27511346864 + 31381059609 z. -/
def route291 : Chain :=
  ⟨⟨69402732818194, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69402732818194 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 7354253 (mod 8388608): B = 69403440606994 (mod 79164837199872), clock 43, endpoint 9170542478 + 10460353203 z. -/
def route292 : Chain :=
  ⟨⟨69403440606994, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69403440606994 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 7354500 (mod 8388608): B = 69405771591442 (mod 79164837199872), clock 43, endpoint 6685549999373 + 7625597484987 z. -/
def route293 : Chain :=
  ⟨⟨69405771591442, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69405771591442 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 7354541 (mod 8388608): B = 69406158515986 (mod 79164837199872), clock 43, endpoint 82538114447 + 94143178827 z. -/
def route294 : Chain :=
  ⟨⟨69406158515986, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69406158515986 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 7354958 (mod 8388608): B = 69410093821714 (mod 79164837199872), clock 43, endpoint 82542794330 + 94143178827 z. -/
def route295 : Chain :=
  ⟨⟨69410093821714, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69410093821714 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 7355085 (mod 8388608): B = 69411292344082 (mod 79164837199872), clock 43, endpoint 27514739873 + 31381059609 z. -/
def route296 : Chain :=
  ⟨⟨69411292344082, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69411292344082 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 7355122 (mod 8388608): B = 69411641519890 (mod 79164837199872), clock 43, endpoint 247633904576 + 282429536481 z. -/
def route297 : Chain :=
  ⟨⟨69411641519890, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69411641519890 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 7355362 (mod 8388608): B = 69413906444050 (mod 79164837199872), clock 43, endpoint 27515776106 + 31381059609 z. -/
def route298 : Chain :=
  ⟨⟨69413906444050, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69413906444050 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 7355410 (mod 8388608): B = 69414359428882 (mod 79164837199872), clock 43, endpoint 82547867009 + 94143178827 z. -/
def route299 : Chain :=
  ⟨⟨69414359428882, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69414359428882 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 7355478 (mod 8388608): B = 69415001157394 (mod 79164837199872), clock 43, endpoint 2228813014169 + 2541865828329 z. -/
def route300 : Chain :=
  ⟨⟨69415001157394, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69415001157394 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 7355667 (mod 8388608): B = 69416784785170 (mod 79164837199872), clock 43, endpoint 247652253758 + 282429536481 z. -/
def route301 : Chain :=
  ⟨⟨69416784785170, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69416784785170 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 7356035 (mod 8388608): B = 69420257668882 (mod 79164837199872), clock 43, endpoint 82554881222 + 94143178827 z. -/
def route302 : Chain :=
  ⟨⟨69420257668882, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69420257668882 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 7356139 (mod 8388608): B = 69421239136018 (mod 79164837199872), clock 43, endpoint 82556048387 + 94143178827 z. -/
def route303 : Chain :=
  ⟨⟨69421239136018, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69421239136018 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 7356155 (mod 8388608): B = 69421390130962 (mod 79164837199872), clock 43, endpoint 247668683852 + 282429536481 z. -/
def route304 : Chain :=
  ⟨⟨69421390130962, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69421390130962 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 7356889 (mod 8388608): B = 69428317024018 (mod 79164837199872), clock 43, endpoint 82564465448 + 94143178827 z. -/
def route305 : Chain :=
  ⟨⟨69428317024018, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69428317024018 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 7357339 (mod 8388608): B = 69432563756818 (mod 79164837199872), clock 43, endpoint 247708547030 + 282429536481 z. -/
def route306 : Chain :=
  ⟨⟨69432563756818, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69432563756818 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 7357372 (mod 8388608): B = 69432875183890 (mod 79164837199872), clock 43, endpoint 2229386922722 + 2541865828329 z. -/
def route307 : Chain :=
  ⟨⟨69432875183890, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69432875183890 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 7357501 (mod 8388608): B = 69434092580626 (mod 79164837199872), clock 43, endpoint 82571333762 + 94143178827 z. -/
def route308 : Chain :=
  ⟨⟨69434092580626, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69434092580626 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 7357695 (mod 8388608): B = 69435923394322 (mod 79164837199872), clock 43, endpoint 27524503658 + 31381059609 z. -/
def route309 : Chain :=
  ⟨⟨69435923394322, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69435923394322 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 7357820 (mod 8388608): B = 69437103042322 (mod 79164837199872), clock 43, endpoint 743174224334 + 847288609443 z. -/
def route310 : Chain :=
  ⟨⟨69437103042322, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69437103042322 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 7358195 (mod 8388608): B = 69440641986322 (mod 79164837199872), clock 43, endpoint 82579122344 + 94143178827 z. -/
def route311 : Chain :=
  ⟨⟨69440641986322, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69440641986322 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 7358217 (mod 8388608): B = 69440849604370 (mod 79164837199872), clock 43, endpoint 27526456415 + 31381059609 z. -/
def route312 : Chain :=
  ⟨⟨69440849604370, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69440849604370 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 7358321 (mod 8388608): B = 69441831071506 (mod 79164837199872), clock 43, endpoint 9175615157 + 10460353203 z. -/
def route313 : Chain :=
  ⟨⟨69441831071506, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69441831071506 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 7358682 (mod 8388608): B = 69445237894930 (mod 79164837199872), clock 43, endpoint 82584587819 + 94143178827 z. -/
def route314 : Chain :=
  ⟨⟨69445237894930, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69445237894930 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 7358975 (mod 8388608): B = 69448002989842 (mod 79164837199872), clock 43, endpoint 247763628245 + 282429536481 z. -/
def route315 : Chain :=
  ⟨⟨69448002989842, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69448002989842 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 7359261 (mod 8388608): B = 69450702024466 (mod 79164837199872), clock 43, endpoint 27530361929 + 31381059609 z. -/
def route316 : Chain :=
  ⟨⟨69450702024466, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69450702024466 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 7359798 (mod 8388608): B = 69455769792274 (mod 79164837199872), clock 43, endpoint 247791337193 + 282429536481 z. -/
def route317 : Chain :=
  ⟨⟨69455769792274, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69455769792274 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 7359897 (mod 8388608): B = 69456704073490 (mod 79164837199872), clock 43, endpoint 743384011043 + 847288609443 z. -/
def route318 : Chain :=
  ⟨⟨69456704073490, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69456704073490 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 7360210 (mod 8388608): B = 69459657912082 (mod 79164837199872), clock 43, endpoint 743415625505 + 847288609443 z. -/
def route319 : Chain :=
  ⟨⟨69459657912082, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69459657912082 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 7360433 (mod 8388608): B = 69461762404114 (mod 79164837199872), clock 43, endpoint 82604238839 + 94143178827 z. -/
def route320 : Chain :=
  ⟨⟨69461762404114, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69461762404114 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 7360445 (mod 8388608): B = 69461875650322 (mod 79164837199872), clock 43, endpoint 27534791171 + 31381059609 z. -/
def route321 : Chain :=
  ⟨⟨69461875650322, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69461875650322 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 7360488 (mod 8388608): B = 69462281449234 (mod 79164837199872), clock 43, endpoint 743443704803 + 847288609443 z. -/
def route322 : Chain :=
  ⟨⟨69462281449234, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69462281449234 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 7360622 (mod 8388608): B = 69463546031890 (mod 79164837199872), clock 43, endpoint 247819079810 + 282429536481 z. -/
def route323 : Chain :=
  ⟨⟨69463546031890, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69463546031890 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 7360668 (mod 8388608): B = 69463980142354 (mod 79164837199872), clock 43, endpoint 247820628548 + 282429536481 z. -/
def route324 : Chain :=
  ⟨⟨69463980142354, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69463980142354 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 7360894 (mod 8388608): B = 69466112945938 (mod 79164837199872), clock 43, endpoint 743484712700 + 847288609443 z. -/
def route325 : Chain :=
  ⟨⟨69466112945938, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69466112945938 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 7360938 (mod 8388608): B = 69466528182034 (mod 79164837199872), clock 43, endpoint 27536635442 + 31381059609 z. -/
def route326 : Chain :=
  ⟨⟨69466528182034, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69466528182034 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 7361152 (mod 8388608): B = 69468547739410 (mod 79164837199872), clock 43, endpoint 82612307990 + 94143178827 z. -/
def route327 : Chain :=
  ⟨⟨69468547739410, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69468547739410 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 7361353 (mod 8388608): B = 69470444613394 (mod 79164837199872), clock 43, endpoint 247843691282 + 282429536481 z. -/
def route328 : Chain :=
  ⟨⟨69470444613394, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69470444613394 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 7361370 (mod 8388608): B = 69470605045522 (mod 79164837199872), clock 43, endpoint 743532790925 + 847288609443 z. -/
def route329 : Chain :=
  ⟨⟨69470605045522, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69470605045522 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 7362542 (mod 8388608): B = 69481665425170 (mod 79164837199872), clock 43, endpoint 743651168402 + 847288609443 z. -/
def route330 : Chain :=
  ⟨⟨69481665425170, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69481665425170 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 7362579 (mod 8388608): B = 69482014600978 (mod 79164837199872), clock 43, endpoint 82628322842 + 94143178827 z. -/
def route331 : Chain :=
  ⟨⟨69482014600978, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69482014600978 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 7362588 (mod 8388608): B = 69482099535634 (mod 79164837199872), clock 43, endpoint 743655814616 + 847288609443 z. -/
def route332 : Chain :=
  ⟨⟨69482099535634, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69482099535634 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 7362637 (mod 8388608): B = 69482561957650 (mod 79164837199872), clock 43, endpoint 9180997085 + 10460353203 z. -/
def route333 : Chain :=
  ⟨⟨69482561957650, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69482561957650 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 7362877 (mod 8388608): B = 69484826881810 (mod 79164837199872), clock 43, endpoint 247895001659 + 282429536481 z. -/
def route334 : Chain :=
  ⟨⟨69484826881810, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69484826881810 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 7362948 (mod 8388608): B = 69485496921874 (mod 79164837199872), clock 43, endpoint 743692176299 + 847288609443 z. -/
def route335 : Chain :=
  ⟨⟨69485496921874, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69485496921874 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 7362960 (mod 8388608): B = 69485610168082 (mod 79164837199872), clock 43, endpoint 743693388356 + 847288609443 z. -/
def route336 : Chain :=
  ⟨⟨69485610168082, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69485610168082 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 7363439 (mod 8388608): B = 69490130579218 (mod 79164837199872), clock 43, endpoint 9181997156 + 10460353203 z. -/
def route337 : Chain :=
  ⟨⟨69490130579218, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69490130579218 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 7363687 (mod 8388608): B = 69492471000850 (mod 79164837199872), clock 43, endpoint 9182306405 + 10460353203 z. -/
def route338 : Chain :=
  ⟨⟨69492471000850, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69492471000850 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 7363865 (mod 8388608): B = 69494150819602 (mod 79164837199872), clock 43, endpoint 3060842789 + 3486784401 z. -/
def route339 : Chain :=
  ⟨⟨69494150819602, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69494150819602 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 7364649 (mod 8388608): B = 69501549571858 (mod 79164837199872), clock 43, endpoint 247954661750 + 282429536481 z. -/
def route340 : Chain :=
  ⟨⟨69501549571858, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69501549571858 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 7365008 (mod 8388608): B = 69504937520914 (mod 79164837199872), clock 43, endpoint 247966748642 + 282429536481 z. -/
def route341 : Chain :=
  ⟨⟨69504937520914, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69504937520914 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 7365102 (mod 8388608): B = 69505824616210 (mod 79164837199872), clock 43, endpoint 247969913456 + 282429536481 z. -/
def route342 : Chain :=
  ⟨⟨69505824616210, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69505824616210 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 7365206 (mod 8388608): B = 69506806083346 (mod 79164837199872), clock 43, endpoint 247973414951 + 282429536481 z. -/
def route343 : Chain :=
  ⟨⟨69506806083346, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69506806083346 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 7365379 (mod 8388608): B = 69508438716178 (mod 79164837199872), clock 43, endpoint 2231813155979 + 2541865828329 z. -/
def route344 : Chain :=
  ⟨⟨69508438716178, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69508438716178 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 7365387 (mod 8388608): B = 69508514213650 (mod 79164837199872), clock 43, endpoint 9184426256 + 10460353203 z. -/
def route345 : Chain :=
  ⟨⟨69508514213650, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69508514213650 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 7365458 (mod 8388608): B = 69509184253714 (mod 79164837199872), clock 43, endpoint 27553544372 + 31381059609 z. -/
def route346 : Chain :=
  ⟨⟨69509184253714, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69509184253714 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 7365469 (mod 8388608): B = 69509288062738 (mod 79164837199872), clock 43, endpoint 82660756565 + 94143178827 z. -/
def route347 : Chain :=
  ⟨⟨69509288062738, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69509288062738 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 7365945 (mod 8388608): B = 69513780162322 (mod 79164837199872), clock 43, endpoint 27555366197 + 31381059609 z. -/
def route348 : Chain :=
  ⟨⟨69513780162322, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69513780162322 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 7366760 (mod 8388608): B = 69521471467282 (mod 79164837199872), clock 43, endpoint 248025735371 + 282429536481 z. -/
def route349 : Chain :=
  ⟨⟨69521471467282, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69521471467282 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 7366843 (mod 8388608): B = 69522254753554 (mod 79164837199872), clock 43, endpoint 248028529835 + 282429536481 z. -/
def route350 : Chain :=
  ⟨⟨69522254753554, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69522254753554 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 7367418 (mod 8388608): B = 69527681134354 (mod 79164837199872), clock 43, endpoint 82682629688 + 94143178827 z. -/
def route351 : Chain :=
  ⟨⟨69527681134354, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69527681134354 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 7367524 (mod 8388608): B = 69528681475858 (mod 79164837199872), clock 43, endpoint 82683819299 + 94143178827 z. -/
def route352 : Chain :=
  ⟨⟨69528681475858, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69528681475858 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 7367689 (mod 8388608): B = 69530238611218 (mod 79164837199872), clock 43, endpoint 27561890351 + 31381059609 z. -/
def route353 : Chain :=
  ⟨⟨69530238611218, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69530238611218 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 7367826 (mod 8388608): B = 69531531505426 (mod 79164837199872), clock 43, endpoint 27562402856 + 31381059609 z. -/
def route354 : Chain :=
  ⟨⟨69531531505426, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69531531505426 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 7368315 (mod 8388608): B = 69536146288402 (mod 79164837199872), clock 43, endpoint 248078089460 + 282429536481 z. -/
def route355 : Chain :=
  ⟨⟨69536146288402, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69536146288402 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 7368443 (mod 8388608): B = 69537354247954 (mod 79164837199872), clock 43, endpoint 248082398993 + 282429536481 z. -/
def route356 : Chain :=
  ⟨⟨69537354247954, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69537354247954 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 7368978 (mod 8388608): B = 69542403141394 (mod 79164837199872), clock 43, endpoint 27566712389 + 31381059609 z. -/
def route357 : Chain :=
  ⟨⟨69542403141394, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69542403141394 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 7369055 (mod 8388608): B = 69543129804562 (mod 79164837199872), clock 43, endpoint 744309011846 + 847288609443 z. -/
def route358 : Chain :=
  ⟨⟨69543129804562, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69543129804562 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 7369086 (mod 8388608): B = 69543422357266 (mod 79164837199872), clock 43, endpoint 6698809286840 + 7625597484987 z. -/
def route359 : Chain :=
  ⟨⟨69543422357266, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69543422357266 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 7369627 (mod 8388608): B = 69548527873810 (mod 79164837199872), clock 43, endpoint 248122262171 + 282429536481 z. -/
def route360 : Chain :=
  ⟨⟨69548527873810, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69548527873810 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 7369846 (mod 8388608): B = 69550594617106 (mod 79164837199872), clock 43, endpoint 9189986501 + 10460353203 z. -/
def route361 : Chain :=
  ⟨⟨69550594617106, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69550594617106 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 7370089 (mod 8388608): B = 69552887852818 (mod 79164837199872), clock 43, endpoint 27570868544 + 31381059609 z. -/
def route362 : Chain :=
  ⟨⟨69552887852818, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69552887852818 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 7370377 (mod 8388608): B = 69555605761810 (mod 79164837199872), clock 43, endpoint 82715837780 + 94143178827 z. -/
def route363 : Chain :=
  ⟨⟨69555605761810, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69555605761810 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 7370672 (mod 8388608): B = 69558389731090 (mod 79164837199872), clock 43, endpoint 248157445466 + 282429536481 z. -/
def route364 : Chain :=
  ⟨⟨69558389731090, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69558389731090 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 7370706 (mod 8388608): B = 69558710595346 (mod 79164837199872), clock 43, endpoint 248158590185 + 282429536481 z. -/
def route365 : Chain :=
  ⟨⟨69558710595346, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69558710595346 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 7370866 (mod 8388608): B = 69560220544786 (mod 79164837199872), clock 43, endpoint 82721325701 + 94143178827 z. -/
def route366 : Chain :=
  ⟨⟨69560220544786, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69560220544786 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 7371263 (mod 8388608): B = 69563967106834 (mod 79164837199872), clock 43, endpoint 248177343386 + 282429536481 z. -/
def route367 : Chain :=
  ⟨⟨69563967106834, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69563967106834 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 7371456 (mod 8388608): B = 69565788483346 (mod 79164837199872), clock 43, endpoint 82727947118 + 94143178827 z. -/
def route368 : Chain :=
  ⟨⟨69565788483346, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69565788483346 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 7371945 (mod 8388608): B = 69570403266322 (mod 79164837199872), clock 43, endpoint 82733435039 + 94143178827 z. -/
def route369 : Chain :=
  ⟨⟨69570403266322, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69570403266322 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 7372272 (mod 8388608): B = 69573489225490 (mod 79164837199872), clock 43, endpoint 248211314624 + 282429536481 z. -/
def route370 : Chain :=
  ⟨⟨69573489225490, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69573489225490 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 7372642 (mod 8388608): B = 69576980983570 (mod 79164837199872), clock 43, endpoint 82741257290 + 94143178827 z. -/
def route371 : Chain :=
  ⟨⟨69576980983570, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69576980983570 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 7372734 (mod 8388608): B = 69577849204498 (mod 79164837199872), clock 43, endpoint 27580763261 + 31381059609 z. -/
def route372 : Chain :=
  ⟨⟨69577849204498, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69577849204498 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 7372745 (mod 8388608): B = 69577953013522 (mod 79164837199872), clock 43, endpoint 82742413232 + 94143178827 z. -/
def route373 : Chain :=
  ⟨⟨69577953013522, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69577953013522 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 7372846 (mod 8388608): B = 69578906169106 (mod 79164837199872), clock 43, endpoint 6702227284988 + 7625597484987 z. -/
def route374 : Chain :=
  ⟨⟨69578906169106, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69578906169106 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 7373020 (mod 8388608): B = 69580548239122 (mod 79164837199872), clock 43, endpoint 744709495367 + 847288609443 z. -/
def route375 : Chain :=
  ⟨⟨69580548239122, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69580548239122 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 7373533 (mod 8388608): B = 69585389514514 (mod 79164837199872), clock 43, endpoint 248253770261 + 282429536481 z. -/
def route376 : Chain :=
  ⟨⟨69585389514514, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69585389514514 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 7374057 (mod 8388608): B = 69590334598930 (mod 79164837199872), clock 43, endpoint 9195237497 + 10460353203 z. -/
def route377 : Chain :=
  ⟨⟨69590334598930, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69590334598930 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 7374173 (mod 8388608): B = 69591429312274 (mod 79164837199872), clock 43, endpoint 82758439307 + 94143178827 z. -/
def route378 : Chain :=
  ⟨⟨69591429312274, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69591429312274 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 7374798 (mod 8388608): B = 69597327552274 (mod 79164837199872), clock 43, endpoint 82765453520 + 94143178827 z. -/
def route379 : Chain :=
  ⟨⟨69597327552274, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69597327552274 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 7375604 (mod 8388608): B = 69604933922578 (mod 79164837199872), clock 43, endpoint 2234911474325 + 2541865828329 z. -/
def route380 : Chain :=
  ⟨⟨69604933922578, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69604933922578 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 7375649 (mod 8388608): B = 69605358595858 (mod 79164837199872), clock 43, endpoint 248325012218 + 282429536481 z. -/
def route381 : Chain :=
  ⟨⟨69605358595858, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69605358595858 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 7375866 (mod 8388608): B = 69607406464786 (mod 79164837199872), clock 43, endpoint 27592479803 + 31381059609 z. -/
def route382 : Chain :=
  ⟨⟨69607406464786, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69607406464786 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 7375879 (mod 8388608): B = 69607529148178 (mod 79164837199872), clock 43, endpoint 82777585304 + 94143178827 z. -/
def route383 : Chain :=
  ⟨⟨69607529148178, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69607529148178 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 7375947 (mod 8388608): B = 69608170876690 (mod 79164837199872), clock 43, endpoint 82778348450 + 94143178827 z. -/
def route384 : Chain :=
  ⟨⟨69608170876690, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69608170876690 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 7376484 (mod 8388608): B = 69613238644498 (mod 79164837199872), clock 43, endpoint 2235178126667 + 2541865828329 z. -/
def route385 : Chain :=
  ⟨⟨69613238644498, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69613238644498 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 7376635 (mod 8388608): B = 69614663659282 (mod 79164837199872), clock 43, endpoint 248358209087 + 282429536481 z. -/
def route386 : Chain :=
  ⟨⟨69614663659282, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69614663659282 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 7376644 (mod 8388608): B = 69614748593938 (mod 79164837199872), clock 43, endpoint 745075536302 + 847288609443 z. -/
def route387 : Chain :=
  ⟨⟨69614748593938, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69614748593938 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 7377467 (mod 8388608): B = 69622515396370 (mod 79164837199872), clock 43, endpoint 27598469006 + 31381059609 z. -/
def route388 : Chain :=
  ⟨⟨69622515396370, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69622515396370 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 7377687 (mod 8388608): B = 69624591576850 (mod 79164837199872), clock 43, endpoint 82797876020 + 94143178827 z. -/
def route389 : Chain :=
  ⟨⟨69624591576850, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69624591576850 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 7377923 (mod 8388608): B = 69626818752274 (mod 79164837199872), clock 43, endpoint 248401573760 + 282429536481 z. -/
def route390 : Chain :=
  ⟨⟨69626818752274, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69626818752274 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 7378767 (mod 8388608): B = 69634783735570 (mod 79164837199872), clock 43, endpoint 82809996581 + 94143178827 z. -/
def route391 : Chain :=
  ⟨⟨69634783735570, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69634783735570 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 7379242 (mod 8388608): B = 69639266397970 (mod 79164837199872), clock 43, endpoint 9201703043 + 10460353203 z. -/
def route392 : Chain :=
  ⟨⟨69639266397970, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69639266397970 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 7380116 (mod 8388608): B = 69647514496786 (mod 79164837199872), clock 43, endpoint 248475408176 + 282429536481 z. -/
def route393 : Chain :=
  ⟨⟨69647514496786, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69647514496786 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 7380276 (mod 8388608): B = 69649024446226 (mod 79164837199872), clock 43, endpoint 745442385275 + 847288609443 z. -/
def route394 : Chain :=
  ⟨⟨69649024446226, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69649024446226 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 7380368 (mod 8388608): B = 69649892667154 (mod 79164837199872), clock 43, endpoint 82827964190 + 94143178827 z. -/
def route395 : Chain :=
  ⟨⟨69649892667154, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69649892667154 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 7380474 (mod 8388608): B = 69650893008658 (mod 79164837199872), clock 43, endpoint 27609717935 + 31381059609 z. -/
def route396 : Chain :=
  ⟨⟨69650893008658, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69650893008658 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 7381089 (mod 8388608): B = 69656696876818 (mod 79164837199872), clock 43, endpoint 27612018596 + 31381059609 z. -/
def route397 : Chain :=
  ⟨⟨69656696876818, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69656696876818 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 7381236 (mod 8388608): B = 69658084142866 (mod 79164837199872), clock 43, endpoint 745539349763 + 847288609443 z. -/
def route398 : Chain :=
  ⟨⟨69658084142866, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69658084142866 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 7381564 (mod 8388608): B = 69661179539218 (mod 79164837199872), clock 43, endpoint 745572479294 + 847288609443 z. -/
def route399 : Chain :=
  ⟨⟨69661179539218, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69661179539218 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 7381776 (mod 8388608): B = 69663180222226 (mod 79164837199872), clock 43, endpoint 248531297429 + 282429536481 z. -/
def route400 : Chain :=
  ⟨⟨69663180222226, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69663180222226 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 7381802 (mod 8388608): B = 69663425589010 (mod 79164837199872), clock 43, endpoint 82844057603 + 94143178827 z. -/
def route401 : Chain :=
  ⟨⟨69663425589010, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69663425589010 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 7382192 (mod 8388608): B = 69667106090770 (mod 79164837199872), clock 43, endpoint 745635910229 + 847288609443 z. -/
def route402 : Chain :=
  ⟨⟨69667106090770, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69667106090770 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 7382856 (mod 8388608): B = 69673372380946 (mod 79164837199872), clock 43, endpoint 248567659112 + 282429536481 z. -/
def route403 : Chain :=
  ⟨⟨69673372380946, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69673372380946 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 7383587 (mod 8388608): B = 69680270962450 (mod 79164837199872), clock 43, endpoint 745776811748 + 847288609443 z. -/
def route404 : Chain :=
  ⟨⟨69680270962450, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69680270962450 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 7383640 (mod 8388608): B = 69680771133202 (mod 79164837199872), clock 43, endpoint 82864685000 + 94143178827 z. -/
def route405 : Chain :=
  ⟨⟨69680771133202, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69680771133202 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 7383760 (mod 8388608): B = 69681903595282 (mod 79164837199872), clock 43, endpoint 2237382856676 + 2541865828329 z. -/
def route406 : Chain :=
  ⟨⟨69681903595282, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69681903595282 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 7384086 (mod 8388608): B = 69684980117266 (mod 79164837199872), clock 43, endpoint 745827213080 + 847288609443 z. -/
def route407 : Chain :=
  ⟨⟨69684980117266, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69684980117266 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 7384211 (mod 8388608): B = 69686159765266 (mod 79164837199872), clock 43, endpoint 745839838664 + 847288609443 z. -/
def route408 : Chain :=
  ⟨⟨69686159765266, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69686159765266 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 7384303 (mod 8388608): B = 69687027986194 (mod 79164837199872), clock 43, endpoint 27624041894 + 31381059609 z. -/
def route409 : Chain :=
  ⟨⟨69687027986194, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69687027986194 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 7384619 (mod 8388608): B = 69690010136338 (mod 79164837199872), clock 43, endpoint 82875672065 + 94143178827 z. -/
def route410 : Chain :=
  ⟨⟨69690010136338, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69690010136338 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 7385239 (mod 8388608): B = 69695861190418 (mod 79164837199872), clock 43, endpoint 745943671469 + 847288609443 z. -/
def route411 : Chain :=
  ⟨⟨69695861190418, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69695861190418 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 7385259 (mod 8388608): B = 69696049934098 (mod 79164837199872), clock 43, endpoint 248648563856 + 282429536481 z. -/
def route412 : Chain :=
  ⟨⟨69696049934098, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69696049934098 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 7385326 (mod 8388608): B = 69696682225426 (mod 79164837199872), clock 43, endpoint 2237857376627 + 2541865828329 z. -/
def route413 : Chain :=
  ⟨⟨69696682225426, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69696682225426 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 7385682 (mod 8388608): B = 69700041862930 (mod 79164837199872), clock 43, endpoint 27629200613 + 31381059609 z. -/
def route414 : Chain :=
  ⟨⟨69700041862930, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69700041862930 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 7385686 (mod 8388608): B = 69700079611666 (mod 79164837199872), clock 43, endpoint 248662940186 + 282429536481 z. -/
def route415 : Chain :=
  ⟨⟨69700079611666, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69700079611666 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 7385762 (mod 8388608): B = 69700796837650 (mod 79164837199872), clock 43, endpoint 745996496915 + 847288609443 z. -/
def route416 : Chain :=
  ⟨⟨69700796837650, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69700796837650 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 7385787 (mod 8388608): B = 69701032767250 (mod 79164837199872), clock 43, endpoint 27629593409 + 31381059609 z. -/
def route417 : Chain :=
  ⟨⟨69701032767250, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69701032767250 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 7386185 (mod 8388608): B = 69704788766482 (mod 79164837199872), clock 43, endpoint 82893246878 + 94143178827 z. -/
def route418 : Chain :=
  ⟨⟨69704788766482, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69704788766482 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 7386313 (mod 8388608): B = 69705996726034 (mod 79164837199872), clock 43, endpoint 248684050163 + 282429536481 z. -/
def route419 : Chain :=
  ⟨⟨69705996726034, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69705996726034 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 7386564 (mod 8388608): B = 69708365459218 (mod 79164837199872), clock 43, endpoint 82897500296 + 94143178827 z. -/
def route420 : Chain :=
  ⟨⟨69708365459218, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69708365459218 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 7386608 (mod 8388608): B = 69708780695314 (mod 79164837199872), clock 43, endpoint 746081946866 + 847288609443 z. -/
def route421 : Chain :=
  ⟨⟨69708780695314, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69708780695314 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 7386974 (mod 8388608): B = 69712234704658 (mod 79164837199872), clock 43, endpoint 248706304859 + 282429536481 z. -/
def route422 : Chain :=
  ⟨⟨69712234704658, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69712234704658 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 7387148 (mod 8388608): B = 69713876774674 (mod 79164837199872), clock 43, endpoint 248712163130 + 282429536481 z. -/
def route423 : Chain :=
  ⟨⟨69713876774674, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69713876774674 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 7387149 (mod 8388608): B = 69713886211858 (mod 79164837199872), clock 43, endpoint 27634688534 + 31381059609 z. -/
def route424 : Chain :=
  ⟨⟨69713886211858, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69713886211858 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 7387328 (mod 8388608): B = 69715575467794 (mod 79164837199872), clock 43, endpoint 746154670232 + 847288609443 z. -/
def route425 : Chain :=
  ⟨⟨69715575467794, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69715575467794 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 7387380 (mod 8388608): B = 69716066201362 (mod 79164837199872), clock 43, endpoint 248719974158 + 282429536481 z. -/
def route426 : Chain :=
  ⟨⟨69716066201362, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69716066201362 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 7387471 (mod 8388608): B = 69716924985106 (mod 79164837199872), clock 43, endpoint 82907679323 + 94143178827 z. -/
def route427 : Chain :=
  ⟨⟨69716924985106, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69716924985106 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 7387799 (mod 8388608): B = 69720020381458 (mod 79164837199872), clock 43, endpoint 248734081145 + 282429536481 z. -/
def route428 : Chain :=
  ⟨⟨69720020381458, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69720020381458 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 7388189 (mod 8388608): B = 69723700883218 (mod 79164837199872), clock 43, endpoint 9212859695 + 10460353203 z. -/
def route429 : Chain :=
  ⟨⟨69723700883218, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69723700883218 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 7388399 (mod 8388608): B = 69725682691858 (mod 79164837199872), clock 43, endpoint 9213121559 + 10460353203 z. -/
def route430 : Chain :=
  ⟨⟨69725682691858, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69725682691858 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 7388655 (mod 8388608): B = 69728098610962 (mod 79164837199872), clock 43, endpoint 82920967049 + 94143178827 z. -/
def route431 : Chain :=
  ⟨⟨69728098610962, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69728098610962 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 7389142 (mod 8388608): B = 69732694519570 (mod 79164837199872), clock 43, endpoint 82926432524 + 94143178827 z. -/
def route432 : Chain :=
  ⟨⟨69732694519570, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69732694519570 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 7389550 (mod 8388608): B = 69736544890642 (mod 79164837199872), clock 43, endpoint 248793034205 + 282429536481 z. -/
def route433 : Chain :=
  ⟨⟨69736544890642, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69736544890642 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 7389594 (mod 8388608): B = 69736960126738 (mod 79164837199872), clock 43, endpoint 82931505203 + 94143178827 z. -/
def route434 : Chain :=
  ⟨⟨69736960126738, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69736960126738 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 7390103 (mod 8388608): B = 69741763653394 (mod 79164837199872), clock 43, endpoint 27645739193 + 31381059609 z. -/
def route435 : Chain :=
  ⟨⟨69741763653394, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69741763653394 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 7390429 (mod 8388608): B = 69744840175378 (mod 79164837199872), clock 43, endpoint 82940876192 + 94143178827 z. -/
def route436 : Chain :=
  ⟨⟨69744840175378, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69744840175378 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 7390881 (mod 8388608): B = 69749105782546 (mod 79164837199872), clock 43, endpoint 82945948871 + 94143178827 z. -/
def route437 : Chain :=
  ⟨⟨69749105782546, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69749105782546 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 7391602 (mod 8388608): B = 69755909992210 (mod 79164837199872), clock 43, endpoint 27651346823 + 31381059609 z. -/
def route438 : Chain :=
  ⟨⟨69755909992210, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69755909992210 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 7391914 (mod 8388608): B = 69758854393618 (mod 79164837199872), clock 43, endpoint 27652513988 + 31381059609 z. -/
def route439 : Chain :=
  ⟨⟨69758854393618, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69758854393618 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 7392029 (mod 8388608): B = 69759939669778 (mod 79164837199872), clock 43, endpoint 746629493204 + 847288609443 z. -/
def route440 : Chain :=
  ⟨⟨69759939669778, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69759939669778 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 7392290 (mod 8388608): B = 69762402774802 (mod 79164837199872), clock 43, endpoint 248885285141 + 282429536481 z. -/
def route441 : Chain :=
  ⟨⟨69762402774802, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69762402774802 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 7392379 (mod 8388608): B = 69763242684178 (mod 79164837199872), clock 43, endpoint 82962760538 + 94143178827 z. -/
def route442 : Chain :=
  ⟨⟨69763242684178, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69763242684178 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 7393008 (mod 8388608): B = 69769178672914 (mod 79164837199872), clock 43, endpoint 248909458925 + 282429536481 z. -/
def route443 : Chain :=
  ⟨⟨69769178672914, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69769178672914 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 7393133 (mod 8388608): B = 69770358320914 (mod 79164837199872), clock 43, endpoint 27657074162 + 31381059609 z. -/
def route444 : Chain :=
  ⟨⟨69770358320914, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69770358320914 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 7393280 (mod 8388608): B = 69771745586962 (mod 79164837199872), clock 43, endpoint 6720802650407 + 7625597484987 z. -/
def route445 : Chain :=
  ⟨⟨69771745586962, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69771745586962 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 7393420 (mod 8388608): B = 69773066792722 (mod 79164837199872), clock 43, endpoint 746769990701 + 847288609443 z. -/
def route446 : Chain :=
  ⟨⟨69773066792722, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69773066792722 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 7393840 (mod 8388608): B = 69777030410002 (mod 79164837199872), clock 43, endpoint 82979156963 + 94143178827 z. -/
def route447 : Chain :=
  ⟨⟨69777030410002, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69777030410002 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 7393924 (mod 8388608): B = 69777823133458 (mod 79164837199872), clock 43, endpoint 2240462691164 + 2541865828329 z. -/
def route448 : Chain :=
  ⟨⟨69777823133458, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69777823133458 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 7394308 (mod 8388608): B = 69781447012114 (mod 79164837199872), clock 43, endpoint 248953227617 + 282429536481 z. -/
def route449 : Chain :=
  ⟨⟨69781447012114, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69781447012114 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 7394563 (mod 8388608): B = 69783853494034 (mod 79164837199872), clock 43, endpoint 248961813014 + 282429536481 z. -/
def route450 : Chain :=
  ⟨⟨69783853494034, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69783853494034 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 7395038 (mod 8388608): B = 69788336156434 (mod 79164837199872), clock 43, endpoint 2240800248782 + 2541865828329 z. -/
def route451 : Chain :=
  ⟨⟨69788336156434, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69788336156434 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 7395151 (mod 8388608): B = 69789402558226 (mod 79164837199872), clock 43, endpoint 27664623326 + 31381059609 z. -/
def route452 : Chain :=
  ⟨⟨69789402558226, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69789402558226 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 7395179 (mod 8388608): B = 69789666799378 (mod 79164837199872), clock 43, endpoint 248982552641 + 282429536481 z. -/
def route453 : Chain :=
  ⟨⟨69789666799378, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69789666799378 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 7395234 (mod 8388608): B = 69790185844498 (mod 79164837199872), clock 43, endpoint 82994801465 + 94143178827 z. -/
def route454 : Chain :=
  ⟨⟨69790185844498, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69790185844498 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 7395388 (mod 8388608): B = 69791639170834 (mod 79164837199872), clock 43, endpoint 746968767896 + 847288609443 z. -/
def route455 : Chain :=
  ⟨⟨69791639170834, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69791639170834 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 7395422 (mod 8388608): B = 69791960035090 (mod 79164837199872), clock 43, endpoint 248990734019 + 282429536481 z. -/
def route456 : Chain :=
  ⟨⟨69791960035090, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69791960035090 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 7395431 (mod 8388608): B = 69792044969746 (mod 79164837199872), clock 43, endpoint 27665670782 + 31381059609 z. -/
def route457 : Chain :=
  ⟨⟨69792044969746, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69792044969746 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 7395514 (mod 8388608): B = 69792828256018 (mod 79164837199872), clock 43, endpoint 82997943833 + 94143178827 z. -/
def route458 : Chain :=
  ⟨⟨69792828256018, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69792828256018 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 7396057 (mod 8388608): B = 69797952646930 (mod 79164837199872), clock 43, endpoint 9222670865 + 10460353203 z. -/
def route459 : Chain :=
  ⟨⟨69797952646930, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69797952646930 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 7396061 (mod 8388608): B = 69797990395666 (mod 79164837199872), clock 43, endpoint 3074225285 + 3486784401 z. -/
def route460 : Chain :=
  ⟨⟨69797990395666, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69797990395666 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 7396119 (mod 8388608): B = 69798537752338 (mod 79164837199872), clock 43, endpoint 249014200772 + 282429536481 z. -/
def route461 : Chain :=
  ⟨⟨69798537752338, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69798537752338 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 7396350 (mod 8388608): B = 69800717741842 (mod 79164837199872), clock 43, endpoint 249021978131 + 282429536481 z. -/
def route462 : Chain :=
  ⟨⟨69800717741842, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69800717741842 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 7396547 (mod 8388608): B = 69802576867090 (mod 79164837199872), clock 43, endpoint 249028610771 + 282429536481 z. -/
def route463 : Chain :=
  ⟨⟨69802576867090, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69802576867090 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 7396590 (mod 8388608): B = 69802982666002 (mod 79164837199872), clock 43, endpoint 83010019502 + 94143178827 z. -/
def route464 : Chain :=
  ⟨⟨69802982666002, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69802982666002 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 7396615 (mod 8388608): B = 69803218595602 (mod 79164837199872), clock 43, endpoint 27670100024 + 31381059609 z. -/
def route465 : Chain :=
  ⟨⟨69803218595602, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69803218595602 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 7396799 (mod 8388608): B = 69804955037458 (mod 79164837199872), clock 43, endpoint 83012365055 + 94143178827 z. -/
def route466 : Chain :=
  ⟨⟨69804955037458, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69804955037458 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 7397218 (mod 8388608): B = 69808909217554 (mod 79164837199872), clock 43, endpoint 83017067384 + 94143178827 z. -/
def route467 : Chain :=
  ⟨⟨69808909217554, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69808909217554 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 7397290 (mod 8388608): B = 69809588694802 (mod 79164837199872), clock 43, endpoint 83017875422 + 94143178827 z. -/
def route468 : Chain :=
  ⟨⟨69809588694802, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69809588694802 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 7397335 (mod 8388608): B = 69810013368082 (mod 79164837199872), clock 43, endpoint 747165423995 + 847288609443 z. -/
def route469 : Chain :=
  ⟨⟨69810013368082, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69810013368082 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 7397871 (mod 8388608): B = 69815071698706 (mod 79164837199872), clock 43, endpoint 9224932871 + 10460353203 z. -/
def route470 : Chain :=
  ⟨⟨69815071698706, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69815071698706 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 7397879 (mod 8388608): B = 69815147196178 (mod 79164837199872), clock 43, endpoint 83024485616 + 94143178827 z. -/
def route471 : Chain :=
  ⟨⟨69815147196178, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69815147196178 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 7397887 (mod 8388608): B = 69815222693650 (mod 79164837199872), clock 43, endpoint 747221178575 + 847288609443 z. -/
def route472 : Chain :=
  ⟨⟨69815222693650, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69815222693650 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 7398111 (mod 8388608): B = 69817336622866 (mod 79164837199872), clock 43, endpoint 27675696431 + 31381059609 z. -/
def route473 : Chain :=
  ⟨⟨69817336622866, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69817336622866 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 7398312 (mod 8388608): B = 69819233496850 (mod 79164837199872), clock 43, endpoint 249088035188 + 282429536481 z. -/
def route474 : Chain :=
  ⟨⟨69819233496850, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69819233496850 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 7398464 (mod 8388608): B = 69820667948818 (mod 79164837199872), clock 43, endpoint 27677016974 + 31381059609 z. -/
def route475 : Chain :=
  ⟨⟨69820667948818, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69820667948818 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 7398617 (mod 8388608): B = 69822111837970 (mod 79164837199872), clock 43, endpoint 83032768001 + 94143178827 z. -/
def route476 : Chain :=
  ⟨⟨69822111837970, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69822111837970 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 7399166 (mod 8388608): B = 69827292851986 (mod 79164837199872), clock 43, endpoint 83038929284 + 94143178827 z. -/
def route477 : Chain :=
  ⟨⟨69827292851986, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69827292851986 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 7399332 (mod 8388608): B = 69828859424530 (mod 79164837199872), clock 43, endpoint 249122376776 + 282429536481 z. -/
def route478 : Chain :=
  ⟨⟨69828859424530, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69828859424530 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 7399576 (mod 8388608): B = 69831162097426 (mod 79164837199872), clock 43, endpoint 249130591823 + 282429536481 z. -/
def route479 : Chain :=
  ⟨⟨69831162097426, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69831162097426 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 7399642 (mod 8388608): B = 69831784951570 (mod 79164837199872), clock 43, endpoint 27681423770 + 31381059609 z. -/
def route480 : Chain :=
  ⟨⟨69831784951570, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69831784951570 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 7399655 (mod 8388608): B = 69831907634962 (mod 79164837199872), clock 43, endpoint 83044417205 + 94143178827 z. -/
def route481 : Chain :=
  ⟨⟨69831907634962, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69831907634962 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 7399924 (mod 8388608): B = 69834446237458 (mod 79164837199872), clock 43, endpoint 249142308365 + 282429536481 z. -/
def route482 : Chain :=
  ⟨⟨69834446237458, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69834446237458 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 7400052 (mod 8388608): B = 69835654197010 (mod 79164837199872), clock 43, endpoint 249146617898 + 282429536481 z. -/
def route483 : Chain :=
  ⟨⟨69835654197010, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69835654197010 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 7400174 (mod 8388608): B = 69836805533458 (mod 79164837199872), clock 43, endpoint 747452176265 + 847288609443 z. -/
def route484 : Chain :=
  ⟨⟨69836805533458, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69836805533458 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 7400234 (mod 8388608): B = 69837371764498 (mod 79164837199872), clock 43, endpoint 27683638391 + 31381059609 z. -/
def route485 : Chain :=
  ⟨⟨69837371764498, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69837371764498 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 7400259 (mod 8388608): B = 69837607694098 (mod 79164837199872), clock 43, endpoint 747460761659 + 847288609443 z. -/
def route486 : Chain :=
  ⟨⟨69837607694098, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69837607694098 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 7400393 (mod 8388608): B = 69838872276754 (mod 79164837199872), clock 43, endpoint 83052699590 + 94143178827 z. -/
def route487 : Chain :=
  ⟨⟨69838872276754, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69838872276754 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 7400767 (mod 8388608): B = 69842401783570 (mod 79164837199872), clock 43, endpoint 83056896893 + 94143178827 z. -/
def route488 : Chain :=
  ⟨⟨69842401783570, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69842401783570 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 7401272 (mod 8388608): B = 69847167561490 (mod 79164837199872), clock 43, endpoint 249187693133 + 282429536481 z. -/
def route489 : Chain :=
  ⟨⟨69847167561490, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69847167561490 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 7401394 (mod 8388608): B = 69848318897938 (mod 79164837199872), clock 43, endpoint 83063933552 + 94143178827 z. -/
def route490 : Chain :=
  ⟨⟨69848318897938, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69848318897938 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 7401484 (mod 8388608): B = 69849168244498 (mod 79164837199872), clock 43, endpoint 747584492384 + 847288609443 z. -/
def route491 : Chain :=
  ⟨⟨69849168244498, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69849168244498 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 7401977 (mod 8388608): B = 69853820776210 (mod 79164837199872), clock 43, endpoint 9230052935 + 10460353203 z. -/
def route492 : Chain :=
  ⟨⟨69853820776210, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69853820776210 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 7402500 (mod 8388608): B = 69858756423442 (mod 79164837199872), clock 43, endpoint 249229037711 + 282429536481 z. -/
def route493 : Chain :=
  ⟨⟨69858756423442, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69858756423442 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 7402658 (mod 8388608): B = 69860247498514 (mod 79164837199872), clock 43, endpoint 2243109215612 + 2541865828329 z. -/
def route494 : Chain :=
  ⟨⟨69860247498514, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69860247498514 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 7402895 (mod 8388608): B = 69862484111122 (mod 79164837199872), clock 43, endpoint 83080778888 + 94143178827 z. -/
def route495 : Chain :=
  ⟨⟨69862484111122, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69862484111122 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 7403358 (mod 8388608): B = 69866853527314 (mod 79164837199872), clock 43, endpoint 2243321325425 + 2541865828329 z. -/
def route496 : Chain :=
  ⟨⟨69866853527314, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69866853527314 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 7403614 (mod 8388608): B = 69869269446418 (mod 79164837199872), clock 43, endpoint 249266544113 + 282429536481 z. -/
def route497 : Chain :=
  ⟨⟨69869269446418, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69869269446418 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 7404135 (mod 8388608): B = 69874186219282 (mod 79164837199872), clock 43, endpoint 9232743899 + 10460353203 z. -/
def route498 : Chain :=
  ⟨⟨69874186219282, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69874186219282 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 7404140 (mod 8388608): B = 69874233405202 (mod 79164837199872), clock 43, endpoint 249284253599 + 282429536481 z. -/
def route499 : Chain :=
  ⟨⟨69874233405202, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69874233405202 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 7404144 (mod 8388608): B = 69874271153938 (mod 79164837199872), clock 43, endpoint 83094796091 + 94143178827 z. -/
def route500 : Chain :=
  ⟨⟨69874271153938, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69874271153938 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 7404318 (mod 8388608): B = 69875913223954 (mod 79164837199872), clock 43, endpoint 83096748848 + 94143178827 z. -/
def route501 : Chain :=
  ⟨⟨69875913223954, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69875913223954 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 7404513 (mod 8388608): B = 69877753474834 (mod 79164837199872), clock 43, endpoint 747890435540 + 847288609443 z. -/
def route502 : Chain :=
  ⟨⟨69877753474834, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69877753474834 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 7404563 (mod 8388608): B = 69878225334034 (mod 79164837199872), clock 43, endpoint 747895485773 + 847288609443 z. -/
def route503 : Chain :=
  ⟨⟨69878225334034, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69878225334034 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 7404690 (mod 8388608): B = 69879423856402 (mod 79164837199872), clock 43, endpoint 27700307903 + 31381059609 z. -/
def route504 : Chain :=
  ⟨⟨69879423856402, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69879423856402 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 7404996 (mod 8388608): B = 69882311634706 (mod 79164837199872), clock 43, endpoint 249313073600 + 282429536481 z. -/
def route505 : Chain :=
  ⟨⟨69882311634706, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69882311634706 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 7405034 (mod 8388608): B = 69882670247698 (mod 79164837199872), clock 43, endpoint 249314352995 + 282429536481 z. -/
def route506 : Chain :=
  ⟨⟨69882670247698, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69882670247698 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 7405120 (mod 8388608): B = 69883481845522 (mod 79164837199872), clock 43, endpoint 83105749487 + 94143178827 z. -/
def route507 : Chain :=
  ⟨⟨69883481845522, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69883481845522 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 7405135 (mod 8388608): B = 69883623403282 (mod 79164837199872), clock 43, endpoint 249317753483 + 282429536481 z. -/
def route508 : Chain :=
  ⟨⟨69883623403282, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69883623403282 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 7405501 (mod 8388608): B = 69887077412626 (mod 79164837199872), clock 43, endpoint 27703341785 + 31381059609 z. -/
def route509 : Chain :=
  ⟨⟨69887077412626, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69887077412626 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 7405598 (mod 8388608): B = 69887992819474 (mod 79164837199872), clock 43, endpoint 249333341870 + 282429536481 z. -/
def route510 : Chain :=
  ⟨⟨69887992819474, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69887992819474 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 7405769 (mod 8388608): B = 69889606577938 (mod 79164837199872), clock 43, endpoint 27704344349 + 31381059609 z. -/
def route511 : Chain :=
  ⟨⟨69889606577938, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69889606577938 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 7405839 (mod 8388608): B = 69890267180818 (mod 79164837199872), clock 43, endpoint 27704606213 + 31381059609 z. -/
def route512 : Chain :=
  ⟨⟨69890267180818, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69890267180818 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 7406093 (mod 8388608): B = 69892664225554 (mod 79164837199872), clock 43, endpoint 27705556406 + 31381059609 z. -/
def route513 : Chain :=
  ⟨⟨69892664225554, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69892664225554 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 7406302 (mod 8388608): B = 69894636597010 (mod 79164837199872), clock 43, endpoint 83119014767 + 94143178827 z. -/
def route514 : Chain :=
  ⟨⟨69894636597010, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69894636597010 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 7406404 (mod 8388608): B = 69895599189778 (mod 79164837199872), clock 43, endpoint 748081435376 + 847288609443 z. -/
def route515 : Chain :=
  ⟨⟨69895599189778, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69895599189778 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 7406431 (mod 8388608): B = 69895853993746 (mod 79164837199872), clock 43, endpoint 27706820834 + 31381059609 z. -/
def route516 : Chain :=
  ⟨⟨69895853993746, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69895853993746 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 7406447 (mod 8388608): B = 69896004988690 (mod 79164837199872), clock 43, endpoint 83120642066 + 94143178827 z. -/
def route517 : Chain :=
  ⟨⟨69896004988690, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69896004988690 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 7406617 (mod 8388608): B = 69897609309970 (mod 79164837199872), clock 43, endpoint 9235838882 + 10460353203 z. -/
def route518 : Chain :=
  ⟨⟨69897609309970, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69897609309970 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 7406747 (mod 8388608): B = 69898836143890 (mod 79164837199872), clock 43, endpoint 249372026660 + 282429536481 z. -/
def route519 : Chain :=
  ⟨⟨69898836143890, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69898836143890 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 7408196 (mod 8388608): B = 69912510623506 (mod 79164837199872), clock 43, endpoint 748262435750 + 847288609443 z. -/
def route520 : Chain :=
  ⟨⟨69912510623506, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69912510623506 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 7408489 (mod 8388608): B = 69915275718418 (mod 79164837199872), clock 43, endpoint 9238173212 + 10460353203 z. -/
def route521 : Chain :=
  ⟨⟨69915275718418, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69915275718418 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 7408589 (mod 8388608): B = 69916219436818 (mod 79164837199872), clock 43, endpoint 27714893726 + 31381059609 z. -/
def route522 : Chain :=
  ⟨⟨69916219436818, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69916219436818 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 7408600 (mod 8388608): B = 69916323245842 (mod 79164837199872), clock 43, endpoint 83144804627 + 94143178827 z. -/
def route523 : Chain :=
  ⟨⟨69916323245842, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69916323245842 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 7408738 (mod 8388608): B = 69917625577234 (mod 79164837199872), clock 43, endpoint 27715451123 + 31381059609 z. -/
def route524 : Chain :=
  ⟨⟨69917625577234, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69917625577234 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 7408766 (mod 8388608): B = 69917889818386 (mod 79164837199872), clock 43, endpoint 249440002805 + 282429536481 z. -/
def route525 : Chain :=
  ⟨⟨69917889818386, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69917889818386 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 7409056 (mod 8388608): B = 69920626601746 (mod 79164837199872), clock 43, endpoint 249449766590 + 282429536481 z. -/
def route526 : Chain :=
  ⟨⟨69920626601746, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69920626601746 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 7409245 (mod 8388608): B = 69922410229522 (mod 79164837199872), clock 43, endpoint 249456129887 + 282429536481 z. -/
def route527 : Chain :=
  ⟨⟨69922410229522, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69922410229522 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 7409254 (mod 8388608): B = 69922495164178 (mod 79164837199872), clock 43, endpoint 27717381434 + 31381059609 z. -/
def route528 : Chain :=
  ⟨⟨69922495164178, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69922495164178 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 7409328 (mod 8388608): B = 69923193515794 (mod 79164837199872), clock 43, endpoint 6735390957362 + 7625597484987 z. -/
def route529 : Chain :=
  ⟨⟨69923193515794, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69923193515794 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 7409456 (mod 8388608): B = 69924401475346 (mod 79164837199872), clock 43, endpoint 748389701639 + 847288609443 z. -/
def route530 : Chain :=
  ⟨⟨69924401475346, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69924401475346 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 7409522 (mod 8388608): B = 69925024329490 (mod 79164837199872), clock 43, endpoint 249465455984 + 282429536481 z. -/
def route531 : Chain :=
  ⟨⟨69925024329490, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69925024329490 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 7409974 (mod 8388608): B = 69929289936658 (mod 79164837199872), clock 43, endpoint 249480674021 + 282429536481 z. -/
def route532 : Chain :=
  ⟨⟨69929289936658, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69929289936658 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 7410265 (mod 8388608): B = 69932036157202 (mod 79164837199872), clock 43, endpoint 9240387833 + 10460353203 z. -/
def route533 : Chain :=
  ⟨⟨69932036157202, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69932036157202 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 7410543 (mod 8388608): B = 69934659694354 (mod 79164837199872), clock 43, endpoint 27722203472 + 31381059609 z. -/
def route534 : Chain :=
  ⟨⟨69934659694354, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69934659694354 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 7411455 (mod 8388608): B = 69943266406162 (mod 79164837199872), clock 43, endpoint 83176845554 + 94143178827 z. -/
def route535 : Chain :=
  ⟨⟨69943266406162, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69943266406162 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 7411475 (mod 8388608): B = 69943455149842 (mod 79164837199872), clock 43, endpoint 748593630074 + 847288609443 z. -/
def route536 : Chain :=
  ⟨⟨69943455149842, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69943455149842 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 7411549 (mod 8388608): B = 69944153501458 (mod 79164837199872), clock 43, endpoint 748601104421 + 847288609443 z. -/
def route537 : Chain :=
  ⟨⟨69944153501458, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69944153501458 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 7411707 (mod 8388608): B = 69945644576530 (mod 79164837199872), clock 43, endpoint 748617063158 + 847288609443 z. -/
def route538 : Chain :=
  ⟨⟨69945644576530, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69945644576530 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 7411890 (mod 8388608): B = 69947371581202 (mod 79164837199872), clock 43, endpoint 249545182340 + 282429536481 z. -/
def route539 : Chain :=
  ⟨⟨69947371581202, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69947371581202 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 7412444 (mod 8388608): B = 69952599781138 (mod 79164837199872), clock 43, endpoint 2246074510808 + 2541865828329 z. -/
def route540 : Chain :=
  ⟨⟨69952599781138, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69952599781138 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 7412499 (mod 8388608): B = 69953118826258 (mod 79164837199872), clock 43, endpoint 83188562096 + 94143178827 z. -/
def route541 : Chain :=
  ⟨⟨69953118826258, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69953118826258 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 7413668 (mod 8388608): B = 69964150894354 (mod 79164837199872), clock 43, endpoint 748815133322 + 847288609443 z. -/
def route542 : Chain :=
  ⟨⟨69964150894354, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69964150894354 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 7413680 (mod 8388608): B = 69964264140562 (mod 79164837199872), clock 43, endpoint 748816345379 + 847288609443 z. -/
def route543 : Chain :=
  ⟨⟨69964264140562, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69964264140562 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 7413715 (mod 8388608): B = 69964594442002 (mod 79164837199872), clock 43, endpoint 748819880543 + 847288609443 z. -/
def route544 : Chain :=
  ⟨⟨69964594442002, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69964594442002 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 7413721 (mod 8388608): B = 69964651065106 (mod 79164837199872), clock 43, endpoint 9244697366 + 10460353203 z. -/
def route545 : Chain :=
  ⟨⟨69964651065106, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69964651065106 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 7413779 (mod 8388608): B = 69965198421778 (mod 79164837199872), clock 43, endpoint 249608781614 + 282429536481 z. -/
def route546 : Chain :=
  ⟨⟨69965198421778, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69965198421778 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 7414288 (mod 8388608): B = 69970001948434 (mod 79164837199872), clock 43, endpoint 748877756219 + 847288609443 z. -/
def route547 : Chain :=
  ⟨⟨69970001948434, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69970001948434 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 7414379 (mod 8388608): B = 69970860732178 (mod 79164837199872), clock 43, endpoint 83209660850 + 94143178827 z. -/
def route548 : Chain :=
  ⟨⟨69970860732178, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69970860732178 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 7414589 (mod 8388608): B = 69972842540818 (mod 79164837199872), clock 43, endpoint 83212017626 + 94143178827 z. -/
def route549 : Chain :=
  ⟨⟨69972842540818, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69972842540818 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 7414621 (mod 8388608): B = 69973144530706 (mod 79164837199872), clock 43, endpoint 748911390779 + 847288609443 z. -/
def route550 : Chain :=
  ⟨⟨69973144530706, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69973144530706 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 7414817 (mod 8388608): B = 69974994218770 (mod 79164837199872), clock 43, endpoint 748931187692 + 847288609443 z. -/
def route551 : Chain :=
  ⟨⟨69974994218770, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69974994218770 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 7415026 (mod 8388608): B = 69976966590226 (mod 79164837199872), clock 43, endpoint 748952297669 + 847288609443 z. -/
def route552 : Chain :=
  ⟨⟨69976966590226, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69976966590226 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 7415107 (mod 8388608): B = 69977731002130 (mod 79164837199872), clock 43, endpoint 748960479047 + 847288609443 z. -/
def route553 : Chain :=
  ⟨⟨69977731002130, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69977731002130 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 7415483 (mod 8388608): B = 69981279383314 (mod 79164837199872), clock 43, endpoint 27740683586 + 31381059609 z. -/
def route554 : Chain :=
  ⟨⟨69981279383314, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69981279383314 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 7415517 (mod 8388608): B = 69981600247570 (mod 79164837199872), clock 43, endpoint 9246936926 + 10460353203 z. -/
def route555 : Chain :=
  ⟨⟨69981600247570, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69981600247570 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 7415558 (mod 8388608): B = 69981987172114 (mod 79164837199872), clock 43, endpoint 249668677385 + 282429536481 z. -/
def route556 : Chain :=
  ⟨⟨69981987172114, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69981987172114 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 7415911 (mod 8388608): B = 69985318498066 (mod 79164837199872), clock 43, endpoint 83226854090 + 94143178827 z. -/
def route557 : Chain :=
  ⟨⟨69985318498066, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69985318498066 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 7415945 (mod 8388608): B = 69985639362322 (mod 79164837199872), clock 43, endpoint 83227235663 + 94143178827 z. -/
def route558 : Chain :=
  ⟨⟨69985639362322, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69985639362322 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 7416135 (mod 8388608): B = 69987432427282 (mod 79164837199872), clock 43, endpoint 249688103951 + 282429536481 z. -/
def route559 : Chain :=
  ⟨⟨69987432427282, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69987432427282 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 7416276 (mod 8388608): B = 69988763070226 (mod 79164837199872), clock 43, endpoint 749078553509 + 847288609443 z. -/
def route560 : Chain :=
  ⟨⟨69988763070226, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69988763070226 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 7416658 (mod 8388608): B = 69992368074514 (mod 79164837199872), clock 43, endpoint 249705712433 + 282429536481 z. -/
def route561 : Chain :=
  ⟨⟨69992368074514, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69992368074514 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 7416701 (mod 8388608): B = 69992773873426 (mod 79164837199872), clock 43, endpoint 9248413340 + 10460353203 z. -/
def route562 : Chain :=
  ⟨⟨69992773873426, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69992773873426 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 7416987 (mod 8388608): B = 69995472908050 (mod 79164837199872), clock 43, endpoint 749150367833 + 847288609443 z. -/
def route563 : Chain :=
  ⟨⟨69995472908050, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69995472908050 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 7417161 (mod 8388608): B = 69997114978066 (mod 79164837199872), clock 43, endpoint 6742511483816 + 7625597484987 z. -/
def route564 : Chain :=
  ⟨⟨69997114978066, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69997114978066 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 7417170 (mod 8388608): B = 69997199912722 (mod 79164837199872), clock 43, endpoint 83240983523 + 94143178827 z. -/
def route565 : Chain :=
  ⟨⟨69997199912722, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69997199912722 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 7417250 (mod 8388608): B = 69997954887442 (mod 79164837199872), clock 43, endpoint 249725644022 + 282429536481 z. -/
def route566 : Chain :=
  ⟨⟨69997954887442, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69997954887442 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 7417504 (mod 8388608): B = 70000351932178 (mod 79164837199872), clock 43, endpoint 27748243973 + 31381059609 z. -/
def route567 : Chain :=
  ⟨⟨70000351932178, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70000351932178 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 7417532 (mod 8388608): B = 70000616173330 (mod 79164837199872), clock 43, endpoint 749205415379 + 847288609443 z. -/
def route568 : Chain :=
  ⟨⟨70000616173330, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70000616173330 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 7417579 (mod 8388608): B = 70001059720978 (mod 79164837199872), clock 43, endpoint 749210162600 + 847288609443 z. -/
def route569 : Chain :=
  ⟨⟨70001059720978, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70001059720978 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 7417788 (mod 8388608): B = 70003032092434 (mod 79164837199872), clock 43, endpoint 749231272577 + 847288609443 z. -/
def route570 : Chain :=
  ⟨⟨70003032092434, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70003032092434 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 7417931 (mod 8388608): B = 70004381609746 (mod 79164837199872), clock 43, endpoint 83249524028 + 94143178827 z. -/
def route571 : Chain :=
  ⟨⟨70004381609746, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70004381609746 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 7417953 (mod 8388608): B = 70004589227794 (mod 79164837199872), clock 43, endpoint 27749923643 + 31381059609 z. -/
def route572 : Chain :=
  ⟨⟨70004589227794, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70004589227794 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 7418486 (mod 8388608): B = 70009619246866 (mod 79164837199872), clock 43, endpoint 83255752649 + 94143178827 z. -/
def route573 : Chain :=
  ⟨⟨70009619246866, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70009619246866 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 7418499 (mod 8388608): B = 70009741930258 (mod 79164837199872), clock 43, endpoint 749303086898 + 847288609443 z. -/
def route574 : Chain :=
  ⟨⟨70009741930258, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70009741930258 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 7418521 (mod 8388608): B = 70009949548306 (mod 79164837199872), clock 43, endpoint 83256145445 + 94143178827 z. -/
def route575 : Chain :=
  ⟨⟨70009949548306, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70009949548306 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 7419203 (mod 8388608): B = 70016385707794 (mod 79164837199872), clock 43, endpoint 749374194188 + 847288609443 z. -/
def route576 : Chain :=
  ⟨⟨70016385707794, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70016385707794 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 7419635 (mod 8388608): B = 70020462571282 (mod 79164837199872), clock 43, endpoint 83268647579 + 94143178827 z. -/
def route577 : Chain :=
  ⟨⟨70020462571282, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70020462571282 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 7420073 (mod 8388608): B = 70024596057874 (mod 79164837199872), clock 43, endpoint 249820689422 + 282429536481 z. -/
def route578 : Chain :=
  ⟨⟨70024596057874, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70024596057874 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 7420347 (mod 8388608): B = 70027181846290 (mod 79164837199872), clock 43, endpoint 249829914512 + 282429536481 z. -/
def route579 : Chain :=
  ⟨⟨70027181846290, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70027181846290 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 7420382 (mod 8388608): B = 70027512147730 (mod 79164837199872), clock 43, endpoint 249831092900 + 282429536481 z. -/
def route580 : Chain :=
  ⟨⟨70027512147730, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70027512147730 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 7421122 (mod 8388608): B = 70034495663890 (mod 79164837199872), clock 43, endpoint 9253926200 + 10460353203 z. -/
def route581 : Chain :=
  ⟨⟨70034495663890, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70034495663890 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 7421161 (mod 8388608): B = 70034863714066 (mod 79164837199872), clock 43, endpoint 27761924495 + 31381059609 z. -/
def route582 : Chain :=
  ⟨⟨70034863714066, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70034863714066 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 7421267 (mod 8388608): B = 70035864055570 (mod 79164837199872), clock 43, endpoint 249860889278 + 282429536481 z. -/
def route583 : Chain :=
  ⟨⟨70035864055570, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70035864055570 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 7422029 (mod 8388608): B = 70043055189778 (mod 79164837199872), clock 43, endpoint 9255057203 + 10460353203 z. -/
def route584 : Chain :=
  ⟨⟨70043055189778, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70043055189778 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 7422030 (mod 8388608): B = 70043064626962 (mod 79164837199872), clock 43, endpoint 27765175349 + 31381059609 z. -/
def route585 : Chain :=
  ⟨⟨70043064626962, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70043064626962 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 7422064 (mod 8388608): B = 70043385491218 (mod 79164837199872), clock 43, endpoint 249887722853 + 282429536481 z. -/
def route586 : Chain :=
  ⟨⟨70043385491218, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70043385491218 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 7422766 (mod 8388608): B = 70050010394386 (mod 79164837199872), clock 43, endpoint 749734073840 + 847288609443 z. -/
def route587 : Chain :=
  ⟨⟨70050010394386, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70050010394386 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 7423044 (mod 8388608): B = 70052633931538 (mod 79164837199872), clock 43, endpoint 749762153138 + 847288609443 z. -/
def route588 : Chain :=
  ⟨⟨70052633931538, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70052633931538 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 7423049 (mod 8388608): B = 70052681117458 (mod 79164837199872), clock 43, endpoint 83306962019 + 94143178827 z. -/
def route589 : Chain :=
  ⟨⟨70052681117458, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70052681117458 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 7423534 (mod 8388608): B = 70057258151698 (mod 79164837199872), clock 43, endpoint 83312405048 + 94143178827 z. -/
def route590 : Chain :=
  ⟨⟨70057258151698, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70057258151698 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 7424121 (mod 8388608): B = 70062797778706 (mod 79164837199872), clock 43, endpoint 27772997600 + 31381059609 z. -/
def route591 : Chain :=
  ⟨⟨70062797778706, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70062797778706 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 7424126 (mod 8388608): B = 70062844964626 (mod 79164837199872), clock 43, endpoint 83319048911 + 94143178827 z. -/
def route592 : Chain :=
  ⟨⟨70062844964626, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70062844964626 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 7424448 (mod 8388608): B = 70065883737874 (mod 79164837199872), clock 43, endpoint 749903963699 + 847288609443 z. -/
def route593 : Chain :=
  ⟨⟨70065883737874, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70065883737874 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 7424466 (mod 8388608): B = 70066053607186 (mod 79164837199872), clock 43, endpoint 249968593928 + 282429536481 z. -/
def route594 : Chain :=
  ⟨⟨70066053607186, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70066053607186 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 7424753 (mod 8388608): B = 70068762078994 (mod 79164837199872), clock 43, endpoint 83326085570 + 94143178827 z. -/
def route595 : Chain :=
  ⟨⟨70068762078994, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70068762078994 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 7424796 (mod 8388608): B = 70069167877906 (mod 79164837199872), clock 43, endpoint 749939113325 + 847288609443 z. -/
def route596 : Chain :=
  ⟨⟨70069167877906, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70069167877906 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 7425023 (mod 8388608): B = 70071310118674 (mod 79164837199872), clock 43, endpoint 249987347129 + 282429536481 z. -/
def route597 : Chain :=
  ⟨⟨70071310118674, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70071310118674 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 7425299 (mod 8388608): B = 70073914781458 (mod 79164837199872), clock 43, endpoint 749989918676 + 847288609443 z. -/
def route598 : Chain :=
  ⟨⟨70073914781458, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70073914781458 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 7425534 (mod 8388608): B = 70076132519698 (mod 79164837199872), clock 43, endpoint 250004551592 + 282429536481 z. -/
def route599 : Chain :=
  ⟨⟨70076132519698, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70076132519698 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 7425786 (mod 8388608): B = 70078510690066 (mod 79164837199872), clock 43, endpoint 27779226221 + 31381059609 z. -/
def route600 : Chain :=
  ⟨⟨70078510690066, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70078510690066 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 7425974 (mod 8388608): B = 70080284880658 (mod 79164837199872), clock 43, endpoint 83339788538 + 94143178827 z. -/
def route601 : Chain :=
  ⟨⟨70080284880658, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70080284880658 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 7426214 (mod 8388608): B = 70082549804818 (mod 79164837199872), clock 43, endpoint 83342481995 + 94143178827 z. -/
def route602 : Chain :=
  ⟨⟨70082549804818, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70082549804818 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 7426668 (mod 8388608): B = 70086834286354 (mod 79164837199872), clock 43, endpoint 83347577120 + 94143178827 z. -/
def route603 : Chain :=
  ⟨⟨70086834286354, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70086834286354 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 7426822 (mod 8388608): B = 70088287612690 (mod 79164837199872), clock 43, endpoint 250047916265 + 282429536481 z. -/
def route604 : Chain :=
  ⟨⟨70088287612690, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70088287612690 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 7427328 (mod 8388608): B = 70093062827794 (mod 79164837199872), clock 43, endpoint 83354984129 + 94143178827 z. -/
def route605 : Chain :=
  ⟨⟨70093062827794, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70093062827794 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 7427523 (mod 8388608): B = 70094903078674 (mod 79164837199872), clock 43, endpoint 750214553069 + 847288609443 z. -/
def route606 : Chain :=
  ⟨⟨70094903078674, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70094903078674 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 7427874 (mod 8388608): B = 70098215530258 (mod 79164837199872), clock 43, endpoint 27787037249 + 31381059609 z. -/
def route607 : Chain :=
  ⟨⟨70098215530258, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70098215530258 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 7428319 (mod 8388608): B = 70102415077138 (mod 79164837199872), clock 43, endpoint 250098317597 + 282429536481 z. -/
def route608 : Chain :=
  ⟨⟨70102415077138, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70102415077138 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 7428539 (mod 8388608): B = 70104491257618 (mod 79164837199872), clock 43, endpoint 250105724606 + 282429536481 z. -/
def route609 : Chain :=
  ⟨⟨70104491257618, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70104491257618 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 7428641 (mod 8388608): B = 70105453850386 (mod 79164837199872), clock 43, endpoint 750327476294 + 847288609443 z. -/
def route610 : Chain :=
  ⟨⟨70105453850386, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70105453850386 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 7429012 (mod 8388608): B = 70108955045650 (mod 79164837199872), clock 43, endpoint 750364949027 + 847288609443 z. -/
def route611 : Chain :=
  ⟨⟨70108955045650, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70108955045650 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 7429380 (mod 8388608): B = 70112427929362 (mod 79164837199872), clock 43, endpoint 750402118748 + 847288609443 z. -/
def route612 : Chain :=
  ⟨⟨70112427929362, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70112427929362 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 7429398 (mod 8388608): B = 70112597798674 (mod 79164837199872), clock 43, endpoint 250134645611 + 282429536481 z. -/
def route613 : Chain :=
  ⟨⟨70112597798674, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70112597798674 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 7430494 (mod 8388608): B = 70122940952338 (mod 79164837199872), clock 43, endpoint 750514637954 + 847288609443 z. -/
def route614 : Chain :=
  ⟨⟨70122940952338, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70122940952338 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 7430775 (mod 8388608): B = 70125592801042 (mod 79164837199872), clock 43, endpoint 83393668919 + 94143178827 z. -/
def route615 : Chain :=
  ⟨⟨70125592801042, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70125592801042 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 7430930 (mod 8388608): B = 70127055564562 (mod 79164837199872), clock 43, endpoint 2251676027981 + 2541865828329 z. -/
def route616 : Chain :=
  ⟨⟨70127055564562, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70127055564562 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 7431076 (mod 8388608): B = 70128433393426 (mod 79164837199872), clock 43, endpoint 27799015655 + 31381059609 z. -/
def route617 : Chain :=
  ⟨⟨70128433393426, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70128433393426 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 7431359 (mod 8388608): B = 70131104116498 (mod 79164837199872), clock 43, endpoint 27800074334 + 31381059609 z. -/
def route618 : Chain :=
  ⟨⟨70131104116498, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70131104116498 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 7431940 (mod 8388608): B = 70136587120402 (mod 79164837199872), clock 43, endpoint 750660690710 + 847288609443 z. -/
def route619 : Chain :=
  ⟨⟨70136587120402, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70136587120402 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 7432171 (mod 8388608): B = 70138767109906 (mod 79164837199872), clock 43, endpoint 83409335867 + 94143178827 z. -/
def route620 : Chain :=
  ⟨⟨70138767109906, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70138767109906 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 7432446 (mod 8388608): B = 70141362335506 (mod 79164837199872), clock 43, endpoint 83412422120 + 94143178827 z. -/
def route621 : Chain :=
  ⟨⟨70141362335506, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70141362335506 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 7432478 (mod 8388608): B = 70141664325394 (mod 79164837199872), clock 43, endpoint 750715031225 + 847288609443 z. -/
def route622 : Chain :=
  ⟨⟨70141664325394, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70141664325394 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 7433002 (mod 8388608): B = 70146609409810 (mod 79164837199872), clock 43, endpoint 750767957678 + 847288609443 z. -/
def route623 : Chain :=
  ⟨⟨70146609409810, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70146609409810 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 7433147 (mod 8388608): B = 70147977801490 (mod 79164837199872), clock 43, endpoint 750782603351 + 847288609443 z. -/
def route624 : Chain :=
  ⟨⟨70147977801490, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70147977801490 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 7433308 (mod 8388608): B = 70149497188114 (mod 79164837199872), clock 43, endpoint 250266288368 + 282429536481 z. -/
def route625 : Chain :=
  ⟨⟨70149497188114, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70149497188114 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 7433351 (mod 8388608): B = 70149902987026 (mod 79164837199872), clock 43, endpoint 83422578701 + 94143178827 z. -/
def route626 : Chain :=
  ⟨⟨70149902987026, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70149902987026 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 7433584 (mod 8388608): B = 70152101850898 (mod 79164837199872), clock 43, endpoint 750826742393 + 847288609443 z. -/
def route627 : Chain :=
  ⟨⟨70152101850898, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70152101850898 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 7433737 (mod 8388608): B = 70153545740050 (mod 79164837199872), clock 43, endpoint 83426910680 + 94143178827 z. -/
def route628 : Chain :=
  ⟨⟨70153545740050, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70153545740050 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 7433854 (mod 8388608): B = 70154649890578 (mod 79164837199872), clock 43, endpoint 250284671219 + 282429536481 z. -/
def route629 : Chain :=
  ⟨⟨70154649890578, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70154649890578 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 7434047 (mod 8388608): B = 70156471267090 (mod 79164837199872), clock 43, endpoint 83430389729 + 94143178827 z. -/
def route630 : Chain :=
  ⟨⟨70156471267090, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70156471267090 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 7434141 (mod 8388608): B = 70157358362386 (mod 79164837199872), clock 43, endpoint 27810481556 + 31381059609 z. -/
def route631 : Chain :=
  ⟨⟨70157358362386, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70157358362386 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 7434167 (mod 8388608): B = 70157603729170 (mod 79164837199872), clock 43, endpoint 2252656884359 + 2541865828329 z. -/
def route632 : Chain :=
  ⟨⟨70157603729170, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70157603729170 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 7434319 (mod 8388608): B = 70159038181138 (mod 79164837199872), clock 43, endpoint 27811147439 + 31381059609 z. -/
def route633 : Chain :=
  ⟨⟨70159038181138, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70159038181138 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 7434434 (mod 8388608): B = 70160123457298 (mod 79164837199872), clock 43, endpoint 83434732931 + 94143178827 z. -/
def route634 : Chain :=
  ⟨⟨70160123457298, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70160123457298 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 7434584 (mod 8388608): B = 70161539034898 (mod 79164837199872), clock 43, endpoint 2252783241200 + 2541865828329 z. -/
def route635 : Chain :=
  ⟨⟨70161539034898, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70161539034898 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 7435026 (mod 8388608): B = 70165710270226 (mod 79164837199872), clock 43, endpoint 83441376794 + 94143178827 z. -/
def route636 : Chain :=
  ⟨⟨70165710270226, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70165710270226 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 7435286 (mod 8388608): B = 70168163938066 (mod 79164837199872), clock 43, endpoint 750998652347 + 847288609443 z. -/
def route637 : Chain :=
  ⟨⟨70168163938066, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70168163938066 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 7435396 (mod 8388608): B = 70169202028306 (mod 79164837199872), clock 43, endpoint 2253029288582 + 2541865828329 z. -/
def route638 : Chain :=
  ⟨⟨70169202028306, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70169202028306 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 7435507 (mod 8388608): B = 70170249555730 (mod 79164837199872), clock 43, endpoint 751020974381 + 847288609443 z. -/
def route639 : Chain :=
  ⟨⟨70170249555730, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70170249555730 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 7435615 (mod 8388608): B = 70171268771602 (mod 79164837199872), clock 43, endpoint 83447986988 + 94143178827 z. -/
def route640 : Chain :=
  ⟨⟨70171268771602, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70171268771602 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 7435718 (mod 8388608): B = 70172240801554 (mod 79164837199872), clock 43, endpoint 83449142930 + 94143178827 z. -/
def route641 : Chain :=
  ⟨⟨70172240801554, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70172240801554 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 7435981 (mod 8388608): B = 70174722780946 (mod 79164837199872), clock 43, endpoint 250356283535 + 282429536481 z. -/
def route642 : Chain :=
  ⟨⟨70174722780946, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70174722780946 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 7436194 (mod 8388608): B = 70176732901138 (mod 79164837199872), clock 43, endpoint 27818161652 + 31381059609 z. -/
def route643 : Chain :=
  ⟨⟨70176732901138, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70176732901138 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 7436199 (mod 8388608): B = 70176780087058 (mod 79164837199872), clock 43, endpoint 9272726786 + 10460353203 z. -/
def route644 : Chain :=
  ⟨⟨70176780087058, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70176780087058 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 7436762 (mod 8388608): B = 70182093221650 (mod 79164837199872), clock 43, endpoint 83460859472 + 94143178827 z. -/
def route645 : Chain :=
  ⟨⟨70182093221650, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70182093221650 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 7437007 (mod 8388608): B = 70184405331730 (mod 79164837199872), clock 43, endpoint 83463609044 + 94143178827 z. -/
def route646 : Chain :=
  ⟨⟨70184405331730, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70184405331730 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 7437079 (mod 8388608): B = 70185084808978 (mod 79164837199872), clock 43, endpoint 83464417082 + 94143178827 z. -/
def route647 : Chain :=
  ⟨⟨70185084808978, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70185084808978 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 7437334 (mod 8388608): B = 70187491290898 (mod 79164837199872), clock 43, endpoint 2253616529753 + 2541865828329 z. -/
def route648 : Chain :=
  ⟨⟨70187491290898, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70187491290898 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 7437424 (mod 8388608): B = 70188340637458 (mod 79164837199872), clock 43, endpoint 2253643801013 + 2541865828329 z. -/
def route649 : Chain :=
  ⟨⟨70188340637458, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70188340637458 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 7437500 (mod 8388608): B = 70189057863442 (mod 79164837199872), clock 43, endpoint 2253666830078 + 2541865828329 z. -/
def route650 : Chain :=
  ⟨⟨70189057863442, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70189057863442 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 7437970 (mod 8388608): B = 70193493339922 (mod 79164837199872), clock 43, endpoint 27824805515 + 31381059609 z. -/
def route651 : Chain :=
  ⟨⟨70193493339922, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70193493339922 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 7438448 (mod 8388608): B = 70198004313874 (mod 79164837199872), clock 43, endpoint 2253954087371 + 2541865828329 z. -/
def route652 : Chain :=
  ⟨⟨70198004313874, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70198004313874 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 7438680 (mod 8388608): B = 70200193740562 (mod 79164837199872), clock 43, endpoint 2254024386623 + 2541865828329 z. -/
def route653 : Chain :=
  ⟨⟨70200193740562, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70200193740562 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 7438763 (mod 8388608): B = 70200977026834 (mod 79164837199872), clock 43, endpoint 250449948533 + 282429536481 z. -/
def route654 : Chain :=
  ⟨⟨70200977026834, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70200977026834 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 7439406 (mod 8388608): B = 70207045136146 (mod 79164837199872), clock 43, endpoint 751414791602 + 847288609443 z. -/
def route655 : Chain :=
  ⟨⟨70207045136146, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70207045136146 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 7439792 (mod 8388608): B = 70210687889170 (mod 79164837199872), clock 43, endpoint 751453779404 + 847288609443 z. -/
def route656 : Chain :=
  ⟨⟨70210687889170, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70210687889170 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 7439826 (mod 8388608): B = 70211008753426 (mod 79164837199872), clock 43, endpoint 83495245952 + 94143178827 z. -/
def route657 : Chain :=
  ⟨⟨70211008753426, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70211008753426 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 7440418 (mod 8388608): B = 70216595566354 (mod 79164837199872), clock 43, endpoint 83501889815 + 94143178827 z. -/
def route658 : Chain :=
  ⟨⟨70216595566354, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70216595566354 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 7440573 (mod 8388608): B = 70218058329874 (mod 79164837199872), clock 43, endpoint 250510888019 + 282429536481 z. -/
def route659 : Chain :=
  ⟨⟨70218058329874, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70218058329874 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 7440813 (mod 8388608): B = 70220323254034 (mod 79164837199872), clock 43, endpoint 83506322798 + 94143178827 z. -/
def route660 : Chain :=
  ⟨⟨70220323254034, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70220323254034 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 7441095 (mod 8388608): B = 70222984539922 (mod 79164837199872), clock 43, endpoint 250528462832 + 282429536481 z. -/
def route661 : Chain :=
  ⟨⟨70222984539922, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70222984539922 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 7441137 (mod 8388608): B = 70223380901650 (mod 79164837199872), clock 43, endpoint 27836652989 + 31381059609 z. -/
def route662 : Chain :=
  ⟨⟨70223380901650, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70223380901650 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 7441392 (mod 8388608): B = 70225787383570 (mod 79164837199872), clock 43, endpoint 83512820765 + 94143178827 z. -/
def route663 : Chain :=
  ⟨⟨70225787383570, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70225787383570 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 7441430 (mod 8388608): B = 70226145996562 (mod 79164837199872), clock 43, endpoint 2254857675176 + 2541865828329 z. -/
def route664 : Chain :=
  ⟨⟨70226145996562, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70226145996562 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 7441904 (mod 8388608): B = 70230619221778 (mod 79164837199872), clock 43, endpoint 751667101274 + 847288609443 z. -/
def route665 : Chain :=
  ⟨⟨70230619221778, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70230619221778 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 7442209 (mod 8388608): B = 70233497562898 (mod 79164837199872), clock 43, endpoint 250565969234 + 282429536481 z. -/
def route666 : Chain :=
  ⟨⟨70233497562898, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70233497562898 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 7442324 (mod 8388608): B = 70234582839058 (mod 79164837199872), clock 43, endpoint 250569841079 + 282429536481 z. -/
def route667 : Chain :=
  ⟨⟨70234582839058, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70234582839058 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 7442402 (mod 8388608): B = 70235318939410 (mod 79164837199872), clock 43, endpoint 83524155734 + 94143178827 z. -/
def route668 : Chain :=
  ⟨⟨70235318939410, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70235318939410 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 7442413 (mod 8388608): B = 70235422748434 (mod 79164837199872), clock 43, endpoint 83524279184 + 94143178827 z. -/
def route669 : Chain :=
  ⟨⟨70235422748434, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70235422748434 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 7442462 (mod 8388608): B = 70235885170450 (mod 79164837199872), clock 43, endpoint 751723461881 + 847288609443 z. -/
def route670 : Chain :=
  ⟨⟨70235885170450, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70235885170450 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 7442797 (mod 8388608): B = 70239046627090 (mod 79164837199872), clock 43, endpoint 27842862908 + 31381059609 z. -/
def route671 : Chain :=
  ⟨⟨70239046627090, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70239046627090 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 7443009 (mod 8388608): B = 70241047310098 (mod 79164837199872), clock 43, endpoint 2255336134319 + 2541865828329 z. -/
def route672 : Chain :=
  ⟨⟨70241047310098, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70241047310098 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 7443044 (mod 8388608): B = 70241377611538 (mod 79164837199872), clock 43, endpoint 250594082201 + 282429536481 z. -/
def route673 : Chain :=
  ⟨⟨70241377611538, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70241377611538 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 7443378 (mod 8388608): B = 70244529630994 (mod 79164837199872), clock 43, endpoint 83535109130 + 94143178827 z. -/
def route674 : Chain :=
  ⟨⟨70244529630994, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70244529630994 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 7443699 (mod 8388608): B = 70247558967058 (mod 79164837199872), clock 43, endpoint 751848404663 + 847288609443 z. -/
def route675 : Chain :=
  ⟨⟨70247558967058, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70247558967058 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 7444167 (mod 8388608): B = 70251975569170 (mod 79164837199872), clock 43, endpoint 27847987958 + 31381059609 z. -/
def route676 : Chain :=
  ⟨⟨70251975569170, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70251975569170 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 7444173 (mod 8388608): B = 70252032192274 (mod 79164837199872), clock 43, endpoint 27848010404 + 31381059609 z. -/
def route677 : Chain :=
  ⟨⟨70252032192274, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70252032192274 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 7444617 (mod 8388608): B = 70256222301970 (mod 79164837199872), clock 43, endpoint 751941126953 + 847288609443 z. -/
def route678 : Chain :=
  ⟨⟨70256222301970, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70256222301970 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 7444654 (mod 8388608): B = 70256571477778 (mod 79164837199872), clock 43, endpoint 27849809783 + 31381059609 z. -/
def route679 : Chain :=
  ⟨⟨70256571477778, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70256571477778 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 7444809 (mod 8388608): B = 70258034241298 (mod 79164837199872), clock 43, endpoint 751960519850 + 847288609443 z. -/
def route680 : Chain :=
  ⟨⟨70258034241298, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70258034241298 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 7445060 (mod 8388608): B = 70260402974482 (mod 79164837199872), clock 43, endpoint 751985872022 + 847288609443 z. -/
def route681 : Chain :=
  ⟨⟨70260402974482, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70260402974482 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 7445154 (mod 8388608): B = 70261290069778 (mod 79164837199872), clock 43, endpoint 83555040719 + 94143178827 z. -/
def route682 : Chain :=
  ⟨⟨70261290069778, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70261290069778 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 7445283 (mod 8388608): B = 70262507466514 (mod 79164837199872), clock 43, endpoint 250669465355 + 282429536481 z. -/
def route683 : Chain :=
  ⟨⟨70262507466514, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70262507466514 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 7445633 (mod 8388608): B = 70265810480914 (mod 79164837199872), clock 43, endpoint 9284490713 + 10460353203 z. -/
def route684 : Chain :=
  ⟨⟨70265810480914, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70265810480914 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 7445641 (mod 8388608): B = 70265885978386 (mod 79164837199872), clock 43, endpoint 83560506194 + 94143178827 z. -/
def route685 : Chain :=
  ⟨⟨70265885978386, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70265885978386 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 7445746 (mod 8388608): B = 70266876882706 (mod 79164837199872), clock 43, endpoint 83561684582 + 94143178827 z. -/
def route686 : Chain :=
  ⟨⟨70266876882706, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70266876882706 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 7446526 (mod 8388608): B = 70274237886226 (mod 79164837199872), clock 43, endpoint 250711314959 + 282429536481 z. -/
def route687 : Chain :=
  ⟨⟨70274237886226, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70274237886226 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 7446818 (mod 8388608): B = 70276993543954 (mod 79164837199872), clock 43, endpoint 27857905121 + 31381059609 z. -/
def route688 : Chain :=
  ⟨⟨70276993543954, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70276993543954 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 7446858 (mod 8388608): B = 70277371031314 (mod 79164837199872), clock 43, endpoint 83574164270 + 94143178827 z. -/
def route689 : Chain :=
  ⟨⟨70277371031314, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70277371031314 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 7447210 (mod 8388608): B = 70280692920082 (mod 79164837199872), clock 43, endpoint 83578114676 + 94143178827 z. -/
def route690 : Chain :=
  ⟨⟨70280692920082, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70280692920082 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 7447258 (mod 8388608): B = 70281145904914 (mod 79164837199872), clock 43, endpoint 250735960100 + 282429536481 z. -/
def route691 : Chain :=
  ⟨⟨70281145904914, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70281145904914 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 7447714 (mod 8388608): B = 70285449260818 (mod 79164837199872), clock 43, endpoint 752253938426 + 847288609443 z. -/
def route692 : Chain :=
  ⟨⟨70285449260818, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70285449260818 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 7447850 (mod 8388608): B = 70286732717842 (mod 79164837199872), clock 43, endpoint 250755891689 + 282429536481 z. -/
def route693 : Chain :=
  ⟨⟨70286732717842, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70286732717842 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 7447891 (mod 8388608): B = 70287119642386 (mod 79164837199872), clock 43, endpoint 27861919121 + 31381059609 z. -/
def route694 : Chain :=
  ⟨⟨70287119642386, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70287119642386 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 7448009 (mod 8388608): B = 70288233230098 (mod 79164837199872), clock 43, endpoint 83587081646 + 94143178827 z. -/
def route695 : Chain :=
  ⟨⟨70288233230098, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70288233230098 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 7448451 (mod 8388608): B = 70292404465426 (mod 79164837199872), clock 43, endpoint 250776126290 + 282429536481 z. -/
def route696 : Chain :=
  ⟨⟨70292404465426, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70292404465426 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 7448489 (mod 8388608): B = 70292763078418 (mod 79164837199872), clock 43, endpoint 27864156188 + 31381059609 z. -/
def route697 : Chain :=
  ⟨⟨70292763078418, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70292763078418 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 7448576 (mod 8388608): B = 70293584113426 (mod 79164837199872), clock 43, endpoint 752341004453 + 847288609443 z. -/
def route698 : Chain :=
  ⟨⟨70293584113426, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70293584113426 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 7448752 (mod 8388608): B = 70295245057810 (mod 79164837199872), clock 43, endpoint 2257076343827 + 2541865828329 z. -/
def route699 : Chain :=
  ⟨⟨70295245057810, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70295245057810 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 7448878 (mod 8388608): B = 70296434142994 (mod 79164837199872), clock 43, endpoint 83596834208 + 94143178827 z. -/
def route700 : Chain :=
  ⟨⟨70296434142994, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70296434142994 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 7448929 (mod 8388608): B = 70296915439378 (mod 79164837199872), clock 43, endpoint 250792219703 + 282429536481 z. -/
def route701 : Chain :=
  ⟨⟨70296915439378, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70296915439378 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 7449310 (mod 8388608): B = 70300511006482 (mod 79164837199872), clock 43, endpoint 250805047295 + 282429536481 z. -/
def route702 : Chain :=
  ⟨⟨70300511006482, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70300511006482 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 7449704 (mod 8388608): B = 70304229256978 (mod 79164837199872), clock 43, endpoint 250818312575 + 282429536481 z. -/
def route703 : Chain :=
  ⟨⟨70304229256978, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70304229256978 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 7449820 (mod 8388608): B = 70305323970322 (mod 79164837199872), clock 43, endpoint 250822218089 + 282429536481 z. -/
def route704 : Chain :=
  ⟨⟨70305323970322, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70305323970322 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 7449855 (mod 8388608): B = 70305654271762 (mod 79164837199872), clock 43, endpoint 83607798827 + 94143178827 z. -/
def route705 : Chain :=
  ⟨⟨70305654271762, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70305654271762 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 7450062 (mod 8388608): B = 70307607768850 (mod 79164837199872), clock 43, endpoint 83610121934 + 94143178827 z. -/
def route706 : Chain :=
  ⟨⟨70307607768850, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70307607768850 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 7450154 (mod 8388608): B = 70308475989778 (mod 79164837199872), clock 43, endpoint 27870384809 + 31381059609 z. -/
def route707 : Chain :=
  ⟨⟨70308475989778, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70308475989778 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 7450641 (mod 8388608): B = 70313071898386 (mod 79164837199872), clock 43, endpoint 27872206634 + 31381059609 z. -/
def route708 : Chain :=
  ⟨⟨70313071898386, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70313071898386 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 7450934 (mod 8388608): B = 70315836993298 (mod 79164837199872), clock 43, endpoint 83619908165 + 94143178827 z. -/
def route709 : Chain :=
  ⟨⟨70315836993298, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70315836993298 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 7451040 (mod 8388608): B = 70316837334802 (mod 79164837199872), clock 43, endpoint 752589879968 + 847288609443 z. -/
def route710 : Chain :=
  ⟨⟨70316837334802, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70316837334802 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 7451106 (mod 8388608): B = 70317460188946 (mod 79164837199872), clock 43, endpoint 83621838476 + 94143178827 z. -/
def route711 : Chain :=
  ⟨⟨70317460188946, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70317460188946 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 7451190 (mod 8388608): B = 70318252912402 (mod 79164837199872), clock 43, endpoint 250868343557 + 282429536481 z. -/
def route712 : Chain :=
  ⟨⟨70318252912402, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70318252912402 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 7451236 (mod 8388608): B = 70318687022866 (mod 79164837199872), clock 43, endpoint 250869892295 + 282429536481 z. -/
def route713 : Chain :=
  ⟨⟨70318687022866, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70318687022866 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 7451731 (mod 8388608): B = 70323358428946 (mod 79164837199872), clock 43, endpoint 83628852689 + 94143178827 z. -/
def route714 : Chain :=
  ⟨⟨70323358428946, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70323358428946 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 7452722 (mod 8388608): B = 70332710678290 (mod 79164837199872), clock 43, endpoint 250919923277 + 282429536481 z. -/
def route715 : Chain :=
  ⟨⟨70332710678290, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70332710678290 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 7452812 (mod 8388608): B = 70333560024850 (mod 79164837199872), clock 43, endpoint 83640984473 + 94143178827 z. -/
def route716 : Chain :=
  ⟨⟨70333560024850, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70333560024850 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 7453035 (mod 8388608): B = 70335664516882 (mod 79164837199872), clock 43, endpoint 2258374152881 + 2541865828329 z. -/
def route717 : Chain :=
  ⟨⟨70335664516882, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70335664516882 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 7453054 (mod 8388608): B = 70335843823378 (mod 79164837199872), clock 43, endpoint 83643700376 + 94143178827 z. -/
def route718 : Chain :=
  ⟨⟨70335843823378, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70335843823378 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 7453402 (mod 8388608): B = 70339127963410 (mod 79164837199872), clock 43, endpoint 83647605890 + 94143178827 z. -/
def route719 : Chain :=
  ⟨⟨70339127963410, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70339127963410 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 7454160 (mod 8388608): B = 70346281348882 (mod 79164837199872), clock 43, endpoint 250968338183 + 282429536481 z. -/
def route720 : Chain :=
  ⟨⟨70346281348882, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70346281348882 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 7454369 (mod 8388608): B = 70348253720338 (mod 79164837199872), clock 43, endpoint 250975374842 + 282429536481 z. -/
def route721 : Chain :=
  ⟨⟨70348253720338, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70348253720338 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 7455038 (mod 8388608): B = 70354567196434 (mod 79164837199872), clock 43, endpoint 83665966295 + 94143178827 z. -/
def route722 : Chain :=
  ⟨⟨70354567196434, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70354567196434 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 7455527 (mod 8388608): B = 70359181979410 (mod 79164837199872), clock 43, endpoint 83671454216 + 94143178827 z. -/
def route723 : Chain :=
  ⟨⟨70359181979410, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70359181979410 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 7455549 (mod 8388608): B = 70359389597458 (mod 79164837199872), clock 43, endpoint 27890567039 + 31381059609 z. -/
def route724 : Chain :=
  ⟨⟨70359389597458, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70359389597458 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 7455796 (mod 8388608): B = 70361720581906 (mod 79164837199872), clock 43, endpoint 251023419398 + 282429536481 z. -/
def route725 : Chain :=
  ⟨⟨70361720581906, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70361720581906 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 7455960 (mod 8388608): B = 70363268280082 (mod 79164837199872), clock 43, endpoint 251028940988 + 282429536481 z. -/
def route726 : Chain :=
  ⟨⟨70363268280082, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70363268280082 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 7456551 (mod 8388608): B = 70368845655826 (mod 79164837199872), clock 43, endpoint 251048838908 + 282429536481 z. -/
def route727 : Chain :=
  ⟨⟨70368845655826, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70368845655826 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 7458118 (mod 8388608): B = 70383633723154 (mod 79164837199872), clock 43, endpoint 251101597016 + 282429536481 z. -/
def route728 : Chain :=
  ⟨⟨70383633723154, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70383633723154 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 7458536 (mod 8388608): B = 70387578466066 (mod 79164837199872), clock 43, endpoint 753347010998 + 847288609443 z. -/
def route729 : Chain :=
  ⟨⟨70387578466066, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70387578466066 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 7458891 (mod 8388608): B = 70390928666386 (mod 79164837199872), clock 43, endpoint 27903069173 + 31381059609 z. -/
def route730 : Chain :=
  ⟨⟨70390928666386, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70390928666386 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 7458953 (mod 8388608): B = 70391513771794 (mod 79164837199872), clock 43, endpoint 251129709983 + 282429536481 z. -/
def route731 : Chain :=
  ⟨⟨70391513771794, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70391513771794 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 7458968 (mod 8388608): B = 70391655329554 (mod 79164837199872), clock 43, endpoint 251130215006 + 282429536481 z. -/
def route732 : Chain :=
  ⟨⟨70391655329554, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70391655329554 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 7459183 (mod 8388608): B = 70393684324114 (mod 79164837199872), clock 43, endpoint 27904161521 + 31381059609 z. -/
def route733 : Chain :=
  ⟨⟨70393684324114, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70393684324114 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 7459472 (mod 8388608): B = 70396411670290 (mod 79164837199872), clock 43, endpoint 753441551372 + 847288609443 z. -/
def route734 : Chain :=
  ⟨⟨70396411670290, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70396411670290 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 7459693 (mod 8388608): B = 70398497287954 (mod 79164837199872), clock 43, endpoint 27906069386 + 31381059609 z. -/
def route735 : Chain :=
  ⟨⟨70398497287954, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70398497287954 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 7459727 (mod 8388608): B = 70398818152210 (mod 79164837199872), clock 43, endpoint 9302065526 + 10460353203 z. -/
def route736 : Chain :=
  ⟨⟨70398818152210, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70398818152210 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 7459824 (mod 8388608): B = 70399733559058 (mod 79164837199872), clock 43, endpoint 251159035007 + 282429536481 z. -/
def route737 : Chain :=
  ⟨⟨70399733559058, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70399733559058 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 7460381 (mod 8388608): B = 70404990070546 (mod 79164837199872), clock 43, endpoint 251177788208 + 282429536481 z. -/
def route738 : Chain :=
  ⟨⟨70404990070546, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70404990070546 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 7460562 (mod 8388608): B = 70406698200850 (mod 79164837199872), clock 43, endpoint 27909320240 + 31381059609 z. -/
def route739 : Chain :=
  ⟨⟨70406698200850, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70406698200850 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 7461116 (mod 8388608): B = 70411926400786 (mod 79164837199872), clock 43, endpoint 753607603055 + 847288609443 z. -/
def route740 : Chain :=
  ⟨⟨70411926400786, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70411926400786 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 7461536 (mod 8388608): B = 70415890018066 (mod 79164837199872), clock 43, endpoint 27912963890 + 31381059609 z. -/
def route741 : Chain :=
  ⟨⟨70415890018066, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70415890018066 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 7462086 (mod 8388608): B = 70421080469266 (mod 79164837199872), clock 43, endpoint 251235192530 + 282429536481 z. -/
def route742 : Chain :=
  ⟨⟨70421080469266, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70421080469266 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 7462287 (mod 8388608): B = 70422977343250 (mod 79164837199872), clock 43, endpoint 83747319950 + 94143178827 z. -/
def route743 : Chain :=
  ⟨⟨70422977343250, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70422977343250 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 7462443 (mod 8388608): B = 70424449543954 (mod 79164837199872), clock 43, endpoint 27916356899 + 31381059609 z. -/
def route744 : Chain :=
  ⟨⟨70424449543954, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70424449543954 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 7462489 (mod 8388608): B = 70424883654418 (mod 79164837199872), clock 43, endpoint 83749586942 + 94143178827 z. -/
def route745 : Chain :=
  ⟨⟨70424883654418, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70424883654418 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 7462621 (mod 8388608): B = 70426129362706 (mod 79164837199872), clock 43, endpoint 27917022782 + 31381059609 z. -/
def route746 : Chain :=
  ⟨⟨70426129362706, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70426129362706 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 7462749 (mod 8388608): B = 70427337322258 (mod 79164837199872), clock 43, endpoint 251257514564 + 282429536481 z. -/
def route747 : Chain :=
  ⟨⟨70427337322258, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70427337322258 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 7462838 (mod 8388608): B = 70428177231634 (mod 79164837199872), clock 43, endpoint 83753503679 + 94143178827 z. -/
def route748 : Chain :=
  ⟨⟨70428177231634, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70428177231634 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 7463041 (mod 8388608): B = 70430092979986 (mod 79164837199872), clock 43, endpoint 27918593966 + 31381059609 z. -/
def route749 : Chain :=
  ⟨⟨70430092979986, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70430092979986 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 7463166 (mod 8388608): B = 70431272627986 (mod 79164837199872), clock 43, endpoint 251271554213 + 282429536481 z. -/
def route750 : Chain :=
  ⟨⟨70431272627986, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70431272627986 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 7463246 (mod 8388608): B = 70432027602706 (mod 79164837199872), clock 43, endpoint 251274247670 + 282429536481 z. -/
def route751 : Chain :=
  ⟨⟨70432027602706, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70432027602706 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 7463325 (mod 8388608): B = 70432773140242 (mod 79164837199872), clock 43, endpoint 83758969154 + 94143178827 z. -/
def route752 : Chain :=
  ⟨⟨70432773140242, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70432773140242 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 7463376 (mod 8388608): B = 70433254436626 (mod 79164837199872), clock 43, endpoint 251278624541 + 282429536481 z. -/
def route753 : Chain :=
  ⟨⟨70433254436626, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70433254436626 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 7464114 (mod 8388608): B = 70440219078418 (mod 79164837199872), clock 43, endpoint 27922607966 + 31381059609 z. -/
def route754 : Chain :=
  ⟨⟨70440219078418, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70440219078418 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 7464366 (mod 8388608): B = 70442597248786 (mod 79164837199872), clock 43, endpoint 753935868245 + 847288609443 z. -/
def route755 : Chain :=
  ⟨⟨70442597248786, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70442597248786 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 7464534 (mod 8388608): B = 70444182695698 (mod 79164837199872), clock 43, endpoint 251317612343 + 282429536481 z. -/
def route756 : Chain :=
  ⟨⟨70444182695698, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70444182695698 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 7464561 (mod 8388608): B = 70444437499666 (mod 79164837199872), clock 43, endpoint 251318521385 + 282429536481 z. -/
def route757 : Chain :=
  ⟨⟨70444437499666, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70444437499666 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 7464890 (mod 8388608): B = 70447542333202 (mod 79164837199872), clock 43, endpoint 83776532744 + 94143178827 z. -/
def route758 : Chain :=
  ⟨⟨70447542333202, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70447542333202 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 7465033 (mod 8388608): B = 70448891850514 (mod 79164837199872), clock 43, endpoint 251334412787 + 282429536481 z. -/
def route759 : Chain :=
  ⟨⟨70448891850514, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70448891850514 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 7465648 (mod 8388608): B = 70454695718674 (mod 79164837199872), clock 43, endpoint 251355118745 + 282429536481 z. -/
def route760 : Chain :=
  ⟨⟨70454695718674, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70454695718674 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 7465656 (mod 8388608): B = 70454771216146 (mod 79164837199872), clock 43, endpoint 83785129364 + 94143178827 z. -/
def route761 : Chain :=
  ⟨⟨70454771216146, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70454771216146 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 7465881 (mod 8388608): B = 70456894582546 (mod 79164837199872), clock 43, endpoint 251362963442 + 282429536481 z. -/
def route762 : Chain :=
  ⟨⟨70456894582546, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70456894582546 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 7465890 (mod 8388608): B = 70456979517202 (mod 79164837199872), clock 43, endpoint 27929251829 + 31381059609 z. -/
def route763 : Chain :=
  ⟨⟨70456979517202, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70456979517202 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 7466300 (mod 8388608): B = 70460848762642 (mod 79164837199872), clock 43, endpoint 754131211280 + 847288609443 z. -/
def route764 : Chain :=
  ⟨⟨70460848762642, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70460848762642 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 7466794 (mod 8388608): B = 70465510731538 (mod 79164837199872), clock 43, endpoint 27932633615 + 31381059609 z. -/
def route765 : Chain :=
  ⟨⟨70465510731538, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70465510731538 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 7466883 (mod 8388608): B = 70466350640914 (mod 79164837199872), clock 43, endpoint 754190097005 + 847288609443 z. -/
def route766 : Chain :=
  ⟨⟨70466350640914, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70466350640914 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 7466898 (mod 8388608): B = 70466492198674 (mod 79164837199872), clock 43, endpoint 9311007557 + 10460353203 z. -/
def route767 : Chain :=
  ⟨⟨70466492198674, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70466492198674 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 7467140 (mod 8388608): B = 70468775997202 (mod 79164837199872), clock 43, endpoint 2262648165617 + 2541865828329 z. -/
def route768 : Chain :=
  ⟨⟨70468775997202, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70468775997202 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 7467746 (mod 8388608): B = 70474494930706 (mod 79164837199872), clock 43, endpoint 83808584894 + 94143178827 z. -/
def route769 : Chain :=
  ⟨⟨70474494930706, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70474494930706 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 7467849 (mod 8388608): B = 70475466960658 (mod 79164837199872), clock 43, endpoint 83809740836 + 94143178827 z. -/
def route770 : Chain :=
  ⟨⟨70475466960658, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70475466960658 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 7468183 (mod 8388608): B = 70478618980114 (mod 79164837199872), clock 43, endpoint 754321403081 + 847288609443 z. -/
def route771 : Chain :=
  ⟨⟨70478618980114, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70478618980114 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 7468198 (mod 8388608): B = 70478760537874 (mod 79164837199872), clock 43, endpoint 83813657573 + 94143178827 z. -/
def route772 : Chain :=
  ⟨⟨70478760537874, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70478760537874 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 7468264 (mod 8388608): B = 70479383392018 (mod 79164837199872), clock 43, endpoint 754329584459 + 847288609443 z. -/
def route773 : Chain :=
  ⟨⟨70479383392018, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70479383392018 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 7468526 (mod 8388608): B = 70481855934226 (mod 79164837199872), clock 43, endpoint 251452015895 + 282429536481 z. -/
def route774 : Chain :=
  ⟨⟨70481855934226, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70481855934226 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 7468759 (mod 8388608): B = 70484054798098 (mod 79164837199872), clock 43, endpoint 754379581772 + 847288609443 z. -/
def route775 : Chain :=
  ⟨⟨70484054798098, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70484054798098 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 7468862 (mod 8388608): B = 70485026828050 (mod 79164837199872), clock 43, endpoint 251463328418 + 282429536481 z. -/
def route776 : Chain :=
  ⟨⟨70485026828050, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70485026828050 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 7469035 (mod 8388608): B = 70486659460882 (mod 79164837199872), clock 43, endpoint 83823051008 + 94143178827 z. -/
def route777 : Chain :=
  ⟨⟨70486659460882, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70486659460882 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 7469308 (mod 8388608): B = 70489235812114 (mod 79164837199872), clock 43, endpoint 6789915300035 + 7625597484987 z. -/
def route778 : Chain :=
  ⟨⟨70489235812114, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70489235812114 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 7469312 (mod 8388608): B = 70489273560850 (mod 79164837199872), clock 43, endpoint 83826159707 + 94143178827 z. -/
def route779 : Chain :=
  ⟨⟨70489273560850, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70489273560850 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 7469520 (mod 8388608): B = 70491236495122 (mod 79164837199872), clock 43, endpoint 83828494037 + 94143178827 z. -/
def route780 : Chain :=
  ⟨⟨70491236495122, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70491236495122 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 7469662 (mod 8388608): B = 70492576575250 (mod 79164837199872), clock 43, endpoint 2263412366975 + 2541865828329 z. -/
def route781 : Chain :=
  ⟨⟨70492576575250, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70492576575250 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 7469904 (mod 8388608): B = 70494860373778 (mod 79164837199872), clock 43, endpoint 83832803570 + 94143178827 z. -/
def route782 : Chain :=
  ⟨⟨70494860373778, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70494860373778 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 7470042 (mod 8388608): B = 70496162705170 (mod 79164837199872), clock 43, endpoint 83834352308 + 94143178827 z. -/
def route783 : Chain :=
  ⟨⟨70496162705170, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70496162705170 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 7470311 (mod 8388608): B = 70498701307666 (mod 79164837199872), clock 43, endpoint 27945790409 + 31381059609 z. -/
def route784 : Chain :=
  ⟨⟨70498701307666, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70498701307666 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 7470599 (mod 8388608): B = 70501419216658 (mod 79164837199872), clock 43, endpoint 83840603375 + 94143178827 z. -/
def route785 : Chain :=
  ⟨⟨70501419216658, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70501419216658 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 7470718 (mod 8388608): B = 70502542241554 (mod 79164837199872), clock 43, endpoint 2263732349780 + 2541865828329 z. -/
def route786 : Chain :=
  ⟨⟨70502542241554, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70502542241554 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 7472494 (mod 8388608): B = 70519302680338 (mod 79164837199872), clock 43, endpoint 251585611409 + 282429536481 z. -/
def route787 : Chain :=
  ⟨⟨70519302680338, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70519302680338 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 7472590 (mod 8388608): B = 70520208650002 (mod 79164837199872), clock 43, endpoint 83862947855 + 94143178827 z. -/
def route788 : Chain :=
  ⟨⟨70520208650002, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70520208650002 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 7472714 (mod 8388608): B = 70521378860818 (mod 79164837199872), clock 43, endpoint 27954779825 + 31381059609 z. -/
def route789 : Chain :=
  ⟨⟨70521378860818, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70521378860818 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 7472929 (mod 8388608): B = 70523407855378 (mod 79164837199872), clock 43, endpoint 754800771260 + 847288609443 z. -/
def route790 : Chain :=
  ⟨⟨70523407855378, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70523407855378 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 7472931 (mod 8388608): B = 70523426729746 (mod 79164837199872), clock 43, endpoint 83866774808 + 94143178827 z. -/
def route791 : Chain :=
  ⟨⟨70523426729746, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70523426729746 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 7473028 (mod 8388608): B = 70524342136594 (mod 79164837199872), clock 43, endpoint 251603590241 + 282429536481 z. -/
def route792 : Chain :=
  ⟨⟨70524342136594, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70524342136594 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 7473678 (mod 8388608): B = 70530476306194 (mod 79164837199872), clock 43, endpoint 251625474587 + 282429536481 z. -/
def route793 : Chain :=
  ⟨⟨70530476306194, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70530476306194 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 7473822 (mod 8388608): B = 70531835260690 (mod 79164837199872), clock 43, endpoint 754890968432 + 847288609443 z. -/
def route794 : Chain :=
  ⟨⟨70531835260690, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70531835260690 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 7473897 (mod 8388608): B = 70532543049490 (mod 79164837199872), clock 43, endpoint 9319735109 + 10460353203 z. -/
def route795 : Chain :=
  ⟨⟨70532543049490, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70532543049490 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 7474142 (mod 8388608): B = 70534855159570 (mod 79164837199872), clock 43, endpoint 251641096643 + 282429536481 z. -/
def route796 : Chain :=
  ⟨⟨70534855159570, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70534855159570 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 7474279 (mod 8388608): B = 70536148053778 (mod 79164837199872), clock 43, endpoint 9320211452 + 10460353203 z. -/
def route797 : Chain :=
  ⟨⟨70536148053778, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70536148053778 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 7474972 (mod 8388608): B = 70542688022290 (mod 79164837199872), clock 43, endpoint 755007123806 + 847288609443 z. -/
def route798 : Chain :=
  ⟨⟨70542688022290, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70542688022290 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 7475213 (mod 8388608): B = 70544962383634 (mod 79164837199872), clock 43, endpoint 251677155314 + 282429536481 z. -/
def route799 : Chain :=
  ⟨⟨70544962383634, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70544962383634 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 7475615 (mod 8388608): B = 70548756131602 (mod 79164837199872), clock 43, endpoint 9321877406 + 10460353203 z. -/
def route800 : Chain :=
  ⟨⟨70548756131602, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70548756131602 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 7475830 (mod 8388608): B = 70550785126162 (mod 79164837199872), clock 43, endpoint 755093785817 + 847288609443 z. -/
def route801 : Chain :=
  ⟨⟨70550785126162, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70550785126162 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 7476254 (mod 8388608): B = 70554786492178 (mod 79164837199872), clock 43, endpoint 251712203933 + 282429536481 z. -/
def route802 : Chain :=
  ⟨⟨70554786492178, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70554786492178 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 7476259 (mod 8388608): B = 70554833678098 (mod 79164837199872), clock 43, endpoint 755137116821 + 847288609443 z. -/
def route803 : Chain :=
  ⟨⟨70554833678098, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70554833678098 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 7476300 (mod 8388608): B = 70555220602642 (mod 79164837199872), clock 43, endpoint 251713752671 + 282429536481 z. -/
def route804 : Chain :=
  ⟨⟨70555220602642, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70555220602642 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 7476532 (mod 8388608): B = 70557410029330 (mod 79164837199872), clock 43, endpoint 251721563699 + 282429536481 z. -/
def route805 : Chain :=
  ⟨⟨70557410029330, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70557410029330 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 7476625 (mod 8388608): B = 70558287687442 (mod 79164837199872), clock 43, endpoint 251724694844 + 282429536481 z. -/
def route806 : Chain :=
  ⟨⟨70558287687442, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70558287687442 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 7476718 (mod 8388608): B = 70559165345554 (mod 79164837199872), clock 43, endpoint 251727825989 + 282429536481 z. -/
def route807 : Chain :=
  ⟨⟨70559165345554, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70559165345554 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 7476819 (mod 8388608): B = 70560118501138 (mod 79164837199872), clock 43, endpoint 9323378759 + 10460353203 z. -/
def route808 : Chain :=
  ⟨⟨70560118501138, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70560118501138 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 7476857 (mod 8388608): B = 70560477114130 (mod 79164837199872), clock 43, endpoint 9323426144 + 10460353203 z. -/
def route809 : Chain :=
  ⟨⟨70560477114130, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70560477114130 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 7477020 (mod 8388608): B = 70562015375122 (mod 79164837199872), clock 43, endpoint 251737993793 + 282429536481 z. -/
def route810 : Chain :=
  ⟨⟨70562015375122, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70562015375122 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 7477377 (mod 8388608): B = 70565384449810 (mod 79164837199872), clock 43, endpoint 27972223706 + 31381059609 z. -/
def route811 : Chain :=
  ⟨⟨70565384449810, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70565384449810 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 7477565 (mod 8388608): B = 70567158640402 (mod 79164837199872), clock 43, endpoint 83918780993 + 94143178827 z. -/
def route812 : Chain :=
  ⟨⟨70567158640402, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70567158640402 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 7477623 (mod 8388608): B = 70567705997074 (mod 79164837199872), clock 43, endpoint 251758295732 + 282429536481 z. -/
def route813 : Chain :=
  ⟨⟨70567705997074, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70567705997074 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 7477820 (mod 8388608): B = 70569565122322 (mod 79164837199872), clock 43, endpoint 251764928372 + 282429536481 z. -/
def route814 : Chain :=
  ⟨⟨70569565122322, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70569565122322 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 7478307 (mod 8388608): B = 70574161030930 (mod 79164837199872), clock 43, endpoint 2266031923175 + 2541865828329 z. -/
def route815 : Chain :=
  ⟨⟨70574161030930, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70574161030930 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 7478482 (mod 8388608): B = 70575812538130 (mod 79164837199872), clock 43, endpoint 251787216737 + 282429536481 z. -/
def route816 : Chain :=
  ⟨⟨70575812538130, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70575812538130 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 7478575 (mod 8388608): B = 70576690196242 (mod 79164837199872), clock 43, endpoint 9325568441 + 10460353203 z. -/
def route817 : Chain :=
  ⟨⟨70576690196242, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70576690196242 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 7478633 (mod 8388608): B = 70577237552914 (mod 79164837199872), clock 43, endpoint 9325640765 + 10460353203 z. -/
def route818 : Chain :=
  ⟨⟨70577237552914, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70577237552914 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 7478873 (mod 8388608): B = 70579502477074 (mod 79164837199872), clock 43, endpoint 27977820113 + 31381059609 z. -/
def route819 : Chain :=
  ⟨⟨70579502477074, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70579502477074 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 7479058 (mod 8388608): B = 70581248356114 (mod 79164837199872), clock 43, endpoint 83935536545 + 94143178827 z. -/
def route820 : Chain :=
  ⟨⟨70581248356114, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70581248356114 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 7479812 (mod 8388608): B = 70588363992850 (mod 79164837199872), clock 43, endpoint 27981332831 + 31381059609 z. -/
def route821 : Chain :=
  ⟨⟨70588363992850, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70588363992850 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 7480557 (mod 8388608): B = 70595394694930 (mod 79164837199872), clock 43, endpoint 83952359435 + 94143178827 z. -/
def route822 : Chain :=
  ⟨⟨70595394694930, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70595394694930 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 7480831 (mod 8388608): B = 70597980483346 (mod 79164837199872), clock 43, endpoint 6800390191685 + 7625597484987 z. -/
def route823 : Chain :=
  ⟨⟨70597980483346, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70597980483346 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 7481040 (mod 8388608): B = 70599952854802 (mod 79164837199872), clock 43, endpoint 755620020164 + 847288609443 z. -/
def route824 : Chain :=
  ⟨⟨70599952854802, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70599952854802 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 7481601 (mod 8388608): B = 70605247115026 (mod 79164837199872), clock 43, endpoint 83964075977 + 94143178827 z. -/
def route825 : Chain :=
  ⟨⟨70605247115026, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70605247115026 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 7481878 (mod 8388608): B = 70607861214994 (mod 79164837199872), clock 43, endpoint 83967184676 + 94143178827 z. -/
def route826 : Chain :=
  ⟨⟨70607861214994, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70607861214994 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 7482075 (mod 8388608): B = 70609720340242 (mod 79164837199872), clock 43, endpoint 27989798519 + 31381059609 z. -/
def route827 : Chain :=
  ⟨⟨70609720340242, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70609720340242 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 7482158 (mod 8388608): B = 70610503626514 (mod 79164837199872), clock 43, endpoint 83970327044 + 94143178827 z. -/
def route828 : Chain :=
  ⟨⟨70610503626514, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70610503626514 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 7482243 (mod 8388608): B = 70611305787154 (mod 79164837199872), clock 43, endpoint 2267224586354 + 2541865828329 z. -/
def route829 : Chain :=
  ⟨⟨70611305787154, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70611305787154 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 7482265 (mod 8388608): B = 70611513405202 (mod 79164837199872), clock 43, endpoint 251914583630 + 282429536481 z. -/
def route830 : Chain :=
  ⟨⟨70611513405202, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70611513405202 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 7482403 (mod 8388608): B = 70612815736594 (mod 79164837199872), clock 43, endpoint 2267273068598 + 2541865828329 z. -/
def route831 : Chain :=
  ⟨⟨70612815736594, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70612815736594 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 7482841 (mod 8388608): B = 70616949223186 (mod 79164837199872), clock 43, endpoint 3110296007 + 3486784401 z. -/
def route832 : Chain :=
  ⟨⟨70616949223186, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70616949223186 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 7483332 (mod 8388608): B = 70621582880530 (mod 79164837199872), clock 43, endpoint 251950507625 + 282429536481 z. -/
def route833 : Chain :=
  ⟨⟨70621582880530, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70621582880530 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 7483336 (mod 8388608): B = 70621620629266 (mod 79164837199872), clock 43, endpoint 251950642298 + 282429536481 z. -/
def route834 : Chain :=
  ⟨⟨70621620629266, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70621620629266 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 7483370 (mod 8388608): B = 70621941493522 (mod 79164837199872), clock 43, endpoint 27994643003 + 31381059609 z. -/
def route835 : Chain :=
  ⟨⟨70621941493522, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70621941493522 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 7483600 (mod 8388608): B = 70624112045842 (mod 79164837199872), clock 43, endpoint 251959530710 + 282429536481 z. -/
def route836 : Chain :=
  ⟨⟨70624112045842, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70624112045842 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 7483721 (mod 8388608): B = 70625253945106 (mod 79164837199872), clock 43, endpoint 755890813694 + 847288609443 z. -/
def route837 : Chain :=
  ⟨⟨70625253945106, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70625253945106 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 7483743 (mod 8388608): B = 70625461563154 (mod 79164837199872), clock 43, endpoint 251964345269 + 282429536481 z. -/
def route838 : Chain :=
  ⟨⟨70625461563154, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70625461563154 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 7483964 (mod 8388608): B = 70627547180818 (mod 79164837199872), clock 43, endpoint 755915357828 + 847288609443 z. -/
def route839 : Chain :=
  ⟨⟨70627547180818, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70627547180818 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 7484402 (mod 8388608): B = 70631680667410 (mod 79164837199872), clock 43, endpoint 251986532627 + 282429536481 z. -/
def route840 : Chain :=
  ⟨⟨70631680667410, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70631680667410 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 7484800 (mod 8388608): B = 70635436666642 (mod 79164837199872), clock 43, endpoint 755999797736 + 847288609443 z. -/
def route841 : Chain :=
  ⟨⟨70635436666642, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70635436666642 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 7484831 (mod 8388608): B = 70635729219346 (mod 79164837199872), clock 43, endpoint 28000108478 + 31381059609 z. -/
def route842 : Chain :=
  ⟨⟨70635729219346, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70635729219346 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 7484841 (mod 8388608): B = 70635823591186 (mod 79164837199872), clock 43, endpoint 84000437660 + 94143178827 z. -/
def route843 : Chain :=
  ⟨⟨70635823591186, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70635823591186 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 7484870 (mod 8388608): B = 70636097269522 (mod 79164837199872), clock 43, endpoint 756006868064 + 847288609443 z. -/
def route844 : Chain :=
  ⟨⟨70636097269522, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70636097269522 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 7485270 (mod 8388608): B = 70639872143122 (mod 79164837199872), clock 43, endpoint 252015756644 + 282429536481 z. -/
def route845 : Chain :=
  ⟨⟨70639872143122, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70639872143122 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 7485638 (mod 8388608): B = 70643345026834 (mod 79164837199872), clock 43, endpoint 84009382184 + 94143178827 z. -/
def route846 : Chain :=
  ⟨⟨70643345026834, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70643345026834 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 7485827 (mod 8388608): B = 70645128654610 (mod 79164837199872), clock 43, endpoint 252034509845 + 282429536481 z. -/
def route847 : Chain :=
  ⟨⟨70645128654610, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70645128654610 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 7486253 (mod 8388608): B = 70649148894994 (mod 79164837199872), clock 43, endpoint 9335142686 + 10460353203 z. -/
def route848 : Chain :=
  ⟨⟨70649148894994, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70649148894994 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 7486315 (mod 8388608): B = 70649734000402 (mod 79164837199872), clock 43, endpoint 252050939939 + 282429536481 z. -/
def route849 : Chain :=
  ⟨⟨70649734000402, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70649734000402 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 7486419 (mod 8388608): B = 70650715467538 (mod 79164837199872), clock 43, endpoint 252054441434 + 282429536481 z. -/
def route850 : Chain :=
  ⟨⟨70650715467538, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70650715467538 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 7486454 (mod 8388608): B = 70651045768978 (mod 79164837199872), clock 43, endpoint 252055619822 + 282429536481 z. -/
def route851 : Chain :=
  ⟨⟨70651045768978, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70651045768978 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 7486509 (mod 8388608): B = 70651564814098 (mod 79164837199872), clock 43, endpoint 84019157192 + 94143178827 z. -/
def route852 : Chain :=
  ⟨⟨70651564814098, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70651564814098 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 7486601 (mod 8388608): B = 70652433035026 (mod 79164837199872), clock 43, endpoint 28006729895 + 31381059609 z. -/
def route853 : Chain :=
  ⟨⟨70652433035026, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70652433035026 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 7486674 (mod 8388608): B = 70653121949458 (mod 79164837199872), clock 43, endpoint 252063026831 + 282429536481 z. -/
def route854 : Chain :=
  ⟨⟨70653121949458, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70653121949458 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 7486719 (mod 8388608): B = 70653546622738 (mod 79164837199872), clock 43, endpoint 84021513968 + 94143178827 z. -/
def route855 : Chain :=
  ⟨⟨70653546622738, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70653546622738 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 7486830 (mod 8388608): B = 70654594150162 (mod 79164837199872), clock 43, endpoint 756204837221 + 847288609443 z. -/
def route856 : Chain :=
  ⟨⟨70654594150162, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70654594150162 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 7487437 (mod 8388608): B = 70660322520850 (mod 79164837199872), clock 43, endpoint 9336619100 + 10460353203 z. -/
def route857 : Chain :=
  ⟨⟨70660322520850, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70660322520850 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 7487486 (mod 8388608): B = 70660784942866 (mod 79164837199872), clock 43, endpoint 84030121811 + 94143178827 z. -/
def route858 : Chain :=
  ⟨⟨70660784942866, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70660784942866 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 7487796 (mod 8388608): B = 70663710469906 (mod 79164837199872), clock 43, endpoint 84033600860 + 94143178827 z. -/
def route859 : Chain :=
  ⟨⟨70663710469906, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70663710469906 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 7488423 (mod 8388608): B = 70669627584274 (mod 79164837199872), clock 43, endpoint 84040637519 + 94143178827 z. -/
def route860 : Chain :=
  ⟨⟨70669627584274, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70669627584274 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 7488443 (mod 8388608): B = 70669816327954 (mod 79164837199872), clock 43, endpoint 756367757759 + 847288609443 z. -/
def route861 : Chain :=
  ⟨⟨70669816327954, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70669816327954 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 7488482 (mod 8388608): B = 70670184378130 (mod 79164837199872), clock 43, endpoint 756371696942 + 847288609443 z. -/
def route862 : Chain :=
  ⟨⟨70670184378130, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70670184378130 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 7488664 (mod 8388608): B = 70671901945618 (mod 79164837199872), clock 43, endpoint 756390079793 + 847288609443 z. -/
def route863 : Chain :=
  ⟨⟨70671901945618, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70671901945618 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 7488710 (mod 8388608): B = 70672336056082 (mod 79164837199872), clock 43, endpoint 756394726007 + 847288609443 z. -/
def route864 : Chain :=
  ⟨⟨70672336056082, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70672336056082 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 7489170 (mod 8388608): B = 70676677160722 (mod 79164837199872), clock 43, endpoint 252147062720 + 282429536481 z. -/
def route865 : Chain :=
  ⟨⟨70676677160722, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70676677160722 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 7489424 (mod 8388608): B = 70679074205458 (mod 79164837199872), clock 43, endpoint 252155614448 + 282429536481 z. -/
def route866 : Chain :=
  ⟨⟨70679074205458, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70679074205458 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 7489598 (mod 8388608): B = 70680716275474 (mod 79164837199872), clock 43, endpoint 252161472719 + 282429536481 z. -/
def route867 : Chain :=
  ⟨⟨70680716275474, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70680716275474 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 7490120 (mod 8388608): B = 70685642485522 (mod 79164837199872), clock 43, endpoint 9339964724 + 10460353203 z. -/
def route868 : Chain :=
  ⟨⟨70685642485522, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70685642485522 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 7490160 (mod 8388608): B = 70686019972882 (mod 79164837199872), clock 43, endpoint 61279835805362 + 68630377364883 z. -/
def route869 : Chain :=
  ⟨⟨70686019972882, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70686019972882 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 7490217 (mod 8388608): B = 70686557892370 (mod 79164837199872), clock 43, endpoint 252182313353 + 282429536481 z. -/
def route870 : Chain :=
  ⟨⟨70686557892370, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70686557892370 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 7490224 (mod 8388608): B = 70686623952658 (mod 79164837199872), clock 43, endpoint 2269642941245 + 2541865828329 z. -/
def route871 : Chain :=
  ⟨⟨70686623952658, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70686623952658 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 7490521 (mod 8388608): B = 70689426796306 (mod 79164837199872), clock 43, endpoint 28021394279 + 31381059609 z. -/
def route872 : Chain :=
  ⟨⟨70689426796306, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70689426796306 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 7490546 (mod 8388608): B = 70689662725906 (mod 79164837199872), clock 43, endpoint 84064463399 + 94143178827 z. -/
def route873 : Chain :=
  ⟨⟨70689662725906, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70689662725906 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 7491099 (mod 8388608): B = 70694881488658 (mod 79164837199872), clock 43, endpoint 252212008724 + 282429536481 z. -/
def route874 : Chain :=
  ⟨⟨70694881488658, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70694881488658 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 7491232 (mod 8388608): B = 70696136634130 (mod 79164837199872), clock 43, endpoint 28024054067 + 31381059609 z. -/
def route875 : Chain :=
  ⟨⟨70696136634130, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70696136634130 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 7491544 (mod 8388608): B = 70699081035538 (mod 79164837199872), clock 43, endpoint 28025221232 + 31381059609 z. -/
def route876 : Chain :=
  ⟨⟨70699081035538, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70699081035538 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 7491554 (mod 8388608): B = 70699175407378 (mod 79164837199872), clock 43, endpoint 756681983300 + 847288609443 z. -/
def route877 : Chain :=
  ⟨⟨70699175407378, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70699175407378 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 7491603 (mod 8388608): B = 70699637829394 (mod 79164837199872), clock 43, endpoint 756686932526 + 847288609443 z. -/
def route878 : Chain :=
  ⟨⟨70699637829394, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70699637829394 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 7491652 (mod 8388608): B = 70700100251410 (mod 79164837199872), clock 43, endpoint 252230627252 + 282429536481 z. -/
def route879 : Chain :=
  ⟨⟨70700100251410, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70700100251410 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 7491858 (mod 8388608): B = 70702044311314 (mod 79164837199872), clock 43, endpoint 9342131960 + 10460353203 z. -/
def route880 : Chain :=
  ⟨⟨70702044311314, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70702044311314 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 7492284 (mod 8388608): B = 70706064551698 (mod 79164837199872), clock 43, endpoint 756755716709 + 847288609443 z. -/
def route881 : Chain :=
  ⟨⟨70706064551698, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70706064551698 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 7492521 (mod 8388608): B = 70708301164306 (mod 79164837199872), clock 43, endpoint 28028876105 + 31381059609 z. -/
def route882 : Chain :=
  ⟨⟨70708301164306, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70708301164306 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 7492765 (mod 8388608): B = 70710603837202 (mod 79164837199872), clock 43, endpoint 9343262963 + 10460353203 z. -/
def route883 : Chain :=
  ⟨⟨70710603837202, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70710603837202 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 7492809 (mod 8388608): B = 70711019073298 (mod 79164837199872), clock 43, endpoint 84089860463 + 94143178827 z. -/
def route884 : Chain :=
  ⟨⟨70711019073298, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70711019073298 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 7493120 (mod 8388608): B = 70713954037522 (mod 79164837199872), clock 43, endpoint 756840156617 + 847288609443 z. -/
def route885 : Chain :=
  ⟨⟨70713954037522, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70713954037522 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 7493150 (mod 8388608): B = 70714237153042 (mod 79164837199872), clock 43, endpoint 756843186755 + 847288609443 z. -/
def route886 : Chain :=
  ⟨⟨70714237153042, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70714237153042 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 7494019 (mod 8388608): B = 70722438065938 (mod 79164837199872), clock 43, endpoint 252310319939 + 282429536481 z. -/
def route887 : Chain :=
  ⟨⟨70722438065938, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70722438065938 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 7494106 (mod 8388608): B = 70723259100946 (mod 79164837199872), clock 43, endpoint 756939747224 + 847288609443 z. -/
def route888 : Chain :=
  ⟨⟨70723259100946, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70723259100946 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 7494217 (mod 8388608): B = 70724306628370 (mod 79164837199872), clock 43, endpoint 252316986248 + 282429536481 z. -/
def route889 : Chain :=
  ⟨⟨70724306628370, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70724306628370 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 7494377 (mod 8388608): B = 70725816577810 (mod 79164837199872), clock 43, endpoint 84107457722 + 94143178827 z. -/
def route890 : Chain :=
  ⟨⟨70725816577810, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70725816577810 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 7495168 (mod 8388608): B = 70733281390354 (mod 79164837199872), clock 43, endpoint 252349004729 + 282429536481 z. -/
def route891 : Chain :=
  ⟨⟨70733281390354, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70733281390354 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 7495697 (mod 8388608): B = 70738273660690 (mod 79164837199872), clock 43, endpoint 28040757248 + 31381059609 z. -/
def route892 : Chain :=
  ⟨⟨70738273660690, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70738273660690 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 7495891 (mod 8388608): B = 70740104474386 (mod 79164837199872), clock 43, endpoint 252373346855 + 282429536481 z. -/
def route893 : Chain :=
  ⟨⟨70740104474386, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70740104474386 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 7495930 (mod 8388608): B = 70740472524562 (mod 79164837199872), clock 43, endpoint 28041628880 + 31381059609 z. -/
def route894 : Chain :=
  ⟨⟨70740472524562, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70740472524562 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 7496009 (mod 8388608): B = 70741218062098 (mod 79164837199872), clock 43, endpoint 757131959117 + 847288609443 z. -/
def route895 : Chain :=
  ⟨⟨70741218062098, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70741218062098 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 7496856 (mod 8388608): B = 70749211356946 (mod 79164837199872), clock 43, endpoint 757217510075 + 847288609443 z. -/
def route896 : Chain :=
  ⟨⟨70749211356946, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70749211356946 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 7497022 (mod 8388608): B = 70750777929490 (mod 79164837199872), clock 43, endpoint 84137141873 + 94143178827 z. -/
def route897 : Chain :=
  ⟨⟨70750777929490, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70750777929490 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 7497149 (mod 8388608): B = 70751976451858 (mod 79164837199872), clock 43, endpoint 28046189054 + 31381059609 z. -/
def route898 : Chain :=
  ⟨⟨70751976451858, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70751976451858 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 7497405 (mod 8388608): B = 70754392370962 (mod 79164837199872), clock 43, endpoint 84141440183 + 94143178827 z. -/
def route899 : Chain :=
  ⟨⟨70754392370962, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70754392370962 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 7497407 (mod 8388608): B = 70754411245330 (mod 79164837199872), clock 43, endpoint 84141462629 + 94143178827 z. -/
def route900 : Chain :=
  ⟨⟨70754411245330, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70754411245330 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 7497454 (mod 8388608): B = 70754854792978 (mod 79164837199872), clock 43, endpoint 252425970290 + 282429536481 z. -/
def route901 : Chain :=
  ⟨⟨70754854792978, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70754854792978 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 7498046 (mod 8388608): B = 70760441605906 (mod 79164837199872), clock 43, endpoint 252445901879 + 282429536481 z. -/
def route902 : Chain :=
  ⟨⟨70760441605906, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70760441605906 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 7498116 (mod 8388608): B = 70761102208786 (mod 79164837199872), clock 43, endpoint 252448258655 + 282429536481 z. -/
def route903 : Chain :=
  ⟨⟨70761102208786, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70761102208786 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 7498963 (mod 8388608): B = 70769095503634 (mod 79164837199872), clock 43, endpoint 28052975072 + 31381059609 z. -/
def route904 : Chain :=
  ⟨⟨70769095503634, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70769095503634 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 7499171 (mod 8388608): B = 70771058437906 (mod 79164837199872), clock 43, endpoint 252483778631 + 282429536481 z. -/
def route905 : Chain :=
  ⟨⟨70771058437906, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70771058437906 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 7499307 (mod 8388608): B = 70772341894930 (mod 79164837199872), clock 43, endpoint 28054261946 + 31381059609 z. -/
def route906 : Chain :=
  ⟨⟨70772341894930, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70772341894930 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 7499482 (mod 8388608): B = 70773993402130 (mod 79164837199872), clock 43, endpoint 28054916606 + 31381059609 z. -/
def route907 : Chain :=
  ⟨⟨70773993402130, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70773993402130 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 7499734 (mod 8388608): B = 70776371572498 (mod 79164837199872), clock 43, endpoint 757508201525 + 847288609443 z. -/
def route908 : Chain :=
  ⟨⟨70776371572498, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70776371572498 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 7500015 (mod 8388608): B = 70779023421202 (mod 79164837199872), clock 43, endpoint 84170731538 + 94143178827 z. -/
def route909 : Chain :=
  ⟨⟨70779023421202, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70779023421202 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 7500100 (mod 8388608): B = 70779825581842 (mod 79164837199872), clock 43, endpoint 252515056412 + 282429536481 z. -/
def route910 : Chain :=
  ⟨⟨70779825581842, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70779825581842 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 7500641 (mod 8388608): B = 70784931098386 (mod 79164837199872), clock 43, endpoint 84177756974 + 94143178827 z. -/
def route911 : Chain :=
  ⟨⟨70784931098386, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70784931098386 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 7500993 (mod 8388608): B = 70788252987154 (mod 79164837199872), clock 43, endpoint 252545122136 + 282429536481 z. -/
def route912 : Chain :=
  ⟨⟨70788252987154, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70788252987154 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 7501059 (mod 8388608): B = 70788875841298 (mod 79164837199872), clock 43, endpoint 84182448080 + 94143178827 z. -/
def route913 : Chain :=
  ⟨⟨70788875841298, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70788875841298 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 7501129 (mod 8388608): B = 70789536444178 (mod 79164837199872), clock 43, endpoint 84183233672 + 94143178827 z. -/
def route914 : Chain :=
  ⟨⟨70789536444178, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70789536444178 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 7501513 (mod 8388608): B = 70793160322834 (mod 79164837199872), clock 43, endpoint 84187543205 + 94143178827 z. -/
def route915 : Chain :=
  ⟨⟨70793160322834, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70793160322834 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 7501709 (mod 8388608): B = 70795010010898 (mod 79164837199872), clock 43, endpoint 3118138625 + 3486784401 z. -/
def route916 : Chain :=
  ⟨⟨70795010010898, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70795010010898 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 7501782 (mod 8388608): B = 70795698925330 (mod 79164837199872), clock 43, endpoint 252571686365 + 282429536481 z. -/
def route917 : Chain :=
  ⟨⟨70795698925330, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70795698925330 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 7502185 (mod 8388608): B = 70799502110482 (mod 79164837199872), clock 43, endpoint 84195084887 + 94143178827 z. -/
def route918 : Chain :=
  ⟨⟨70799502110482, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70799502110482 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 7502301 (mod 8388608): B = 70800596823826 (mod 79164837199872), clock 43, endpoint 3118384694 + 3486784401 z. -/
def route919 : Chain :=
  ⟨⟨70800596823826, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70800596823826 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 7502350 (mod 8388608): B = 70801059245842 (mod 79164837199872), clock 43, endpoint 2273317289246 + 2541865828329 z. -/
def route920 : Chain :=
  ⟨⟨70801059245842, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70801059245842 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 7503070 (mod 8388608): B = 70807854018322 (mod 79164837199872), clock 43, endpoint 252615051038 + 282429536481 z. -/
def route921 : Chain :=
  ⟨⟨70807854018322, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70807854018322 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 7503076 (mod 8388608): B = 70807910641426 (mod 79164837199872), clock 43, endpoint 757845759143 + 847288609443 z. -/
def route922 : Chain :=
  ⟨⟨70807910641426, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70807910641426 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 7503287 (mod 8388608): B = 70809901887250 (mod 79164837199872), clock 43, endpoint 84207452348 + 94143178827 z. -/
def route923 : Chain :=
  ⟨⟨70809901887250, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70809901887250 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 7503406 (mod 8388608): B = 70811024912146 (mod 79164837199872), clock 43, endpoint 2273637272051 + 2541865828329 z. -/
def route924 : Chain :=
  ⟨⟨70811024912146, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70811024912146 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 7503488 (mod 8388608): B = 70811798761234 (mod 79164837199872), clock 43, endpoint 252629124356 + 282429536481 z. -/
def route925 : Chain :=
  ⟨⟨70811798761234, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70811798761234 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 7503824 (mod 8388608): B = 70814969655058 (mod 79164837199872), clock 43, endpoint 2273763931913 + 2541865828329 z. -/
def route926 : Chain :=
  ⟨⟨70814969655058, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70814969655058 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 7504088 (mod 8388608): B = 70817461071634 (mod 79164837199872), clock 43, endpoint 84216441764 + 94143178827 z. -/
def route927 : Chain :=
  ⟨⟨70817461071634, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70817461071634 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 7504730 (mod 8388608): B = 70823519743762 (mod 79164837199872), clock 43, endpoint 252670940291 + 282429536481 z. -/
def route928 : Chain :=
  ⟨⟨70823519743762, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70823519743762 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 7504807 (mod 8388608): B = 70824246406930 (mod 79164837199872), clock 43, endpoint 28074836972 + 31381059609 z. -/
def route929 : Chain :=
  ⟨⟨70824246406930, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70824246406930 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 7504893 (mod 8388608): B = 70825058004754 (mod 79164837199872), clock 43, endpoint 84225476072 + 94143178827 z. -/
def route930 : Chain :=
  ⟨⟨70825058004754, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70825058004754 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 7504954 (mod 8388608): B = 70825633672978 (mod 79164837199872), clock 43, endpoint 252678481973 + 282429536481 z. -/
def route931 : Chain :=
  ⟨⟨70825633672978, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70825633672978 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 7505159 (mod 8388608): B = 70827568295698 (mod 79164837199872), clock 43, endpoint 9358717925 + 10460353203 z. -/
def route932 : Chain :=
  ⟨⟨70827568295698, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70827568295698 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 7505566 (mod 8388608): B = 70831409229586 (mod 79164837199872), clock 43, endpoint 758097260777 + 847288609443 z. -/
def route933 : Chain :=
  ⟨⟨70831409229586, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70831409229586 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 7505677 (mod 8388608): B = 70832456757010 (mod 79164837199872), clock 43, endpoint 28078091567 + 31381059609 z. -/
def route934 : Chain :=
  ⟨⟨70832456757010, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70832456757010 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 7505762 (mod 8388608): B = 70833258917650 (mod 79164837199872), clock 43, endpoint 84235228634 + 94143178827 z. -/
def route935 : Chain :=
  ⟨⟨70833258917650, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70833258917650 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 7505969 (mod 8388608): B = 70835212414738 (mod 79164837199872), clock 43, endpoint 84237551741 + 94143178827 z. -/
def route936 : Chain :=
  ⟨⟨70835212414738, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70835212414738 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 7506132 (mod 8388608): B = 70836750675730 (mod 79164837199872), clock 43, endpoint 758154429422 + 847288609443 z. -/
def route937 : Chain :=
  ⟨⟨70836750675730, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70836750675730 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 7506524 (mod 8388608): B = 70840450051858 (mod 79164837199872), clock 43, endpoint 84243780362 + 94143178827 z. -/
def route938 : Chain :=
  ⟨⟨70840450051858, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70840450051858 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 7506934 (mod 8388608): B = 70844319297298 (mod 79164837199872), clock 43, endpoint 252745145057 + 282429536481 z. -/
def route939 : Chain :=
  ⟨⟨70844319297298, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70844319297298 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 7507131 (mod 8388608): B = 70846178422546 (mod 79164837199872), clock 43, endpoint 2274765999275 + 2541865828329 z. -/
def route940 : Chain :=
  ⟨⟨70846178422546, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70846178422546 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 7507268 (mod 8388608): B = 70847471316754 (mod 79164837199872), clock 43, endpoint 758269170731 + 847288609443 z. -/
def route941 : Chain :=
  ⟨⟨70847471316754, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70847471316754 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 7507515 (mod 8388608): B = 70849802301202 (mod 79164837199872), clock 43, endpoint 252764706296 + 282429536481 z. -/
def route942 : Chain :=
  ⟨⟨70849802301202, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70849802301202 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 7507640 (mod 8388608): B = 70850981949202 (mod 79164837199872), clock 43, endpoint 84256304942 + 94143178827 z. -/
def route943 : Chain :=
  ⟨⟨70850981949202, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70850981949202 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 7508047 (mod 8388608): B = 70854822883090 (mod 79164837199872), clock 43, endpoint 28086957533 + 31381059609 z. -/
def route944 : Chain :=
  ⟨⟨70854822883090, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70854822883090 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 7508287 (mod 8388608): B = 70857087807250 (mod 79164837199872), clock 43, endpoint 758372094494 + 847288609443 z. -/
def route945 : Chain :=
  ⟨⟨70857087807250, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70857087807250 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 7508479 (mod 8388608): B = 70858899746578 (mod 79164837199872), clock 43, endpoint 758391487391 + 847288609443 z. -/
def route946 : Chain :=
  ⟨⟨70858899746578, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70858899746578 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 7508989 (mod 8388608): B = 70863712710418 (mod 79164837199872), clock 43, endpoint 28090481474 + 31381059609 z. -/
def route947 : Chain :=
  ⟨⟨70863712710418, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70863712710418 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 7509168 (mod 8388608): B = 70865401966354 (mod 79164837199872), clock 43, endpoint 758461079612 + 847288609443 z. -/
def route948 : Chain :=
  ⟨⟨70865401966354, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70865401966354 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 7509314 (mod 8388608): B = 70866779795218 (mod 79164837199872), clock 43, endpoint 84275091812 + 94143178827 z. -/
def route949 : Chain :=
  ⟨⟨70866779795218, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70866779795218 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 7510488 (mod 8388608): B = 70877859049234 (mod 79164837199872), clock 43, endpoint 28096089104 + 31381059609 z. -/
def route950 : Chain :=
  ⟨⟨70877859049234, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70877859049234 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 7510980 (mod 8388608): B = 70882502143762 (mod 79164837199872), clock 43, endpoint 84293788898 + 94143178827 z. -/
def route951 : Chain :=
  ⟨⟨70882502143762, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70882502143762 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 7511326 (mod 8388608): B = 70885767409426 (mod 79164837199872), clock 43, endpoint 758679047696 + 847288609443 z. -/
def route952 : Chain :=
  ⟨⟨70885767409426, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70885767409426 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 7511634 (mod 8388608): B = 70888674062098 (mod 79164837199872), clock 43, endpoint 28100376191 + 31381059609 z. -/
def route953 : Chain :=
  ⟨⟨70888674062098, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70888674062098 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 7511796 (mod 8388608): B = 70890202885906 (mod 79164837199872), clock 43, endpoint 252908839964 + 282429536481 z. -/
def route954 : Chain :=
  ⟨⟨70890202885906, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70890202885906 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 7512098 (mod 8388608): B = 70893052915474 (mod 79164837199872), clock 43, endpoint 252919007768 + 282429536481 z. -/
def route955 : Chain :=
  ⟨⟨70893052915474, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70893052915474 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 7512159 (mod 8388608): B = 70893628583698 (mod 79164837199872), clock 43, endpoint 28102340171 + 31381059609 z. -/
def route956 : Chain :=
  ⟨⟨70893628583698, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70893628583698 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 7512164 (mod 8388608): B = 70893675769618 (mod 79164837199872), clock 43, endpoint 84307076624 + 94143178827 z. -/
def route957 : Chain :=
  ⟨⟨70893675769618, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70893675769618 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 7512388 (mod 8388608): B = 70895789698834 (mod 79164837199872), clock 43, endpoint 252928771553 + 282429536481 z. -/
def route958 : Chain :=
  ⟨⟨70895789698834, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70895789698834 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 7512704 (mod 8388608): B = 70898771848978 (mod 79164837199872), clock 43, endpoint 252939410714 + 282429536481 z. -/
def route959 : Chain :=
  ⟨⟨70898771848978, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70898771848978 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 7512721 (mod 8388608): B = 70898932281106 (mod 79164837199872), clock 43, endpoint 84313327691 + 94143178827 z. -/
def route960 : Chain :=
  ⟨⟨70898932281106, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70898932281106 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 7512797 (mod 8388608): B = 70899649507090 (mod 79164837199872), clock 43, endpoint 9368242292 + 10460353203 z. -/
def route961 : Chain :=
  ⟨⟨70899649507090, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70899649507090 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 7512850 (mod 8388608): B = 70900149677842 (mod 79164837199872), clock 43, endpoint 28104925142 + 31381059609 z. -/
def route962 : Chain :=
  ⟨⟨70900149677842, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70900149677842 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 7512852 (mod 8388608): B = 70900168552210 (mod 79164837199872), clock 43, endpoint 252944393609 + 282429536481 z. -/
def route963 : Chain :=
  ⟨⟨70900168552210, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70900168552210 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 7512861 (mod 8388608): B = 70900253486866 (mod 79164837199872), clock 43, endpoint 84314898875 + 94143178827 z. -/
def route964 : Chain :=
  ⟨⟨70900253486866, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70900253486866 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 7512914 (mod 8388608): B = 70900753657618 (mod 79164837199872), clock 43, endpoint 252946481042 + 282429536481 z. -/
def route965 : Chain :=
  ⟨⟨70900753657618, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70900753657618 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 7513155 (mod 8388608): B = 70903028018962 (mod 79164837199872), clock 43, endpoint 758863785242 + 847288609443 z. -/
def route966 : Chain :=
  ⟨⟨70903028018962, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70903028018962 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 7513243 (mod 8388608): B = 70903858491154 (mod 79164837199872), clock 43, endpoint 84319185962 + 94143178827 z. -/
def route967 : Chain :=
  ⟨⟨70903858491154, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70903858491154 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 7513313 (mod 8388608): B = 70904519094034 (mod 79164837199872), clock 43, endpoint 84319971554 + 94143178827 z. -/
def route968 : Chain :=
  ⟨⟨70904519094034, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70904519094034 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 7513325 (mod 8388608): B = 70904632340242 (mod 79164837199872), clock 43, endpoint 84320106227 + 94143178827 z. -/
def route969 : Chain :=
  ⟨⟨70904632340242, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70904632340242 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 7513410 (mod 8388608): B = 70905434500882 (mod 79164837199872), clock 43, endpoint 28107020054 + 31381059609 z. -/
def route970 : Chain :=
  ⟨⟨70905434500882, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70905434500882 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 7513607 (mod 8388608): B = 70907293626130 (mod 79164837199872), clock 43, endpoint 252969813119 + 282429536481 z. -/
def route971 : Chain :=
  ⟨⟨70907293626130, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70907293626130 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 7514002 (mod 8388608): B = 70911021313810 (mod 79164837199872), clock 43, endpoint 28109234675 + 31381059609 z. -/
def route972 : Chain :=
  ⟨⟨70911021313810, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70911021313810 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 7514489 (mod 8388608): B = 70915617222418 (mod 79164837199872), clock 43, endpoint 28111056500 + 31381059609 z. -/
def route973 : Chain :=
  ⟨⟨70915617222418, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70915617222418 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 7514705 (mod 8388608): B = 70917655654162 (mod 79164837199872), clock 43, endpoint 84335593610 + 94143178827 z. -/
def route974 : Chain :=
  ⟨⟨70917655654162, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70917655654162 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 7514755 (mod 8388608): B = 70918127513362 (mod 79164837199872), clock 43, endpoint 253008464240 + 282429536481 z. -/
def route975 : Chain :=
  ⟨⟨70918127513362, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70918127513362 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 7514798 (mod 8388608): B = 70918533312274 (mod 79164837199872), clock 43, endpoint 28112212442 + 31381059609 z. -/
def route976 : Chain :=
  ⟨⟨70918533312274, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70918533312274 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 7515035 (mod 8388608): B = 70920769924882 (mod 79164837199872), clock 43, endpoint 759053674028 + 847288609443 z. -/
def route977 : Chain :=
  ⟨⟨70920769924882, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70920769924882 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 7515088 (mod 8388608): B = 70921270095634 (mod 79164837199872), clock 43, endpoint 84339891920 + 94143178827 z. -/
def route978 : Chain :=
  ⟨⟨70921270095634, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70921270095634 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 7515183 (mod 8388608): B = 70922166628114 (mod 79164837199872), clock 43, endpoint 28113652694 + 31381059609 z. -/
def route979 : Chain :=
  ⟨⟨70922166628114, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70922166628114 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 7515209 (mod 8388608): B = 70922411994898 (mod 79164837199872), clock 43, endpoint 253023749615 + 282429536481 z. -/
def route980 : Chain :=
  ⟨⟨70922411994898, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70922411994898 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 7515294 (mod 8388608): B = 70923214155538 (mod 79164837199872), clock 43, endpoint 759079834238 + 847288609443 z. -/
def route981 : Chain :=
  ⟨⟨70923214155538, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70923214155538 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 7515624 (mod 8388608): B = 70926328426258 (mod 79164837199872), clock 43, endpoint 759113165780 + 847288609443 z. -/
def route982 : Chain :=
  ⟨⟨70926328426258, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70926328426258 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 7515846 (mod 8388608): B = 70928423481106 (mod 79164837199872), clock 43, endpoint 253045196273 + 282429536481 z. -/
def route983 : Chain :=
  ⟨⟨70928423481106, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70928423481106 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 7516055 (mod 8388608): B = 70930395852562 (mod 79164837199872), clock 43, endpoint 28116914771 + 31381059609 z. -/
def route984 : Chain :=
  ⟨⟨70930395852562, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70930395852562 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 7516093 (mod 8388608): B = 70930754465554 (mod 79164837199872), clock 43, endpoint 28117056926 + 31381059609 z. -/
def route985 : Chain :=
  ⟨⟨70930754465554, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70930754465554 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 7516265 (mod 8388608): B = 70932377661202 (mod 79164837199872), clock 43, endpoint 28117700363 + 31381059609 z. -/
def route986 : Chain :=
  ⟨⟨70932377661202, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70932377661202 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 7516292 (mod 8388608): B = 70932632465170 (mod 79164837199872), clock 43, endpoint 759180636902 + 847288609443 z. -/
def route987 : Chain :=
  ⟨⟨70932632465170, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70932632465170 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 7516403 (mod 8388608): B = 70933679992594 (mod 79164837199872), clock 43, endpoint 253063949474 + 282429536481 z. -/
def route988 : Chain :=
  ⟨⟨70933679992594, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70933679992594 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 7516934 (mod 8388608): B = 70938691137298 (mod 79164837199872), clock 43, endpoint 84360609101 + 94143178827 z. -/
def route989 : Chain :=
  ⟨⟨70938691137298, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70938691137298 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 7517020 (mod 8388608): B = 70939502735122 (mod 79164837199872), clock 43, endpoint 253084722770 + 282429536481 z. -/
def route990 : Chain :=
  ⟨⟨70939502735122, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70939502735122 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 7517142 (mod 8388608): B = 70940654071570 (mod 79164837199872), clock 43, endpoint 84362943431 + 94143178827 z. -/
def route991 : Chain :=
  ⟨⟨70940654071570, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70940654071570 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 7517166 (mod 8388608): B = 70940880563986 (mod 79164837199872), clock 43, endpoint 28121070926 + 31381059609 z. -/
def route992 : Chain :=
  ⟨⟨70940880563986, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70940880563986 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 7517664 (mod 8388608): B = 70945580281618 (mod 79164837199872), clock 43, endpoint 84368801702 + 94143178827 z. -/
def route993 : Chain :=
  ⟨⟨70945580281618, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70945580281618 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 7517745 (mod 8388608): B = 70946344693522 (mod 79164837199872), clock 43, endpoint 84369710747 + 94143178827 z. -/
def route994 : Chain :=
  ⟨⟨70946344693522, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70946344693522 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 7517769 (mod 8388608): B = 70946571185938 (mod 79164837199872), clock 43, endpoint 84369980090 + 94143178827 z. -/
def route995 : Chain :=
  ⟨⟨70946571185938, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70946571185938 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 7517793 (mod 8388608): B = 70946797678354 (mod 79164837199872), clock 43, endpoint 28123416479 + 31381059609 z. -/
def route996 : Chain :=
  ⟨⟨70946797678354, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70946797678354 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 7518039 (mod 8388608): B = 70949119225618 (mod 79164837199872), clock 43, endpoint 253119030689 + 282429536481 z. -/
def route997 : Chain :=
  ⟨⟨70949119225618, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70949119225618 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 7518100 (mod 8388608): B = 70949694893842 (mod 79164837199872), clock 43, endpoint 2278089760052 + 2541865828329 z. -/
def route998 : Chain :=
  ⟨⟨70949694893842, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70949694893842 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 7518340 (mod 8388608): B = 70951959818002 (mod 79164837199872), clock 43, endpoint 2278162483418 + 2541865828329 z. -/
def route999 : Chain :=
  ⟨⟨70951959818002, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70951959818002 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 7518360 (mod 8388608): B = 70952148561682 (mod 79164837199872), clock 43, endpoint 84376612730 + 94143178827 z. -/
def route1000 : Chain :=
  ⟨⟨70952148561682, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70952148561682 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 7518396 (mod 8388608): B = 70952488300306 (mod 79164837199872), clock 43, endpoint 759393150734 + 847288609443 z. -/
def route1001 : Chain :=
  ⟨⟨70952488300306, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70952488300306 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 7518672 (mod 8388608): B = 70955092963090 (mod 79164837199872), clock 43, endpoint 759421028027 + 847288609443 z. -/
def route1002 : Chain :=
  ⟨⟨70955092963090, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70955092963090 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 7518868 (mod 8388608): B = 70956942651154 (mod 79164837199872), clock 43, endpoint 759440824940 + 847288609443 z. -/
def route1003 : Chain :=
  ⟨⟨70956942651154, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70956942651154 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 7518910 (mod 8388608): B = 70957339012882 (mod 79164837199872), clock 43, endpoint 28127595080 + 31381059609 z. -/
def route1004 : Chain :=
  ⟨⟨70957339012882, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70957339012882 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 7519143 (mod 8388608): B = 70959537876754 (mod 79164837199872), clock 43, endpoint 253156200410 + 282429536481 z. -/
def route1005 : Chain :=
  ⟨⟨70959537876754, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70959537876754 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 7519369 (mod 8388608): B = 70961670680338 (mod 79164837199872), clock 43, endpoint 759491428286 + 847288609443 z. -/
def route1006 : Chain :=
  ⟨⟨70961670680338, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70961670680338 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 7519426 (mod 8388608): B = 70962208599826 (mod 79164837199872), clock 43, endpoint 253165728521 + 282429536481 z. -/
def route1007 : Chain :=
  ⟨⟨70962208599826, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70962208599826 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 7519744 (mod 8388608): B = 70965209624338 (mod 79164837199872), clock 43, endpoint 2278587915101 + 2541865828329 z. -/
def route1008 : Chain :=
  ⟨⟨70965209624338, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70965209624338 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 7520298 (mod 8388608): B = 70970437824274 (mod 79164837199872), clock 43, endpoint 28132787468 + 31381059609 z. -/
def route1009 : Chain :=
  ⟨⟨70970437824274, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70970437824274 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 7520857 (mod 8388608): B = 70975713210130 (mod 79164837199872), clock 43, endpoint 9378292880 + 10460353203 z. -/
def route1010 : Chain :=
  ⟨⟨70975713210130, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70975713210130 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 7521001 (mod 8388608): B = 70977072164626 (mod 79164837199872), clock 43, endpoint 28135417331 + 31381059609 z. -/
def route1011 : Chain :=
  ⟨⟨70977072164626, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70977072164626 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 7521716 (mod 8388608): B = 70983819751186 (mod 79164837199872), clock 43, endpoint 759728486249 + 847288609443 z. -/
def route1012 : Chain :=
  ⟨⟨70983819751186, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70983819751186 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 7522122 (mod 8388608): B = 70987651247890 (mod 79164837199872), clock 43, endpoint 84418832684 + 94143178827 z. -/
def route1013 : Chain :=
  ⟨⟨70987651247890, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70987651247890 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 7522259 (mod 8388608): B = 70988944142098 (mod 79164837199872), clock 43, endpoint 84420370199 + 94143178827 z. -/
def route1014 : Chain :=
  ⟨⟨70988944142098, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70988944142098 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 7522491 (mod 8388608): B = 70991133568786 (mod 79164837199872), clock 43, endpoint 28140991292 + 31381059609 z. -/
def route1015 : Chain :=
  ⟨⟨70991133568786, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70991133568786 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 7522574 (mod 8388608): B = 70991916855058 (mod 79164837199872), clock 43, endpoint 84423905363 + 94143178827 z. -/
def route1016 : Chain :=
  ⟨⟨70991916855058, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70991916855058 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 7522974 (mod 8388608): B = 70995691728658 (mod 79164837199872), clock 43, endpoint 2279566650383 + 2541865828329 z. -/
def route1017 : Chain :=
  ⟨⟨70995691728658, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70995691728658 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 7523121 (mod 8388608): B = 70997078994706 (mod 79164837199872), clock 43, endpoint 28143348068 + 31381059609 z. -/
def route1018 : Chain :=
  ⟨⟨70997078994706, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70997078994706 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 7523748 (mod 8388608): B = 71002996109074 (mod 79164837199872), clock 43, endpoint 253311242582 + 282429536481 z. -/
def route1019 : Chain :=
  ⟨⟨71002996109074, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71002996109074 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 7524027 (mod 8388608): B = 71005629083410 (mod 79164837199872), clock 43, endpoint 253320636017 + 282429536481 z. -/
def route1020 : Chain :=
  ⟨⟨71005629083410, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71005629083410 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 7524452 (mod 8388608): B = 71009639886610 (mod 79164837199872), clock 43, endpoint 84444981671 + 94143178827 z. -/
def route1021 : Chain :=
  ⟨⟨71009639886610, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71009639886610 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 7524675 (mod 8388608): B = 71011744378642 (mod 79164837199872), clock 43, endpoint 760027359077 + 847288609443 z. -/
def route1022 : Chain :=
  ⟨⟨71011744378642, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71011744378642 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 7524688 (mod 8388608): B = 71011867062034 (mod 79164837199872), clock 43, endpoint 253342890713 + 282429536481 z. -/
def route1023 : Chain :=
  ⟨⟨71011867062034, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71011867062034 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 7524942 (mod 8388608): B = 71014264106770 (mod 79164837199872), clock 43, endpoint 84450480815 + 94143178827 z. -/
def route1024 : Chain :=
  ⟨⟨71014264106770, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71014264106770 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 7525152 (mod 8388608): B = 71016245915410 (mod 79164837199872), clock 43, endpoint 253358512769 + 282429536481 z. -/
def route1025 : Chain :=
  ⟨⟨71016245915410, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71016245915410 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 7525268 (mod 8388608): B = 71017340628754 (mod 79164837199872), clock 43, endpoint 253362418283 + 282429536481 z. -/
def route1026 : Chain :=
  ⟨⟨71017340628754, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71017340628754 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 7525478 (mod 8388608): B = 71019322437394 (mod 79164837199872), clock 43, endpoint 253369488611 + 282429536481 z. -/
def route1027 : Chain :=
  ⟨⟨71019322437394, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71019322437394 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 7525722 (mod 8388608): B = 71021625110290 (mod 79164837199872), clock 43, endpoint 253377703658 + 282429536481 z. -/
def route1028 : Chain :=
  ⟨⟨71021625110290, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71021625110290 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 7526019 (mod 8388608): B = 71024427953938 (mod 79164837199872), clock 43, endpoint 84462567707 + 94143178827 z. -/
def route1029 : Chain :=
  ⟨⟨71024427953938, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71024427953938 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 7526365 (mod 8388608): B = 71027693219602 (mod 79164837199872), clock 43, endpoint 760198056977 + 847288609443 z. -/
def route1030 : Chain :=
  ⟨⟨71027693219602, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71027693219602 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 7526643 (mod 8388608): B = 71030316756754 (mod 79164837199872), clock 43, endpoint 760226136275 + 847288609443 z. -/
def route1031 : Chain :=
  ⟨⟨71030316756754, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71030316756754 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 7527418 (mod 8388608): B = 71037630574354 (mod 79164837199872), clock 43, endpoint 84478268324 + 94143178827 z. -/
def route1032 : Chain :=
  ⟨⟨71037630574354, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71037630574354 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 7528436 (mod 8388608): B = 71047237627666 (mod 79164837199872), clock 43, endpoint 253469079218 + 282429536481 z. -/
def route1033 : Chain :=
  ⟨⟨71047237627666, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71047237627666 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 7528508 (mod 8388608): B = 71047917104914 (mod 79164837199872), clock 43, endpoint 760414509989 + 847288609443 z. -/
def route1034 : Chain :=
  ⟨⟨71047917104914, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71047917104914 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 7528561 (mod 8388608): B = 71048417275666 (mod 79164837199872), clock 43, endpoint 84491095916 + 94143178827 z. -/
def route1035 : Chain :=
  ⟨⟨71048417275666, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71048417275666 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 7528576 (mod 8388608): B = 71048558833426 (mod 79164837199872), clock 43, endpoint 253473792770 + 282429536481 z. -/
def route1036 : Chain :=
  ⟨⟨71048558833426, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71048558833426 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 7528703 (mod 8388608): B = 71049757355794 (mod 79164837199872), clock 43, endpoint 253478068634 + 282429536481 z. -/
def route1037 : Chain :=
  ⟨⟨71049757355794, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71049757355794 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 7529662 (mod 8388608): B = 71058807615250 (mod 79164837199872), clock 43, endpoint 28167817385 + 31381059609 z. -/
def route1038 : Chain :=
  ⟨⟨71058807615250, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71058807615250 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 7529713 (mod 8388608): B = 71059288911634 (mod 79164837199872), clock 43, endpoint 253512073541 + 282429536481 z. -/
def route1039 : Chain :=
  ⟨⟨71059288911634, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71059288911634 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 7529872 (mod 8388608): B = 71060789423890 (mod 79164837199872), clock 43, endpoint 28168602977 + 31381059609 z. -/
def route1040 : Chain :=
  ⟨⟨71060789423890, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71060789423890 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 7530194 (mod 8388608): B = 71063828197138 (mod 79164837199872), clock 43, endpoint 760584803870 + 847288609443 z. -/
def route1041 : Chain :=
  ⟨⟨71063828197138, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71063828197138 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 7530258 (mod 8388608): B = 71064432176914 (mod 79164837199872), clock 43, endpoint 253530422723 + 282429536481 z. -/
def route1042 : Chain :=
  ⟨⟨71064432176914, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71064432176914 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 7530803 (mod 8388608): B = 71069575442194 (mod 79164837199872), clock 43, endpoint 253548771905 + 282429536481 z. -/
def route1043 : Chain :=
  ⟨⟨71069575442194, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71069575442194 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 7531403 (mod 8388608): B = 71075237752594 (mod 79164837199872), clock 43, endpoint 28174330316 + 31381059609 z. -/
def route1044 : Chain :=
  ⟨⟨71075237752594, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71075237752594 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 7531416 (mod 8388608): B = 71075360435986 (mod 79164837199872), clock 43, endpoint 84523136843 + 94143178827 z. -/
def route1045 : Chain :=
  ⟨⟨71075360435986, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71075360435986 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 7531519 (mod 8388608): B = 71076332465938 (mod 79164837199872), clock 43, endpoint 84524292785 + 94143178827 z. -/
def route1046 : Chain :=
  ⟨⟨71076332465938, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71076332465938 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 7531521 (mod 8388608): B = 71076351340306 (mod 79164837199872), clock 43, endpoint 84524315231 + 94143178827 z. -/
def route1047 : Chain :=
  ⟨⟨71076351340306, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71076351340306 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 7531534 (mod 8388608): B = 71076474023698 (mod 79164837199872), clock 43, endpoint 2282160450395 + 2541865828329 z. -/
def route1048 : Chain :=
  ⟨⟨71076474023698, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71076474023698 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 7531647 (mod 8388608): B = 71077540425490 (mod 79164837199872), clock 43, endpoint 9391747700 + 10460353203 z. -/
def route1049 : Chain :=
  ⟨⟨71077540425490, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71077540425490 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 7531671 (mod 8388608): B = 71077766917906 (mod 79164837199872), clock 43, endpoint 760733987771 + 847288609443 z. -/
def route1050 : Chain :=
  ⟨⟨71077766917906, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71077766917906 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 7532001 (mod 8388608): B = 71080881188626 (mod 79164837199872), clock 43, endpoint 28176567383 + 31381059609 z. -/
def route1051 : Chain :=
  ⟨⟨71080881188626, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71080881188626 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 7532111 (mod 8388608): B = 71081919278866 (mod 79164837199872), clock 43, endpoint 84530936648 + 94143178827 z. -/
def route1052 : Chain :=
  ⟨⟨71081919278866, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71081919278866 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 7532927 (mod 8388608): B = 71089620021010 (mod 79164837199872), clock 43, endpoint 253620283214 + 282429536481 z. -/
def route1053 : Chain :=
  ⟨⟨71089620021010, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71089620021010 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 7534007 (mod 8388608): B = 71099812179730 (mod 79164837199872), clock 43, endpoint 253656644897 + 282429536481 z. -/
def route1054 : Chain :=
  ⟨⟨71099812179730, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71099812179730 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 7534633 (mod 8388608): B = 71105719856914 (mod 79164837199872), clock 43, endpoint 253677721205 + 282429536481 z. -/
def route1055 : Chain :=
  ⟨⟨71105719856914, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71105719856914 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 7535385 (mod 8388608): B = 71112816619282 (mod 79164837199872), clock 43, endpoint 84567679904 + 94143178827 z. -/
def route1056 : Chain :=
  ⟨⟨71112816619282, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71112816619282 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 7535442 (mod 8388608): B = 71113354538770 (mod 79164837199872), clock 43, endpoint 28189439867 + 31381059609 z. -/
def route1057 : Chain :=
  ⟨⟨71113354538770, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71113354538770 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 7535453 (mod 8388608): B = 71113458347794 (mod 79164837199872), clock 43, endpoint 84568443050 + 94143178827 z. -/
def route1058 : Chain :=
  ⟨⟨71113458347794, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71113458347794 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 7535891 (mod 8388608): B = 71117591834386 (mod 79164837199872), clock 43, endpoint 761160227492 + 847288609443 z. -/
def route1059 : Chain :=
  ⟨⟨71117591834386, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71117591834386 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 7536107 (mod 8388608): B = 71119630266130 (mod 79164837199872), clock 43, endpoint 28191927575 + 31381059609 z. -/
def route1060 : Chain :=
  ⟨⟨71119630266130, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71119630266130 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 7536114 (mod 8388608): B = 71119696326418 (mod 79164837199872), clock 43, endpoint 84575861282 + 94143178827 z. -/
def route1061 : Chain :=
  ⟨⟨71119696326418, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71119696326418 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 7536349 (mod 8388608): B = 71121914064658 (mod 79164837199872), clock 43, endpoint 28192832876 + 31381059609 z. -/
def route1062 : Chain :=
  ⟨⟨71121914064658, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71121914064658 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 7536429 (mod 8388608): B = 71122669039378 (mod 79164837199872), clock 43, endpoint 84579396446 + 94143178827 z. -/
def route1063 : Chain :=
  ⟨⟨71122669039378, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71122669039378 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 7536585 (mod 8388608): B = 71124141240082 (mod 79164837199872), clock 43, endpoint 253743441581 + 282429536481 z. -/
def route1064 : Chain :=
  ⟨⟨71124141240082, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71124141240082 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 7536722 (mod 8388608): B = 71125434134290 (mod 79164837199872), clock 43, endpoint 253748054126 + 282429536481 z. -/
def route1065 : Chain :=
  ⟨⟨71125434134290, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71125434134290 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 7536878 (mod 8388608): B = 71126906334994 (mod 79164837199872), clock 43, endpoint 761259919106 + 847288609443 z. -/
def route1066 : Chain :=
  ⟨⟨71126906334994, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71126906334994 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 7537091 (mod 8388608): B = 71128916455186 (mod 79164837199872), clock 43, endpoint 761281433099 + 847288609443 z. -/
def route1067 : Chain :=
  ⟨⟨71128916455186, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71128916455186 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 7537994 (mod 8388608): B = 71137438232338 (mod 79164837199872), clock 43, endpoint 84596960036 + 94143178827 z. -/
def route1068 : Chain :=
  ⟨⟨71137438232338, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71137438232338 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 7538160 (mod 8388608): B = 71139004804882 (mod 79164837199872), clock 43, endpoint 253796469032 + 282429536481 z. -/
def route1069 : Chain :=
  ⟨⟨71139004804882, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71139004804882 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 7538685 (mod 8388608): B = 71143959326482 (mod 79164837199872), clock 43, endpoint 28201571651 + 31381059609 z. -/
def route1070 : Chain :=
  ⟨⟨71143959326482, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71143959326482 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 7538713 (mod 8388608): B = 71144223567634 (mod 79164837199872), clock 43, endpoint 9400558799 + 10460353203 z. -/
def route1071 : Chain :=
  ⟨⟨71144223567634, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71144223567634 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 7538795 (mod 8388608): B = 71144997416722 (mod 79164837199872), clock 43, endpoint 84605949452 + 94143178827 z. -/
def route1072 : Chain :=
  ⟨⟨71144997416722, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71144997416722 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 7538799 (mod 8388608): B = 71145035165458 (mod 79164837199872), clock 43, endpoint 28201998116 + 31381059609 z. -/
def route1073 : Chain :=
  ⟨⟨71145035165458, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71145035165458 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 7538889 (mod 8388608): B = 71145884512018 (mod 79164837199872), clock 43, endpoint 761463039503 + 847288609443 z. -/
def route1074 : Chain :=
  ⟨⟨71145884512018, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71145884512018 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 7539681 (mod 8388608): B = 71153358761746 (mod 79164837199872), clock 43, endpoint 253847678402 + 282429536481 z. -/
def route1075 : Chain :=
  ⟨⟨71153358761746, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71153358761746 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 7539682 (mod 8388608): B = 71153368198930 (mod 79164837199872), clock 43, endpoint 253847712071 + 282429536481 z. -/
def route1076 : Chain :=
  ⟨⟨71153368198930, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71153368198930 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 7540446 (mod 8388608): B = 71160578207506 (mod 79164837199872), clock 43, endpoint 253873434593 + 282429536481 z. -/
def route1077 : Chain :=
  ⟨⟨71160578207506, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71160578207506 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 7540691 (mod 8388608): B = 71162890317586 (mod 79164837199872), clock 43, endpoint 253881683309 + 282429536481 z. -/
def route1078 : Chain :=
  ⟨⟨71162890317586, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71162890317586 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 7541143 (mod 8388608): B = 71167155924754 (mod 79164837199872), clock 43, endpoint 253896901346 + 282429536481 z. -/
def route1079 : Chain :=
  ⟨⟨71167155924754, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71167155924754 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 7541302 (mod 8388608): B = 71168656437010 (mod 79164837199872), clock 43, endpoint 84634084865 + 94143178827 z. -/
def route1080 : Chain :=
  ⟨⟨71168656437010, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71168656437010 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 7541510 (mod 8388608): B = 71170619371282 (mod 79164837199872), clock 43, endpoint 84636419195 + 94143178827 z. -/
def route1081 : Chain :=
  ⟨⟨71170619371282, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71170619371282 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 7541850 (mod 8388608): B = 71173828013842 (mod 79164837199872), clock 43, endpoint 253920704780 + 282429536481 z. -/
def route1082 : Chain :=
  ⟨⟨71173828013842, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71173828013842 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 7541961 (mod 8388608): B = 71174875541266 (mod 79164837199872), clock 43, endpoint 761773325861 + 847288609443 z. -/
def route1083 : Chain :=
  ⟨⟨71174875541266, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71174875541266 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 7542055 (mod 8388608): B = 71175762636562 (mod 79164837199872), clock 43, endpoint 9404726177 + 10460353203 z. -/
def route1084 : Chain :=
  ⟨⟨71175762636562, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71175762636562 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 7542126 (mod 8388608): B = 71176432676626 (mod 79164837199872), clock 43, endpoint 761789991629 + 847288609443 z. -/
def route1085 : Chain :=
  ⟨⟨71176432676626, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71176432676626 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 7542238 (mod 8388608): B = 71177489641234 (mod 79164837199872), clock 43, endpoint 6856211737370 + 7625597484987 z. -/
def route1086 : Chain :=
  ⟨⟨71177489641234, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71177489641234 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 7542468 (mod 8388608): B = 71179660193554 (mod 79164837199872), clock 43, endpoint 2285473605680 + 2541865828329 z. -/
def route1087 : Chain :=
  ⟨⟨71179660193554, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71179660193554 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 7542616 (mod 8388608): B = 71181056896786 (mod 79164837199872), clock 43, endpoint 253946494640 + 282429536481 z. -/
def route1088 : Chain :=
  ⟨⟨71181056896786, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71181056896786 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 7542755 (mod 8388608): B = 71182368665362 (mod 79164837199872), clock 43, endpoint 253951174523 + 282429536481 z. -/
def route1089 : Chain :=
  ⟨⟨71182368665362, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71182368665362 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 7543236 (mod 8388608): B = 71186907950866 (mod 79164837199872), clock 43, endpoint 761902106816 + 847288609443 z. -/
def route1090 : Chain :=
  ⟨⟨71186907950866, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71186907950866 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 7543331 (mod 8388608): B = 71187804483346 (mod 79164837199872), clock 43, endpoint 2285735106779 + 2541865828329 z. -/
def route1091 : Chain :=
  ⟨⟨71187804483346, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71187804483346 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 7543738 (mod 8388608): B = 71191645417234 (mod 79164837199872), clock 43, endpoint 84661423463 + 94143178827 z. -/
def route1092 : Chain :=
  ⟨⟨71191645417234, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71191645417234 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 7543998 (mod 8388608): B = 71194099085074 (mod 79164837199872), clock 43, endpoint 253993024127 + 282429536481 z. -/
def route1093 : Chain :=
  ⟨⟨71194099085074, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71194099085074 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 7544041 (mod 8388608): B = 71194504883986 (mod 79164837199872), clock 43, endpoint 9407202662 + 10460353203 z. -/
def route1094 : Chain :=
  ⟨⟨71194504883986, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71194504883986 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 7544089 (mod 8388608): B = 71194957868818 (mod 79164837199872), clock 43, endpoint 28221787550 + 31381059609 z. -/
def route1095 : Chain :=
  ⟨⟨71194957868818, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71194957868818 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 7544190 (mod 8388608): B = 71195911024402 (mod 79164837199872), clock 43, endpoint 84666496142 + 94143178827 z. -/
def route1096 : Chain :=
  ⟨⟨71195911024402, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71195911024402 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 7544192 (mod 8388608): B = 71195929898770 (mod 79164837199872), clock 43, endpoint 84666518588 + 94143178827 z. -/
def route1097 : Chain :=
  ⟨⟨71195929898770, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71195929898770 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 7544624 (mod 8388608): B = 71200006762258 (mod 79164837199872), clock 43, endpoint 254014100435 + 282429536481 z. -/
def route1098 : Chain :=
  ⟨⟨71200006762258, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71200006762258 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 7544884 (mod 8388608): B = 71202460430098 (mod 79164837199872), clock 43, endpoint 762068562518 + 847288609443 z. -/
def route1099 : Chain :=
  ⟨⟨71202460430098, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71202460430098 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 7545181 (mod 8388608): B = 71205263273746 (mod 79164837199872), clock 43, endpoint 254032853636 + 282429536481 z. -/
def route1100 : Chain :=
  ⟨⟨71205263273746, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71205263273746 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 7545271 (mod 8388608): B = 71206112620306 (mod 79164837199872), clock 43, endpoint 84678627926 + 94143178827 z. -/
def route1101 : Chain :=
  ⟨⟨71206112620306, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71206112620306 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 7545366 (mod 8388608): B = 71207009152786 (mod 79164837199872), clock 43, endpoint 254039082257 + 282429536481 z. -/
def route1102 : Chain :=
  ⟨⟨71207009152786, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71207009152786 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 7545495 (mod 8388608): B = 71208226549522 (mod 79164837199872), clock 43, endpoint 762130276373 + 847288609443 z. -/
def route1103 : Chain :=
  ⟨⟨71208226549522, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71208226549522 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 7545598 (mod 8388608): B = 71209198579474 (mod 79164837199872), clock 43, endpoint 254046893285 + 282429536481 z. -/
def route1104 : Chain :=
  ⟨⟨71209198579474, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71209198579474 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 7545817 (mod 8388608): B = 71211265322770 (mod 79164837199872), clock 43, endpoint 9409417283 + 10460353203 z. -/
def route1105 : Chain :=
  ⟨⟨71211265322770, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71211265322770 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 7546084 (mod 8388608): B = 71213785050898 (mod 79164837199872), clock 43, endpoint 762189768125 + 847288609443 z. -/
def route1106 : Chain :=
  ⟨⟨71213785050898, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71213785050898 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 7546095 (mod 8388608): B = 71213888859922 (mod 79164837199872), clock 43, endpoint 28229291822 + 31381059609 z. -/
def route1107 : Chain :=
  ⟨⟨71213888859922, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71213888859922 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 7546218 (mod 8388608): B = 71215049633554 (mod 79164837199872), clock 43, endpoint 28229751956 + 31381059609 z. -/
def route1108 : Chain :=
  ⟨⟨71215049633554, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71215049633554 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 7546295 (mod 8388608): B = 71215776296722 (mod 79164837199872), clock 43, endpoint 254070360038 + 282429536481 z. -/
def route1109 : Chain :=
  ⟨⟨71215776296722, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71215776296722 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 7546442 (mod 8388608): B = 71217163562770 (mod 79164837199872), clock 43, endpoint 28230589919 + 31381059609 z. -/
def route1110 : Chain :=
  ⟨⟨71217163562770, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71217163562770 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 7547224 (mod 8388608): B = 71224543440658 (mod 79164837199872), clock 43, endpoint 762304913453 + 847288609443 z. -/
def route1111 : Chain :=
  ⟨⟨71224543440658, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71224543440658 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 7547391 (mod 8388608): B = 71226119450386 (mod 79164837199872), clock 43, endpoint 762321781235 + 847288609443 z. -/
def route1112 : Chain :=
  ⟨⟨71226119450386, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71226119450386 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 7548023 (mod 8388608): B = 71232083750674 (mod 79164837199872), clock 43, endpoint 254128538729 + 282429536481 z. -/
def route1113 : Chain :=
  ⟨⟨71232083750674, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71232083750674 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 7548092 (mod 8388608): B = 71232734916370 (mod 79164837199872), clock 43, endpoint 2287177756526 + 2541865828329 z. -/
def route1114 : Chain :=
  ⟨⟨71232734916370, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71232734916370 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 7548511 (mod 8388608): B = 71236689096466 (mod 79164837199872), clock 43, endpoint 84714989609 + 94143178827 z. -/
def route1115 : Chain :=
  ⟨⟨71236689096466, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71236689096466 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 7548751 (mod 8388608): B = 71238954020626 (mod 79164837199872), clock 43, endpoint 84717683066 + 94143178827 z. -/
def route1116 : Chain :=
  ⟨⟨71238954020626, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71238954020626 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 7548775 (mod 8388608): B = 71239180513042 (mod 79164837199872), clock 43, endpoint 28239317471 + 31381059609 z. -/
def route1117 : Chain :=
  ⟨⟨71239180513042, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71239180513042 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 7549010 (mod 8388608): B = 71241398251282 (mod 79164837199872), clock 43, endpoint 254161769267 + 282429536481 z. -/
def route1118 : Chain :=
  ⟨⟨71241398251282, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71241398251282 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 7549714 (mod 8388608): B = 71248042028818 (mod 79164837199872), clock 43, endpoint 28242830189 + 31381059609 z. -/
def route1119 : Chain :=
  ⟨⟨71248042028818, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71248042028818 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 7550211 (mod 8388608): B = 71252732309266 (mod 79164837199872), clock 43, endpoint 762606614414 + 847288609443 z. -/
def route1120 : Chain :=
  ⟨⟨71252732309266, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71252732309266 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 7550419 (mod 8388608): B = 71254695243538 (mod 79164837199872), clock 43, endpoint 762627623384 + 847288609443 z. -/
def route1121 : Chain :=
  ⟨⟨71254695243538, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71254695243538 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 7550976 (mod 8388608): B = 71259951755026 (mod 79164837199872), clock 43, endpoint 762683882987 + 847288609443 z. -/
def route1122 : Chain :=
  ⟨⟨71259951755026, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71259951755026 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 7551841 (mod 8388608): B = 71268114919186 (mod 79164837199872), clock 43, endpoint 254257084010 + 282429536481 z. -/
def route1123 : Chain :=
  ⟨⟨71268114919186, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71268114919186 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 7552496 (mod 8388608): B = 71274296274706 (mod 79164837199872), clock 43, endpoint 762837410090 + 847288609443 z. -/
def route1124 : Chain :=
  ⟨⟨71274296274706, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71274296274706 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 7553268 (mod 8388608): B = 71281581780754 (mod 79164837199872), clock 43, endpoint 254305128566 + 282429536481 z. -/
def route1125 : Chain :=
  ⟨⟨71281581780754, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71281581780754 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 7553276 (mod 8388608): B = 71281657278226 (mod 79164837199872), clock 43, endpoint 84768465971 + 94143178827 z. -/
def route1126 : Chain :=
  ⟨⟨71281657278226, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71281657278226 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 7553431 (mod 8388608): B = 71283120041746 (mod 79164837199872), clock 43, endpoint 254310616487 + 282429536481 z. -/
def route1127 : Chain :=
  ⟨⟨71283120041746, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71283120041746 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 7553513 (mod 8388608): B = 71283893890834 (mod 79164837199872), clock 43, endpoint 9419013974 + 10460353203 z. -/
def route1128 : Chain :=
  ⟨⟨71283893890834, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71283893890834 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 7553604 (mod 8388608): B = 71284752674578 (mod 79164837199872), clock 43, endpoint 2288847969803 + 2541865828329 z. -/
def route1129 : Chain :=
  ⟨⟨71284752674578, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71284752674578 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 7553799 (mod 8388608): B = 71286592925458 (mod 79164837199872), clock 43, endpoint 84774335465 + 94143178827 z. -/
def route1130 : Chain :=
  ⟨⟨71286592925458, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71286592925458 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 7553887 (mod 8388608): B = 71287423397650 (mod 79164837199872), clock 43, endpoint 254325969200 + 282429536481 z. -/
def route1131 : Chain :=
  ⟨⟨71287423397650, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71287423397650 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 7554269 (mod 8388608): B = 71291028401938 (mod 79164837199872), clock 43, endpoint 254338830461 + 282429536481 z. -/
def route1132 : Chain :=
  ⟨⟨71291028401938, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71291028401938 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 7554320 (mod 8388608): B = 71291509698322 (mod 79164837199872), clock 43, endpoint 84780182513 + 94143178827 z. -/
def route1133 : Chain :=
  ⟨⟨71291509698322, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71291509698322 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 7554705 (mod 8388608): B = 71295143014162 (mod 79164837199872), clock 43, endpoint 84784503269 + 94143178827 z. -/
def route1134 : Chain :=
  ⟨⟨71295143014162, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71295143014162 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 7554868 (mod 8388608): B = 71296681275154 (mod 79164837199872), clock 43, endpoint 763076993174 + 847288609443 z. -/
def route1135 : Chain :=
  ⟨⟨71296681275154, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71296681275154 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 7554890 (mod 8388608): B = 71296888893202 (mod 79164837199872), clock 43, endpoint 84786579476 + 94143178827 z. -/
def route1136 : Chain :=
  ⟨⟨71296888893202, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71296888893202 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 7554927 (mod 8388608): B = 71297238069010 (mod 79164837199872), clock 43, endpoint 84786994721 + 94143178827 z. -/
def route1137 : Chain :=
  ⟨⟨71297238069010, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71297238069010 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 7554928 (mod 8388608): B = 71297247506194 (mod 79164837199872), clock 43, endpoint 254361017819 + 282429536481 z. -/
def route1138 : Chain :=
  ⟨⟨71297247506194, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71297247506194 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 7554939 (mod 8388608): B = 71297351315218 (mod 79164837199872), clock 43, endpoint 254361388169 + 282429536481 z. -/
def route1139 : Chain :=
  ⟨⟨71297351315218, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71297351315218 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 7555060 (mod 8388608): B = 71298493214482 (mod 79164837199872), clock 43, endpoint 6867867474641 + 7625597484987 z. -/
def route1140 : Chain :=
  ⟨⟨71298493214482, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71298493214482 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 7555224 (mod 8388608): B = 71300040912658 (mod 79164837199872), clock 43, endpoint 763112950841 + 847288609443 z. -/
def route1141 : Chain :=
  ⟨⟨71300040912658, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71300040912658 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 7555728 (mod 8388608): B = 71304797253394 (mod 79164837199872), clock 43, endpoint 254387952398 + 282429536481 z. -/
def route1142 : Chain :=
  ⟨⟨71304797253394, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71304797253394 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 7555771 (mod 8388608): B = 71305203052306 (mod 79164837199872), clock 43, endpoint 28265488904 + 31381059609 z. -/
def route1143 : Chain :=
  ⟨⟨71305203052306, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71305203052306 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 7555873 (mod 8388608): B = 71306165645074 (mod 79164837199872), clock 43, endpoint 763178502872 + 847288609443 z. -/
def route1144 : Chain :=
  ⟨⟨71306165645074, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71306165645074 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 7556035 (mod 8388608): B = 71307694468882 (mod 79164837199872), clock 43, endpoint 763194865628 + 847288609443 z. -/
def route1145 : Chain :=
  ⟨⟨71307694468882, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71307694468882 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 7556169 (mod 8388608): B = 71308959051538 (mod 79164837199872), clock 43, endpoint 84800933363 + 94143178827 z. -/
def route1146 : Chain :=
  ⟨⟨71308959051538, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71308959051538 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 7556191 (mod 8388608): B = 71309166669586 (mod 79164837199872), clock 43, endpoint 28267060088 + 31381059609 z. -/
def route1147 : Chain :=
  ⟨⟨71309166669586, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71309166669586 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 7556377 (mod 8388608): B = 71310921985810 (mod 79164837199872), clock 43, endpoint 9422585300 + 10460353203 z. -/
def route1148 : Chain :=
  ⟨⟨71310921985810, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71310921985810 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 7556471 (mod 8388608): B = 71311809081106 (mod 79164837199872), clock 43, endpoint 254412967889 + 282429536481 z. -/
def route1149 : Chain :=
  ⟨⟨71311809081106, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71311809081106 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 7556969 (mod 8388608): B = 71316508798738 (mod 79164837199872), clock 43, endpoint 9423323507 + 10460353203 z. -/
def route1150 : Chain :=
  ⟨⟨71316508798738, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71316508798738 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 7557167 (mod 8388608): B = 71318377361170 (mod 79164837199872), clock 43, endpoint 3141190136 + 3486784401 z. -/
def route1151 : Chain :=
  ⟨⟨71318377361170, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71318377361170 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 7557538 (mod 8388608): B = 71321878556434 (mod 79164837199872), clock 43, endpoint 2290040026958 + 2541865828329 z. -/
def route1152 : Chain :=
  ⟨⟨71321878556434, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71321878556434 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 7557794 (mod 8388608): B = 71324294475538 (mod 79164837199872), clock 43, endpoint 254457510950 + 282429536481 z. -/
def route1153 : Chain :=
  ⟨⟨71324294475538, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71324294475538 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 7557887 (mod 8388608): B = 71325172133650 (mod 79164837199872), clock 43, endpoint 254460642095 + 282429536481 z. -/
def route1154 : Chain :=
  ⟨⟨71325172133650, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71325172133650 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 7557922 (mod 8388608): B = 71325502435090 (mod 79164837199872), clock 43, endpoint 254461820483 + 282429536481 z. -/
def route1155 : Chain :=
  ⟨⟨71325502435090, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71325502435090 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 7558098 (mod 8388608): B = 71327163379474 (mod 79164837199872), clock 43, endpoint 254467746092 + 282429536481 z. -/
def route1156 : Chain :=
  ⟨⟨71327163379474, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71327163379474 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 7558200 (mod 8388608): B = 71328125972242 (mod 79164837199872), clock 43, endpoint 254471180249 + 282429536481 z. -/
def route1157 : Chain :=
  ⟨⟨71328125972242, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71328125972242 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 7558931 (mod 8388608): B = 71335024553746 (mod 79164837199872), clock 43, endpoint 254495791721 + 282429536481 z. -/
def route1158 : Chain :=
  ⟨⟨71335024553746, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71335024553746 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 7559360 (mod 8388608): B = 71339073105682 (mod 79164837199872), clock 43, endpoint 254510235389 + 282429536481 z. -/
def route1159 : Chain :=
  ⟨⟨71339073105682, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71339073105682 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 7559679 (mod 8388608): B = 71342083567378 (mod 79164837199872), clock 43, endpoint 763562926658 + 847288609443 z. -/
def route1160 : Chain :=
  ⟨⟨71342083567378, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71342083567378 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 7559696 (mod 8388608): B = 71342243999506 (mod 79164837199872), clock 43, endpoint 2290693931210 + 2541865828329 z. -/
def route1161 : Chain :=
  ⟨⟨71342243999506, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71342243999506 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 7559702 (mod 8388608): B = 71342300622610 (mod 79164837199872), clock 43, endpoint 763565249765 + 847288609443 z. -/
def route1162 : Chain :=
  ⟨⟨71342300622610, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71342300622610 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 7559890 (mod 8388608): B = 71344074813202 (mod 79164837199872), clock 43, endpoint 84842693183 + 94143178827 z. -/
def route1163 : Chain :=
  ⟨⟨71344074813202, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71344074813202 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 7559934 (mod 8388608): B = 71344490049298 (mod 79164837199872), clock 43, endpoint 763588682849 + 847288609443 z. -/
def route1164 : Chain :=
  ⟨⟨71344490049298, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71344490049298 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 7559949 (mod 8388608): B = 71344631607058 (mod 79164837199872), clock 43, endpoint 9427039481 + 10460353203 z. -/
def route1165 : Chain :=
  ⟨⟨71344631607058, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71344631607058 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 7560141 (mod 8388608): B = 71346443546386 (mod 79164837199872), clock 43, endpoint 84845510093 + 94143178827 z. -/
def route1166 : Chain :=
  ⟨⟨71346443546386, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71346443546386 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 7560413 (mod 8388608): B = 71349010460434 (mod 79164837199872), clock 43, endpoint 84848562677 + 94143178827 z. -/
def route1167 : Chain :=
  ⟨⟨71349010460434, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71349010460434 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 7560468 (mod 8388608): B = 71349529505554 (mod 79164837199872), clock 43, endpoint 2290927858031 + 2541865828329 z. -/
def route1168 : Chain :=
  ⟨⟨71349529505554, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71349529505554 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 7560603 (mod 8388608): B = 71350803525394 (mod 79164837199872), clock 43, endpoint 254552084993 + 282429536481 z. -/
def route1169 : Chain :=
  ⟨⟨71350803525394, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71350803525394 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 7561387 (mod 8388608): B = 71358202277650 (mod 79164837199872), clock 43, endpoint 84859493627 + 94143178827 z. -/
def route1170 : Chain :=
  ⟨⟨71358202277650, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71358202277650 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 7561481 (mod 8388608): B = 71359089372946 (mod 79164837199872), clock 43, endpoint 28286849522 + 31381059609 z. -/
def route1171 : Chain :=
  ⟨⟨71359089372946, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71359089372946 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 7561508 (mod 8388608): B = 71359344176914 (mod 79164837199872), clock 43, endpoint 763747664204 + 847288609443 z. -/
def route1172 : Chain :=
  ⟨⟨71359344176914, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71359344176914 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 7561968 (mod 8388608): B = 71363685281554 (mod 79164837199872), clock 43, endpoint 28288671347 + 31381059609 z. -/
def route1173 : Chain :=
  ⟨⟨71363685281554, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71363685281554 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 7562096 (mod 8388608): B = 71364893241106 (mod 79164837199872), clock 43, endpoint 763807054952 + 847288609443 z. -/
def route1174 : Chain :=
  ⟨⟨71364893241106, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71364893241106 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 7562395 (mod 8388608): B = 71367714959122 (mod 79164837199872), clock 43, endpoint 763837255352 + 847288609443 z. -/
def route1175 : Chain :=
  ⟨⟨71367714959122, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71367714959122 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 7562942 (mod 8388608): B = 71372877098770 (mod 79164837199872), clock 43, endpoint 28292314997 + 31381059609 z. -/
def route1176 : Chain :=
  ⟨⟨71372877098770, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71372877098770 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 7562955 (mod 8388608): B = 71372999782162 (mod 79164837199872), clock 43, endpoint 84877090886 + 94143178827 z. -/
def route1177 : Chain :=
  ⟨⟨71372999782162, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71372999782162 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 7562977 (mod 8388608): B = 71373207400210 (mod 79164837199872), clock 43, endpoint 28292445929 + 31381059609 z. -/
def route1178 : Chain :=
  ⟨⟨71373207400210, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71373207400210 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 7563404 (mod 8388608): B = 71377237077778 (mod 79164837199872), clock 43, endpoint 763939169066 + 847288609443 z. -/
def route1179 : Chain :=
  ⟨⟨71377237077778, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71377237077778 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 7563435 (mod 8388608): B = 71377529630482 (mod 79164837199872), clock 43, endpoint 28294159268 + 31381059609 z. -/
def route1180 : Chain :=
  ⟨⟨71377529630482, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71377529630482 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 7563792 (mod 8388608): B = 71380898705170 (mod 79164837199872), clock 43, endpoint 2291935076633 + 2541865828329 z. -/
def route1181 : Chain :=
  ⟨⟨71380898705170, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71380898705170 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 7564658 (mod 8388608): B = 71389071306514 (mod 79164837199872), clock 43, endpoint 764065828928 + 847288609443 z. -/
def route1182 : Chain :=
  ⟨⟨71389071306514, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71389071306514 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 7564731 (mod 8388608): B = 71389760220946 (mod 79164837199872), clock 43, endpoint 84897022475 + 94143178827 z. -/
def route1183 : Chain :=
  ⟨⟨71389760220946, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71389760220946 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 7564799 (mod 8388608): B = 71390401949458 (mod 79164837199872), clock 43, endpoint 84897785621 + 94143178827 z. -/
def route1184 : Chain :=
  ⟨⟨71390401949458, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71390401949458 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 7565060 (mod 8388608): B = 71392865054482 (mod 79164837199872), clock 43, endpoint 764106432803 + 847288609443 z. -/
def route1185 : Chain :=
  ⟨⟨71392865054482, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71392865054482 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 7565073 (mod 8388608): B = 71392987737874 (mod 79164837199872), clock 43, endpoint 254702581955 + 282429536481 z. -/
def route1186 : Chain :=
  ⟨⟨71392987737874, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71392987737874 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 7565075 (mod 8388608): B = 71393006612242 (mod 79164837199872), clock 43, endpoint 764107947875 + 847288609443 z. -/
def route1187 : Chain :=
  ⟨⟨71393006612242, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71393006612242 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 7565112 (mod 8388608): B = 71393355788050 (mod 79164837199872), clock 43, endpoint 84901298339 + 94143178827 z. -/
def route1188 : Chain :=
  ⟨⟨71393355788050, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71393355788050 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 7565310 (mod 8388608): B = 71395224350482 (mod 79164837199872), clock 43, endpoint 28301173481 + 31381059609 z. -/
def route1189 : Chain :=
  ⟨⟨71395224350482, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71395224350482 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 7565452 (mod 8388608): B = 71396564430610 (mod 79164837199872), clock 43, endpoint 254715342212 + 282429536481 z. -/
def route1190 : Chain :=
  ⟨⟨71396564430610, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71396564430610 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 7565522 (mod 8388608): B = 71397225033490 (mod 79164837199872), clock 43, endpoint 254717698988 + 282429536481 z. -/
def route1191 : Chain :=
  ⟨⟨71397225033490, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71397225033490 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 7565808 (mod 8388608): B = 71399924068114 (mod 79164837199872), clock 43, endpoint 84909109367 + 94143178827 z. -/
def route1192 : Chain :=
  ⟨⟨71399924068114, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71399924068114 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 7565831 (mod 8388608): B = 71400141123346 (mod 79164837199872), clock 43, endpoint 9434374166 + 10460353203 z. -/
def route1193 : Chain :=
  ⟨⟨71400141123346, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71400141123346 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 7565847 (mod 8388608): B = 71400292118290 (mod 79164837199872), clock 43, endpoint 254728641161 + 282429536481 z. -/
def route1194 : Chain :=
  ⟨⟨71400292118290, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71400292118290 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 7565855 (mod 8388608): B = 71400367615762 (mod 79164837199872), clock 43, endpoint 84909636836 + 94143178827 z. -/
def route1195 : Chain :=
  ⟨⟨71400367615762, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71400367615762 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 7565878 (mod 8388608): B = 71400584670994 (mod 79164837199872), clock 43, endpoint 84909894959 + 94143178827 z. -/
def route1196 : Chain :=
  ⟨⟨71400584670994, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71400584670994 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 7566334 (mod 8388608): B = 71404888026898 (mod 79164837199872), clock 43, endpoint 254745037586 + 282429536481 z. -/
def route1197 : Chain :=
  ⟨⟨71404888026898, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71404888026898 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 7566972 (mod 8388608): B = 71410908950290 (mod 79164837199872), clock 43, endpoint 254766517913 + 282429536481 z. -/
def route1198 : Chain :=
  ⟨⟨71410908950290, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71410908950290 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 7567123 (mod 8388608): B = 71412333965074 (mod 79164837199872), clock 43, endpoint 254771601815 + 282429536481 z. -/
def route1199 : Chain :=
  ⟨⟨71412333965074, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71412333965074 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 7567216 (mod 8388608): B = 71413211623186 (mod 79164837199872), clock 43, endpoint 254774732960 + 282429536481 z. -/
def route1200 : Chain :=
  ⟨⟨71413211623186, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71413211623186 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 7567287 (mod 8388608): B = 71413881663250 (mod 79164837199872), clock 43, endpoint 254777123405 + 282429536481 z. -/
def route1201 : Chain :=
  ⟨⟨71413881663250, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71413881663250 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 7567808 (mod 8388608): B = 71418798436114 (mod 79164837199872), clock 43, endpoint 254794664549 + 282429536481 z. -/
def route1202 : Chain :=
  ⟨⟨71418798436114, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71418798436114 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 7567913 (mod 8388608): B = 71419789340434 (mod 79164837199872), clock 43, endpoint 254798199713 + 282429536481 z. -/
def route1203 : Chain :=
  ⟨⟨71419789340434, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71419789340434 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 7567961 (mod 8388608): B = 71420242325266 (mod 79164837199872), clock 43, endpoint 28311090644 + 31381059609 z. -/
def route1204 : Chain :=
  ⟨⟨71420242325266, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71420242325266 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 7568071 (mod 8388608): B = 71421280415506 (mod 79164837199872), clock 43, endpoint 84934506431 + 94143178827 z. -/
def route1205 : Chain :=
  ⟨⟨71421280415506, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71421280415506 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 7568153 (mod 8388608): B = 71422054264594 (mod 79164837199872), clock 43, endpoint 84935426696 + 94143178827 z. -/
def route1206 : Chain :=
  ⟨⟨71422054264594, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71422054264594 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 7568391 (mod 8388608): B = 71424300314386 (mod 79164837199872), clock 43, endpoint 84938097710 + 94143178827 z. -/
def route1207 : Chain :=
  ⟨⟨71424300314386, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71424300314386 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 7568873 (mod 8388608): B = 71428849037074 (mod 79164837199872), clock 43, endpoint 84943507070 + 94143178827 z. -/
def route1208 : Chain :=
  ⟨⟨71428849037074, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71428849037074 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 7569079 (mod 8388608): B = 71430793096978 (mod 79164837199872), clock 43, endpoint 764512370588 + 847288609443 z. -/
def route1209 : Chain :=
  ⟨⟨71430793096978, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71430793096978 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 7569139 (mod 8388608): B = 71431359328018 (mod 79164837199872), clock 43, endpoint 28315497440 + 31381059609 z. -/
def route1210 : Chain :=
  ⟨⟨71431359328018, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71431359328018 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 7569614 (mod 8388608): B = 71435841990418 (mod 79164837199872), clock 43, endpoint 84951823121 + 94143178827 z. -/
def route1211 : Chain :=
  ⟨⟨71435841990418, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71435841990418 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 7569639 (mod 8388608): B = 71436077920018 (mod 79164837199872), clock 43, endpoint 84952103690 + 94143178827 z. -/
def route1212 : Chain :=
  ⟨⟨71436077920018, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71436077920018 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 7569742 (mod 8388608): B = 71437049949970 (mod 79164837199872), clock 43, endpoint 84953259632 + 94143178827 z. -/
def route1213 : Chain :=
  ⟨⟨71437049949970, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71437049949970 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 7570023 (mod 8388608): B = 71439701798674 (mod 79164837199872), clock 43, endpoint 28318804409 + 31381059609 z. -/
def route1214 : Chain :=
  ⟨⟨71439701798674, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71439701798674 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 7570454 (mod 8388608): B = 71443769224978 (mod 79164837199872), clock 43, endpoint 254883750671 + 282429536481 z. -/
def route1215 : Chain :=
  ⟨⟨71443769224978, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71443769224978 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 7571587 (mod 8388608): B = 71454461554450 (mod 79164837199872), clock 43, endpoint 84973965590 + 94143178827 z. -/
def route1216 : Chain :=
  ⟨⟨71454461554450, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71454461554450 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 7571900 (mod 8388608): B = 71457415393042 (mod 79164837199872), clock 43, endpoint 84977478308 + 94143178827 z. -/
def route1217 : Chain :=
  ⟨⟨71457415393042, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71457415393042 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 7572898 (mod 8388608): B = 71466833702674 (mod 79164837199872), clock 43, endpoint 28329559535 + 31381059609 z. -/
def route1218 : Chain :=
  ⟨⟨71466833702674, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71466833702674 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 7573154 (mod 8388608): B = 71469249621778 (mod 79164837199872), clock 43, endpoint 84991551626 + 94143178827 z. -/
def route1219 : Chain :=
  ⟨⟨71469249621778, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71469249621778 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 7573168 (mod 8388608): B = 71469381742354 (mod 79164837199872), clock 43, endpoint 2294776136081 + 2541865828329 z. -/
def route1220 : Chain :=
  ⟨⟨71469381742354, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71469381742354 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 7573344 (mod 8388608): B = 71471042686738 (mod 79164837199872), clock 43, endpoint 254981051840 + 282429536481 z. -/
def route1221 : Chain :=
  ⟨⟨71471042686738, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71471042686738 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 7573538 (mod 8388608): B = 71472873500434 (mod 79164837199872), clock 43, endpoint 84995861159 + 94143178827 z. -/
def route1222 : Chain :=
  ⟨⟨71472873500434, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71472873500434 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 7573692 (mod 8388608): B = 71474326826770 (mod 79164837199872), clock 43, endpoint 764978305142 + 847288609443 z. -/
def route1223 : Chain :=
  ⟨⟨71474326826770, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71474326826770 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 7574434 (mod 8388608): B = 71481329217298 (mod 79164837199872), clock 43, endpoint 255017750204 + 282429536481 z. -/
def route1224 : Chain :=
  ⟨⟨71481329217298, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71481329217298 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 7574458 (mod 8388608): B = 71481555709714 (mod 79164837199872), clock 43, endpoint 255018558242 + 282429536481 z. -/
def route1225 : Chain :=
  ⟨⟨71481555709714, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71481555709714 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 7574770 (mod 8388608): B = 71484500111122 (mod 79164837199872), clock 43, endpoint 2295261564545 + 2541865828329 z. -/
def route1226 : Chain :=
  ⟨⟨71484500111122, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71484500111122 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 7574930 (mod 8388608): B = 71486010060562 (mod 79164837199872), clock 43, endpoint 9445720358 + 10460353203 z. -/
def route1227 : Chain :=
  ⟨⟨71486010060562, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71486010060562 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 7575119 (mod 8388608): B = 71487793688338 (mod 79164837199872), clock 43, endpoint 255040812938 + 282429536481 z. -/
def route1228 : Chain :=
  ⟨⟨71487793688338, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71487793688338 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 7575266 (mod 8388608): B = 71489180954386 (mod 79164837199872), clock 43, endpoint 28338418019 + 31381059609 z. -/
def route1229 : Chain :=
  ⟨⟨71489180954386, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71489180954386 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 7575652 (mod 8388608): B = 71492823707410 (mod 79164837199872), clock 43, endpoint 255058758101 + 282429536481 z. -/
def route1230 : Chain :=
  ⟨⟨71492823707410, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71492823707410 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 7575730 (mod 8388608): B = 71493559807762 (mod 79164837199872), clock 43, endpoint 85020461408 + 94143178827 z. -/
def route1231 : Chain :=
  ⟨⟨71493559807762, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71493559807762 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 7575768 (mod 8388608): B = 71493918420754 (mod 79164837199872), clock 43, endpoint 255062663615 + 282429536481 z. -/
def route1232 : Chain :=
  ⟨⟨71493918420754, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71493918420754 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 7576128 (mod 8388608): B = 71497315806994 (mod 79164837199872), clock 43, endpoint 255074784176 + 282429536481 z. -/
def route1233 : Chain :=
  ⟨⟨71497315806994, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71497315806994 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 7576129 (mod 8388608): B = 71497325244178 (mod 79164837199872), clock 43, endpoint 255074817845 + 282429536481 z. -/
def route1234 : Chain :=
  ⟨⟨71497325244178, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71497325244178 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 7577195 (mod 8388608): B = 71507385282322 (mod 79164837199872), clock 43, endpoint 85036902725 + 94143178827 z. -/
def route1235 : Chain :=
  ⟨⟨71507385282322, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71507385282322 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 7577313 (mod 8388608): B = 71508498870034 (mod 79164837199872), clock 43, endpoint 255114681023 + 282429536481 z. -/
def route1236 : Chain :=
  ⟨⟨71508498870034, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71508498870034 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 7577323 (mod 8388608): B = 71508593241874 (mod 79164837199872), clock 43, endpoint 255115017704 + 282429536481 z. -/
def route1237 : Chain :=
  ⟨⟨71508593241874, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71508593241874 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 7578147 (mod 8388608): B = 71516369481490 (mod 79164837199872), clock 43, endpoint 255142760321 + 282429536481 z. -/
def route1238 : Chain :=
  ⟨⟨71516369481490, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71516369481490 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 7578191 (mod 8388608): B = 71516784717586 (mod 79164837199872), clock 43, endpoint 28349360192 + 31381059609 z. -/
def route1239 : Chain :=
  ⟨⟨71516784717586, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71516784717586 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 7578446 (mod 8388608): B = 71519191199506 (mod 79164837199872), clock 43, endpoint 85050942374 + 94143178827 z. -/
def route1240 : Chain :=
  ⟨⟨71519191199506, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71519191199506 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 7578551 (mod 8388608): B = 71520182103826 (mod 79164837199872), clock 43, endpoint 85052120762 + 94143178827 z. -/
def route1241 : Chain :=
  ⟨⟨71520182103826, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71520182103826 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 7578879 (mod 8388608): B = 71523277500178 (mod 79164837199872), clock 43, endpoint 255167405462 + 282429536481 z. -/
def route1242 : Chain :=
  ⟨⟨71523277500178, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71523277500178 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 7579229 (mod 8388608): B = 71526580514578 (mod 79164837199872), clock 43, endpoint 255179189342 + 282429536481 z. -/
def route1243 : Chain :=
  ⟨⟨71526580514578, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71526580514578 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 7579343 (mod 8388608): B = 71527656353554 (mod 79164837199872), clock 43, endpoint 28353669725 + 31381059609 z. -/
def route1244 : Chain :=
  ⟨⟨71527656353554, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71527656353554 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 7580349 (mod 8388608): B = 71537150160658 (mod 79164837199872), clock 43, endpoint 28357433084 + 31381059609 z. -/
def route1245 : Chain :=
  ⟨⟨71537150160658, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71537150160658 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 7580956 (mod 8388608): B = 71542878531346 (mod 79164837199872), clock 43, endpoint 765712003088 + 847288609443 z. -/
def route1246 : Chain :=
  ⟨⟨71542878531346, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71542878531346 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 7581024 (mod 8388608): B = 71543520259858 (mod 79164837199872), clock 43, endpoint 85079874602 + 94143178827 z. -/
def route1247 : Chain :=
  ⟨⟨71543520259858, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71543520259858 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 7581334 (mod 8388608): B = 71546445786898 (mod 79164837199872), clock 43, endpoint 85083353651 + 94143178827 z. -/
def route1248 : Chain :=
  ⟨⟨71546445786898, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71546445786898 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 7581439 (mod 8388608): B = 71547436691218 (mod 79164837199872), clock 43, endpoint 85084532039 + 94143178827 z. -/
def route1249 : Chain :=
  ⟨⟨71547436691218, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71547436691218 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 7581488 (mod 8388608): B = 71547899113234 (mod 79164837199872), clock 43, endpoint 2297297212724 + 2541865828329 z. -/
def route1250 : Chain :=
  ⟨⟨71547899113234, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71547899113234 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 7581501 (mod 8388608): B = 71548021796626 (mod 79164837199872), clock 43, endpoint 28361742617 + 31381059609 z. -/
def route1251 : Chain :=
  ⟨⟨71548021796626, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71548021796626 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 7581744 (mod 8388608): B = 71550315032338 (mod 79164837199872), clock 43, endpoint 6892124352932 + 7625597484987 z. -/
def route1252 : Chain :=
  ⟨⟨71550315032338, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71550315032338 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 7582550 (mod 8388608): B = 71557921402642 (mod 79164837199872), clock 43, endpoint 765873004538 + 847288609443 z. -/
def route1253 : Chain :=
  ⟨⟨71557921402642, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71557921402642 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 7582587 (mod 8388608): B = 71558270578450 (mod 79164837199872), clock 43, endpoint 85097415746 + 94143178827 z. -/
def route1254 : Chain :=
  ⟨⟨71558270578450, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71558270578450 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 7582662 (mod 8388608): B = 71558978367250 (mod 79164837199872), clock 43, endpoint 765884317061 + 847288609443 z. -/
def route1255 : Chain :=
  ⟨⟨71558978367250, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71558978367250 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 7582742 (mod 8388608): B = 71559733341970 (mod 79164837199872), clock 43, endpoint 255297465812 + 282429536481 z. -/
def route1256 : Chain :=
  ⟨⟨71559733341970, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71559733341970 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 7582781 (mod 8388608): B = 71560101392146 (mod 79164837199872), clock 43, endpoint 255298778876 + 282429536481 z. -/
def route1257 : Chain :=
  ⟨⟨71560101392146, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71560101392146 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 7583586 (mod 8388608): B = 71567698325266 (mod 79164837199872), clock 43, endpoint 28369542422 + 31381059609 z. -/
def route1258 : Chain :=
  ⟨⟨71567698325266, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71567698325266 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 7583591 (mod 8388608): B = 71567745511186 (mod 79164837199872), clock 43, endpoint 9456520376 + 10460353203 z. -/
def route1259 : Chain :=
  ⟨⟨71567745511186, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71567745511186 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 7583879 (mod 8388608): B = 71570463420178 (mod 79164837199872), clock 43, endpoint 85111915529 + 94143178827 z. -/
def route1260 : Chain :=
  ⟨⟨71570463420178, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71570463420178 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 7583937 (mod 8388608): B = 71571010776850 (mod 79164837199872), clock 43, endpoint 255337699340 + 282429536481 z. -/
def route1261 : Chain :=
  ⟨⟨71571010776850, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71571010776850 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 7584448 (mod 8388608): B = 71575833177874 (mod 79164837199872), clock 43, endpoint 255354903803 + 282429536481 z. -/
def route1262 : Chain :=
  ⟨⟨71575833177874, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71575833177874 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 7584573 (mod 8388608): B = 71577012825874 (mod 79164837199872), clock 43, endpoint 85119704111 + 94143178827 z. -/
def route1263 : Chain :=
  ⟨⟨71577012825874, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71577012825874 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 7585645 (mod 8388608): B = 71587129487122 (mod 79164837199872), clock 43, endpoint 28377244964 + 31381059609 z. -/
def route1264 : Chain :=
  ⟨⟨71587129487122, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71587129487122 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 7585736 (mod 8388608): B = 71587988270866 (mod 79164837199872), clock 43, endpoint 255398268476 + 282429536481 z. -/
def route1265 : Chain :=
  ⟨⟨71587988270866, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71587988270866 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 7585757 (mod 8388608): B = 71588186451730 (mod 79164837199872), clock 43, endpoint 85132991837 + 94143178827 z. -/
def route1266 : Chain :=
  ⟨⟨71588186451730, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71588186451730 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 7585892 (mod 8388608): B = 71589460471570 (mod 79164837199872), clock 43, endpoint 766210562156 + 847288609443 z. -/
def route1267 : Chain :=
  ⟨⟨71589460471570, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71589460471570 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 7585915 (mod 8388608): B = 71589677526802 (mod 79164837199872), clock 43, endpoint 766212885263 + 847288609443 z. -/
def route1268 : Chain :=
  ⟨⟨71589677526802, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71589677526802 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 7586231 (mod 8388608): B = 71592659676946 (mod 79164837199872), clock 43, endpoint 28379437139 + 31381059609 z. -/
def route1269 : Chain :=
  ⟨⟨71592659676946, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71592659676946 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 7586339 (mod 8388608): B = 71593678892818 (mod 79164837199872), clock 43, endpoint 255418570415 + 282429536481 z. -/
def route1270 : Chain :=
  ⟨⟨71593678892818, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71593678892818 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 7586414 (mod 8388608): B = 71594386681618 (mod 79164837199872), clock 43, endpoint 766263286595 + 847288609443 z. -/
def route1271 : Chain :=
  ⟨⟨71594386681618, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71594386681618 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 7586644 (mod 8388608): B = 71596557233938 (mod 79164837199872), clock 43, endpoint 2298859553006 + 2541865828329 z. -/
def route1272 : Chain :=
  ⟨⟨71596557233938, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71596557233938 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 7586791 (mod 8388608): B = 71597944499986 (mod 79164837199872), clock 43, endpoint 28381532051 + 31381059609 z. -/
def route1273 : Chain :=
  ⟨⟨71597944499986, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71597944499986 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 7586823 (mod 8388608): B = 71598246489874 (mod 79164837199872), clock 43, endpoint 28381651760 + 31381059609 z. -/
def route1274 : Chain :=
  ⟨⟨71598246489874, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71598246489874 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 7586829 (mod 8388608): B = 71598303112978 (mod 79164837199872), clock 43, endpoint 28381674206 + 31381059609 z. -/
def route1275 : Chain :=
  ⟨⟨71598303112978, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71598303112978 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 7587024 (mod 8388608): B = 71600143363858 (mod 79164837199872), clock 43, endpoint 255441633149 + 282429536481 z. -/
def route1276 : Chain :=
  ⟨⟨71600143363858, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71600143363858 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 7587033 (mod 8388608): B = 71600228298514 (mod 79164837199872), clock 43, endpoint 28382437352 + 31381059609 z. -/
def route1277 : Chain :=
  ⟨⟨71600228298514, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71600228298514 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 7587428 (mod 8388608): B = 71603955986194 (mod 79164837199872), clock 43, endpoint 85151745038 + 94143178827 z. -/
def route1278 : Chain :=
  ⟨⟨71603955986194, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71603955986194 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 7587698 (mod 8388608): B = 71606504025874 (mod 79164837199872), clock 43, endpoint 28384925060 + 31381059609 z. -/
def route1279 : Chain :=
  ⟨⟨71606504025874, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71606504025874 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 7587760 (mod 8388608): B = 71607089131282 (mod 79164837199872), clock 43, endpoint 766399238885 + 847288609443 z. -/
def route1280 : Chain :=
  ⟨⟨71607089131282, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71607089131282 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 7587806 (mod 8388608): B = 71607523241746 (mod 79164837199872), clock 43, endpoint 6897634965893 + 7625597484987 z. -/
def route1281 : Chain :=
  ⟨⟨71607523241746, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71607523241746 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 7587859 (mod 8388608): B = 71608023412498 (mod 79164837199872), clock 43, endpoint 255469746116 + 282429536481 z. -/
def route1282 : Chain :=
  ⟨⟨71608023412498, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71608023412498 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 7588323 (mod 8388608): B = 71612402265874 (mod 79164837199872), clock 43, endpoint 255485368172 + 282429536481 z. -/
def route1283 : Chain :=
  ⟨⟨71612402265874, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71612402265874 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 7589124 (mod 8388608): B = 71619961450258 (mod 79164837199872), clock 43, endpoint 255512336420 + 282429536481 z. -/
def route1284 : Chain :=
  ⟨⟨71619961450258, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71619961450258 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 7589159 (mod 8388608): B = 71620291751698 (mod 79164837199872), clock 43, endpoint 28390390535 + 31381059609 z. -/
def route1285 : Chain :=
  ⟨⟨71620291751698, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71620291751698 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 7589654 (mod 8388608): B = 71624963157778 (mod 79164837199872), clock 43, endpoint 85176726860 + 94143178827 z. -/
def route1286 : Chain :=
  ⟨⟨71624963157778, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71624963157778 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 7589728 (mod 8388608): B = 71625661509394 (mod 79164837199872), clock 43, endpoint 255532672028 + 282429536481 z. -/
def route1287 : Chain :=
  ⟨⟨71625661509394, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71625661509394 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 7589820 (mod 8388608): B = 71626529730322 (mod 79164837199872), clock 43, endpoint 255535769504 + 282429536481 z. -/
def route1288 : Chain :=
  ⟨⟨71626529730322, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71626529730322 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 7589993 (mod 8388608): B = 71628162363154 (mod 79164837199872), clock 43, endpoint 28393510457 + 31381059609 z. -/
def route1289 : Chain :=
  ⟨⟨71628162363154, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71628162363154 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 7590089 (mod 8388608): B = 71629068332818 (mod 79164837199872), clock 43, endpoint 255544826258 + 282429536481 z. -/
def route1290 : Chain :=
  ⟨⟨71629068332818, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71629068332818 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 7590212 (mod 8388608): B = 71630229106450 (mod 79164837199872), clock 43, endpoint 766646902343 + 847288609443 z. -/
def route1291 : Chain :=
  ⟨⟨71630229106450, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71630229106450 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 7590665 (mod 8388608): B = 71634504150802 (mod 79164837199872), clock 43, endpoint 85188073052 + 94143178827 z. -/
def route1292 : Chain :=
  ⟨⟨71634504150802, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71634504150802 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 7590770 (mod 8388608): B = 71635495055122 (mod 79164837199872), clock 43, endpoint 85189251440 + 94143178827 z. -/
def route1293 : Chain :=
  ⟨⟨71635495055122, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71635495055122 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 7590934 (mod 8388608): B = 71637042753298 (mod 79164837199872), clock 43, endpoint 255573275906 + 282429536481 z. -/
def route1294 : Chain :=
  ⟨⟨71637042753298, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71637042753298 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 7591069 (mod 8388608): B = 71638316773138 (mod 79164837199872), clock 43, endpoint 255577821122 + 282429536481 z. -/
def route1295 : Chain :=
  ⟨⟨71638316773138, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71638316773138 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 7591082 (mod 8388608): B = 71638439456530 (mod 79164837199872), clock 43, endpoint 85192752935 + 94143178827 z. -/
def route1296 : Chain :=
  ⟨⟨71638439456530, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71638439456530 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 7591257 (mod 8388608): B = 71640090963730 (mod 79164837199872), clock 43, endpoint 85194716915 + 94143178827 z. -/
def route1297 : Chain :=
  ⟨⟨71640090963730, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71640090963730 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 7591371 (mod 8388608): B = 71641166802706 (mod 79164837199872), clock 43, endpoint 85195996307 + 94143178827 z. -/
def route1298 : Chain :=
  ⟨⟨71641166802706, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71641166802706 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 7592218 (mod 8388608): B = 71649160097554 (mod 79164837199872), clock 43, endpoint 28401833990 + 31381059609 z. -/
def route1299 : Chain :=
  ⟨⟨71649160097554, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71649160097554 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 7592222 (mod 8388608): B = 71649197846290 (mod 79164837199872), clock 43, endpoint 255616640579 + 282429536481 z. -/
def route1300 : Chain :=
  ⟨⟨71649197846290, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71649197846290 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 7592318 (mod 8388608): B = 71650103815954 (mod 79164837199872), clock 43, endpoint 2300578854554 + 2541865828329 z. -/
def route1301 : Chain :=
  ⟨⟨71650103815954, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71650103815954 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 7592474 (mod 8388608): B = 71651576016658 (mod 79164837199872), clock 43, endpoint 85208374991 + 94143178827 z. -/
def route1302 : Chain :=
  ⟨⟨71651576016658, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71651576016658 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 7592893 (mod 8388608): B = 71655530196754 (mod 79164837199872), clock 43, endpoint 85213077320 + 94143178827 z. -/
def route1303 : Chain :=
  ⟨⟨71655530196754, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71655530196754 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 7593263 (mod 8388608): B = 71659021954834 (mod 79164837199872), clock 43, endpoint 28405743248 + 31381059609 z. -/
def route1304 : Chain :=
  ⟨⟨71659021954834, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71659021954834 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 7593383 (mod 8388608): B = 71660154416914 (mod 79164837199872), clock 43, endpoint 255655729388 + 282429536481 z. -/
def route1305 : Chain :=
  ⟨⟨71660154416914, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71660154416914 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 7593889 (mod 8388608): B = 71664929632018 (mod 79164837199872), clock 43, endpoint 28408085057 + 31381059609 z. -/
def route1306 : Chain :=
  ⟨⟨71664929632018, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71664929632018 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 7593905 (mod 8388608): B = 71665080626962 (mod 79164837199872), clock 43, endpoint 85224434735 + 94143178827 z. -/
def route1307 : Chain :=
  ⟨⟨71665080626962, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71665080626962 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 7594040 (mod 8388608): B = 71666354646802 (mod 79164837199872), clock 43, endpoint 85225949804 + 94143178827 z. -/
def route1308 : Chain :=
  ⟨⟨71666354646802, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71666354646802 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 7594580 (mod 8388608): B = 71671450726162 (mod 79164837199872), clock 43, endpoint 767088090755 + 847288609443 z. -/
def route1309 : Chain :=
  ⟨⟨71671450726162, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71671450726162 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 7595086 (mod 8388608): B = 71676225941266 (mod 79164837199872), clock 43, endpoint 85237688792 + 94143178827 z. -/
def route1310 : Chain :=
  ⟨⟨71676225941266, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71676225941266 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 7595191 (mod 8388608): B = 71677216845586 (mod 79164837199872), clock 43, endpoint 85238867180 + 94143178827 z. -/
def route1311 : Chain :=
  ⟨⟨71677216845586, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71677216845586 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 7595216 (mod 8388608): B = 71677452775186 (mod 79164837199872), clock 43, endpoint 255717443243 + 282429536481 z. -/
def route1312 : Chain :=
  ⟨⟨71677452775186, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71677452775186 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 7595665 (mod 8388608): B = 71681690070802 (mod 79164837199872), clock 43, endpoint 28414728920 + 31381059609 z. -/
def route1313 : Chain :=
  ⟨⟨71681690070802, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71681690070802 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 7595912 (mod 8388608): B = 71684021055250 (mod 79164837199872), clock 43, endpoint 255740876327 + 282429536481 z. -/
def route1314 : Chain :=
  ⟨⟨71684021055250, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71684021055250 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 7595920 (mod 8388608): B = 71684096552722 (mod 79164837199872), clock 43, endpoint 85247048558 + 94143178827 z. -/
def route1315 : Chain :=
  ⟨⟨71684096552722, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71684096552722 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 7595987 (mod 8388608): B = 71684728844050 (mod 79164837199872), clock 43, endpoint 6905071838981 + 7625597484987 z. -/
def route1316 : Chain :=
  ⟨⟨71684728844050, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71684728844050 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 7596480 (mod 8388608): B = 71689381375762 (mod 79164837199872), clock 43, endpoint 2301839998904 + 2541865828329 z. -/
def route1317 : Chain :=
  ⟨⟨71689381375762, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71689381375762 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 7596632 (mod 8388608): B = 71690815827730 (mod 79164837199872), clock 43, endpoint 255765117449 + 282429536481 z. -/
def route1318 : Chain :=
  ⟨⟨71690815827730, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71690815827730 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 7596849 (mod 8388608): B = 71692863696658 (mod 79164837199872), clock 43, endpoint 28419158162 + 31381059609 z. -/
def route1319 : Chain :=
  ⟨⟨71692863696658, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71692863696658 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 7597225 (mod 8388608): B = 71696412077842 (mod 79164837199872), clock 43, endpoint 255785082707 + 282429536481 z. -/
def route1320 : Chain :=
  ⟨⟨71696412077842, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71696412077842 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 7597503 (mod 8388608): B = 71699035614994 (mod 79164837199872), clock 43, endpoint 255794442473 + 282429536481 z. -/
def route1321 : Chain :=
  ⟨⟨71699035614994, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71699035614994 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 7598064 (mod 8388608): B = 71704329875218 (mod 79164837199872), clock 43, endpoint 767439991037 + 847288609443 z. -/
def route1322 : Chain :=
  ⟨⟨71704329875218, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71704329875218 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 7598094 (mod 8388608): B = 71704612990738 (mod 79164837199872), clock 43, endpoint 255814340393 + 282429536481 z. -/
def route1323 : Chain :=
  ⟨⟨71704612990738, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71704612990738 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 7598303 (mod 8388608): B = 71706585362194 (mod 79164837199872), clock 43, endpoint 255821377052 + 282429536481 z. -/
def route1324 : Chain :=
  ⟨⟨71706585362194, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71706585362194 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 7599123 (mod 8388608): B = 71714323853074 (mod 79164837199872), clock 43, endpoint 85282994999 + 94143178827 z. -/
def route1325 : Chain :=
  ⟨⟨71714323853074, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71714323853074 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 7599382 (mod 8388608): B = 71716768083730 (mod 79164837199872), clock 43, endpoint 255857705066 + 282429536481 z. -/
def route1326 : Chain :=
  ⟨⟨71716768083730, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71716768083730 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 7599507 (mod 8388608): B = 71717947731730 (mod 79164837199872), clock 43, endpoint 85287304532 + 94143178827 z. -/
def route1327 : Chain :=
  ⟨⟨71717947731730, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71717947731730 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 7599645 (mod 8388608): B = 71719250063122 (mod 79164837199872), clock 43, endpoint 85288853270 + 94143178827 z. -/
def route1328 : Chain :=
  ⟨⟨71719250063122, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71719250063122 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 7600403 (mod 8388608): B = 71726403448594 (mod 79164837199872), clock 43, endpoint 255892080323 + 282429536481 z. -/
def route1329 : Chain :=
  ⟨⟨71726403448594, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71726403448594 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 7600496 (mod 8388608): B = 71727281106706 (mod 79164837199872), clock 43, endpoint 255895211468 + 282429536481 z. -/
def route1330 : Chain :=
  ⟨⟨71727281106706, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71727281106706 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 7600531 (mod 8388608): B = 71727611408146 (mod 79164837199872), clock 43, endpoint 255896389856 + 282429536481 z. -/
def route1331 : Chain :=
  ⟨⟨71727611408146, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71727611408146 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 7600587 (mod 8388608): B = 71728139890450 (mod 79164837199872), clock 43, endpoint 9477713900 + 10460353203 z. -/
def route1332 : Chain :=
  ⟨⟨71728139890450, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71728139890450 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 7600608 (mod 8388608): B = 71728338071314 (mod 79164837199872), clock 43, endpoint 28433220257 + 31381059609 z. -/
def route1333 : Chain :=
  ⟨⟨71728338071314, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71728338071314 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 7601907 (mod 8388608): B = 71740596973330 (mod 79164837199872), clock 43, endpoint 767828152001 + 847288609443 z. -/
def route1334 : Chain :=
  ⟨⟨71740596973330, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71740596973330 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 7602462 (mod 8388608): B = 71745834610450 (mod 79164837199872), clock 43, endpoint 767884209590 + 847288609443 z. -/
def route1335 : Chain :=
  ⟨⟨71745834610450, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71745834610450 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 7602465 (mod 8388608): B = 71745862922002 (mod 79164837199872), clock 43, endpoint 85320501401 + 94143178827 z. -/
def route1336 : Chain :=
  ⟨⟨71745862922002, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71745862922002 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 7602520 (mod 8388608): B = 71746381967122 (mod 79164837199872), clock 43, endpoint 767890067861 + 847288609443 z. -/
def route1337 : Chain :=
  ⟨⟨71746381967122, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71746381967122 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 7602553 (mod 8388608): B = 71746693394194 (mod 79164837199872), clock 43, endpoint 255964467008 + 282429536481 z. -/
def route1338 : Chain :=
  ⟨⟨71746693394194, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71746693394194 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 7602654 (mod 8388608): B = 71747646549778 (mod 79164837199872), clock 43, endpoint 255967867496 + 282429536481 z. -/
def route1339 : Chain :=
  ⟨⟨71747646549778, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71747646549778 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 7602890 (mod 8388608): B = 71749873725202 (mod 79164837199872), clock 43, endpoint 85325271068 + 94143178827 z. -/
def route1340 : Chain :=
  ⟨⟨71749873725202, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71749873725202 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 7602944 (mod 8388608): B = 71750383333138 (mod 79164837199872), clock 43, endpoint 255977631281 + 282429536481 z. -/
def route1341 : Chain :=
  ⟨⟨71750383333138, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71750383333138 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 7603351 (mod 8388608): B = 71754224267026 (mod 79164837199872), clock 43, endpoint 255991334249 + 282429536481 z. -/
def route1342 : Chain :=
  ⟨⟨71754224267026, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71754224267026 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 7603882 (mod 8388608): B = 71759235411730 (mod 79164837199872), clock 43, endpoint 9481822670 + 10460353203 z. -/
def route1343 : Chain :=
  ⟨⟨71759235411730, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71759235411730 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 7604116 (mod 8388608): B = 71761443712786 (mod 79164837199872), clock 43, endpoint 256017090440 + 282429536481 z. -/
def route1344 : Chain :=
  ⟨⟨71761443712786, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71761443712786 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 7604156 (mod 8388608): B = 71761821200146 (mod 79164837199872), clock 43, endpoint 768055311506 + 847288609443 z. -/
def route1345 : Chain :=
  ⟨⟨71761821200146, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71761821200146 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 7604730 (mod 8388608): B = 71767238143762 (mod 79164837199872), clock 43, endpoint 85345920911 + 94143178827 z. -/
def route1346 : Chain :=
  ⟨⟨71767238143762, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71767238143762 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 7604905 (mod 8388608): B = 71768889650962 (mod 79164837199872), clock 43, endpoint 85347884891 + 94143178827 z. -/
def route1347 : Chain :=
  ⟨⟨71768889650962, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71768889650962 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 7605075 (mod 8388608): B = 71770493972242 (mod 79164837199872), clock 43, endpoint 85349792756 + 94143178827 z. -/
def route1348 : Chain :=
  ⟨⟨71770493972242, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71770493972242 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 7605079 (mod 8388608): B = 71770531720978 (mod 79164837199872), clock 43, endpoint 256049512940 + 282429536481 z. -/
def route1349 : Chain :=
  ⟨⟨71770531720978, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71770531720978 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 7605444 (mod 8388608): B = 71773976293138 (mod 79164837199872), clock 43, endpoint 768185405525 + 847288609443 z. -/
def route1350 : Chain :=
  ⟨⟨71773976293138, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71773976293138 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 7605556 (mod 8388608): B = 71775033257746 (mod 79164837199872), clock 43, endpoint 768196718048 + 847288609443 z. -/
def route1351 : Chain :=
  ⟨⟨71775033257746, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71775033257746 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 7605586 (mod 8388608): B = 71775316373266 (mod 79164837199872), clock 43, endpoint 28451842526 + 31381059609 z. -/
def route1352 : Chain :=
  ⟨⟨71775316373266, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71775316373266 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 7606178 (mod 8388608): B = 71780903186194 (mod 79164837199872), clock 43, endpoint 28454057147 + 31381059609 z. -/
def route1353 : Chain :=
  ⟨⟨71780903186194, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71780903186194 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 7606283 (mod 8388608): B = 71781894090514 (mod 79164837199872), clock 43, endpoint 28454449943 + 31381059609 z. -/
def route1354 : Chain :=
  ⟨⟨71781894090514, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71781894090514 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 7606286 (mod 8388608): B = 71781922402066 (mod 79164837199872), clock 43, endpoint 256090150487 + 282429536481 z. -/
def route1355 : Chain :=
  ⟨⟨71781922402066, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71781922402066 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 7606289 (mod 8388608): B = 71781950713618 (mod 79164837199872), clock 43, endpoint 28454472389 + 31381059609 z. -/
def route1356 : Chain :=
  ⟨⟨71781950713618, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71781950713618 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 7606329 (mod 8388608): B = 71782328200978 (mod 79164837199872), clock 43, endpoint 85363866074 + 94143178827 z. -/
def route1357 : Chain :=
  ⟨⟨71782328200978, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71782328200978 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 7606384 (mod 8388608): B = 71782847246098 (mod 79164837199872), clock 43, endpoint 768280349918 + 847288609443 z. -/
def route1358 : Chain :=
  ⟨⟨71782847246098, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71782847246098 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 7606493 (mod 8388608): B = 71783875899154 (mod 79164837199872), clock 43, endpoint 28455235535 + 31381059609 z. -/
def route1359 : Chain :=
  ⟨⟨71783875899154, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71783875899154 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 7607721 (mod 8388608): B = 71795464761106 (mod 79164837199872), clock 43, endpoint 28459829378 + 31381059609 z. -/
def route1360 : Chain :=
  ⟨⟨71795464761106, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71795464761106 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 7607773 (mod 8388608): B = 71795955494674 (mod 79164837199872), clock 43, endpoint 256140215138 + 282429536481 z. -/
def route1361 : Chain :=
  ⟨⟨71795955494674, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71795955494674 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 7607862 (mod 8388608): B = 71796795404050 (mod 79164837199872), clock 43, endpoint 85381070537 + 94143178827 z. -/
def route1362 : Chain :=
  ⟨⟨71796795404050, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71796795404050 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 7607897 (mod 8388608): B = 71797125705490 (mod 79164837199872), clock 43, endpoint 85381463333 + 94143178827 z. -/
def route1363 : Chain :=
  ⟨⟨71797125705490, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71797125705490 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 7607954 (mod 8388608): B = 71797663624978 (mod 79164837199872), clock 43, endpoint 28460701010 + 31381059609 z. -/
def route1364 : Chain :=
  ⟨⟨71797663624978, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71797663624978 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 7608259 (mod 8388608): B = 71800541966098 (mod 79164837199872), clock 43, endpoint 256156577894 + 282429536481 z. -/
def route1365 : Chain :=
  ⟨⟨71800541966098, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71800541966098 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 7608858 (mod 8388608): B = 71806194839314 (mod 79164837199872), clock 43, endpoint 28464082796 + 31381059609 z. -/
def route1366 : Chain :=
  ⟨⟨71806194839314, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71806194839314 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 7609810 (mod 8388608): B = 71815179038482 (mod 79164837199872), clock 43, endpoint 85402932437 + 94143178827 z. -/
def route1367 : Chain :=
  ⟨⟨71815179038482, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71815179038482 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 7609842 (mod 8388608): B = 71815481028370 (mod 79164837199872), clock 43, endpoint 6917666616704 + 7625597484987 z. -/
def route1368 : Chain :=
  ⟨⟨71815481028370, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71815481028370 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 7610863 (mod 8388608): B = 71825116393234 (mod 79164837199872), clock 43, endpoint 85414749986 + 94143178827 z. -/
def route1369 : Chain :=
  ⟨⟨71825116393234, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71825116393234 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 7610894 (mod 8388608): B = 71825408945938 (mod 79164837199872), clock 43, endpoint 768735880994 + 847288609443 z. -/
def route1370 : Chain :=
  ⟨⟨71825408945938, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71825408945938 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 7610927 (mod 8388608): B = 71825720373010 (mod 79164837199872), clock 43, endpoint 85415468240 + 94143178827 z. -/
def route1371 : Chain :=
  ⟨⟨71825720373010, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71825720373010 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 7611090 (mod 8388608): B = 71827258634002 (mod 79164837199872), clock 43, endpoint 256251892637 + 282429536481 z. -/
def route1372 : Chain :=
  ⟨⟨71827258634002, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71827258634002 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 7611098 (mod 8388608): B = 71827334131474 (mod 79164837199872), clock 43, endpoint 85417387328 + 94143178827 z. -/
def route1373 : Chain :=
  ⟨⟨71827334131474, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71827334131474 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 7611438 (mod 8388608): B = 71830542774034 (mod 79164837199872), clock 43, endpoint 256263609179 + 282429536481 z. -/
def route1374 : Chain :=
  ⟨⟨71830542774034, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71830542774034 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 7611690 (mod 8388608): B = 71832920944402 (mod 79164837199872), clock 43, endpoint 85424031191 + 94143178827 z. -/
def route1375 : Chain :=
  ⟨⟨71832920944402, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71832920944402 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 7611855 (mod 8388608): B = 71834478079762 (mod 79164837199872), clock 43, endpoint 9491764772 + 10460353203 z. -/
def route1376 : Chain :=
  ⟨⟨71834478079762, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71834478079762 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 7612066 (mod 8388608): B = 71836469325586 (mod 79164837199872), clock 43, endpoint 28476083648 + 31381059609 z. -/
def route1377 : Chain :=
  ⟨⟨71836469325586, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71836469325586 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 7612109 (mod 8388608): B = 71836875124498 (mod 79164837199872), clock 43, endpoint 85428733520 + 94143178827 z. -/
def route1378 : Chain :=
  ⟨⟨71836875124498, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71836875124498 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 7612171 (mod 8388608): B = 71837460229906 (mod 79164837199872), clock 43, endpoint 28476476444 + 31381059609 z. -/
def route1379 : Chain :=
  ⟨⟨71837460229906, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71837460229906 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 7612193 (mod 8388608): B = 71837667847954 (mod 79164837199872), clock 43, endpoint 256289028689 + 282429536481 z. -/
def route1380 : Chain :=
  ⟨⟨71837667847954, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71837667847954 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 7612386 (mod 8388608): B = 71839489224466 (mod 79164837199872), clock 43, endpoint 85431842219 + 94143178827 z. -/
def route1381 : Chain :=
  ⟨⟨71839489224466, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71839489224466 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 7613039 (mod 8388608): B = 71845651705618 (mod 79164837199872), clock 43, endpoint 9493241186 + 10460353203 z. -/
def route1382 : Chain :=
  ⟨⟨71845651705618, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71845651705618 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 7613117 (mod 8388608): B = 71846387805970 (mod 79164837199872), clock 43, endpoint 768960414389 + 847288609443 z. -/
def route1383 : Chain :=
  ⟨⟨71846387805970, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71846387805970 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 7613254 (mod 8388608): B = 71847680700178 (mod 79164837199872), clock 43, endpoint 768974252024 + 847288609443 z. -/
def route1384 : Chain :=
  ⟨⟨71847680700178, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71847680700178 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 7613609 (mod 8388608): B = 71851030900498 (mod 79164837199872), clock 43, endpoint 256336702895 + 282429536481 z. -/
def route1385 : Chain :=
  ⟨⟨71851030900498, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71851030900498 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 7613827 (mod 8388608): B = 71853088206610 (mod 79164837199872), clock 43, endpoint 769032127700 + 847288609443 z. -/
def route1386 : Chain :=
  ⟨⟨71853088206610, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71853088206610 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 7614059 (mod 8388608): B = 71855277633298 (mod 79164837199872), clock 43, endpoint 85450617866 + 94143178827 z. -/
def route1387 : Chain :=
  ⟨⟨71855277633298, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71855277633298 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 7614683 (mod 8388608): B = 71861166436114 (mod 79164837199872), clock 43, endpoint 85457620856 + 94143178827 z. -/
def route1388 : Chain :=
  ⟨⟨71861166436114, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71861166436114 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 7614754 (mod 8388608): B = 71861836476178 (mod 79164837199872), clock 43, endpoint 85458417671 + 94143178827 z. -/
def route1389 : Chain :=
  ⟨⟨71861836476178, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71861836476178 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 7614909 (mod 8388608): B = 71863299239698 (mod 79164837199872), clock 43, endpoint 256380471587 + 282429536481 z. -/
def route1390 : Chain :=
  ⟨⟨71863299239698, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71863299239698 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 7615230 (mod 8388608): B = 71866328575762 (mod 79164837199872), clock 43, endpoint 769173837257 + 847288609443 z. -/
def route1391 : Chain :=
  ⟨⟨71866328575762, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71866328575762 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 7615571 (mod 8388608): B = 71869546655506 (mod 79164837199872), clock 43, endpoint 256402759952 + 282429536481 z. -/
def route1392 : Chain :=
  ⟨⟨71869546655506, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71869546655506 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 7615952 (mod 8388608): B = 71873142222610 (mod 79164837199872), clock 43, endpoint 256415587544 + 282429536481 z. -/
def route1393 : Chain :=
  ⟨⟨71873142222610, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71873142222610 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 7616007 (mod 8388608): B = 71873661267730 (mod 79164837199872), clock 43, endpoint 85472479766 + 94143178827 z. -/
def route1394 : Chain :=
  ⟨⟨71873661267730, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71873661267730 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 7616285 (mod 8388608): B = 71876284804882 (mod 79164837199872), clock 43, endpoint 85475599688 + 94143178827 z. -/
def route1395 : Chain :=
  ⟨⟨71876284804882, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71876284804882 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 7617147 (mod 8388608): B = 71884419657490 (mod 79164837199872), clock 43, endpoint 256455821072 + 282429536481 z. -/
def route1396 : Chain :=
  ⟨⟨71884419657490, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71884419657490 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 7617469 (mod 8388608): B = 71887458430738 (mod 79164837199872), clock 43, endpoint 85488887414 + 94143178827 z. -/
def route1397 : Chain :=
  ⟨⟨71887458430738, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71887458430738 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 7617495 (mod 8388608): B = 71887703797522 (mod 79164837199872), clock 43, endpoint 256467537614 + 282429536481 z. -/
def route1398 : Chain :=
  ⟨⟨71887703797522, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71887703797522 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 7618435 (mod 8388608): B = 71896574750482 (mod 79164837199872), clock 43, endpoint 256499185745 + 282429536481 z. -/
def route1399 : Chain :=
  ⟨⟨71896574750482, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71896574750482 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 7618894 (mod 8388608): B = 71900906417938 (mod 79164837199872), clock 43, endpoint 769543918382 + 847288609443 z. -/
def route1400 : Chain :=
  ⟨⟨71900906417938, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71900906417938 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 7619260 (mod 8388608): B = 71904360427282 (mod 79164837199872), clock 43, endpoint 256526962031 + 282429536481 z. -/
def route1401 : Chain :=
  ⟨⟨71904360427282, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71904360427282 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 7619591 (mod 8388608): B = 71907484135186 (mod 79164837199872), clock 43, endpoint 769614318641 + 847288609443 z. -/
def route1402 : Chain :=
  ⟨⟨71907484135186, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71907484135186 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 7619839 (mod 8388608): B = 71909824556818 (mod 79164837199872), clock 43, endpoint 85515485312 + 94143178827 z. -/
def route1403 : Chain :=
  ⟨⟨71909824556818, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71909824556818 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 7620035 (mod 8388608): B = 71911674244882 (mod 79164837199872), clock 43, endpoint 769659164711 + 847288609443 z. -/
def route1404 : Chain :=
  ⟨⟨71911674244882, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71911674244882 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 7620766 (mod 8388608): B = 71918572826386 (mod 79164837199872), clock 43, endpoint 769732999127 + 847288609443 z. -/
def route1405 : Chain :=
  ⟨⟨71918572826386, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71918572826386 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 7621446 (mod 8388608): B = 71924990111506 (mod 79164837199872), clock 43, endpoint 769801682306 + 847288609443 z. -/
def route1406 : Chain :=
  ⟨⟨71924990111506, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71924990111506 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 7621481 (mod 8388608): B = 71925320412946 (mod 79164837199872), clock 43, endpoint 85533913055 + 94143178827 z. -/
def route1407 : Chain :=
  ⟨⟨71925320412946, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71925320412946 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 7621523 (mod 8388608): B = 71925716774674 (mod 79164837199872), clock 43, endpoint 256603153223 + 282429536481 z. -/
def route1408 : Chain :=
  ⟨⟨71925716774674, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71925716774674 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 7621592 (mod 8388608): B = 71926367940370 (mod 79164837199872), clock 43, endpoint 256605476330 + 282429536481 z. -/
def route1409 : Chain :=
  ⟨⟨71926367940370, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71926367940370 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 7622114 (mod 8388608): B = 71931294150418 (mod 79164837199872), clock 43, endpoint 256623051143 + 282429536481 z. -/
def route1410 : Chain :=
  ⟨⟨71931294150418, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71931294150418 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 7622428 (mod 8388608): B = 71934257426194 (mod 79164837199872), clock 43, endpoint 769900868894 + 847288609443 z. -/
def route1411 : Chain :=
  ⟨⟨71934257426194, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71934257426194 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 7622706 (mod 8388608): B = 71936880963346 (mod 79164837199872), clock 43, endpoint 256642982732 + 282429536481 z. -/
def route1412 : Chain :=
  ⟨⟨71936880963346, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71936880963346 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 7622898 (mod 8388608): B = 71938692902674 (mod 79164837199872), clock 43, endpoint 2309845023272 + 2541865828329 z. -/
def route1413 : Chain :=
  ⟨⟨71938692902674, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71938692902674 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 7623100 (mod 8388608): B = 71940599213842 (mod 79164837199872), clock 43, endpoint 256656248012 + 282429536481 z. -/
def route1414 : Chain :=
  ⟨⟨71940599213842, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71940599213842 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 7623375 (mod 8388608): B = 71943194439442 (mod 79164837199872), clock 43, endpoint 28518389642 + 31381059609 z. -/
def route1415 : Chain :=
  ⟨⟨71943194439442, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71943194439442 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 7623560 (mod 8388608): B = 71944940318482 (mod 79164837199872), clock 43, endpoint 85557245132 + 94143178827 z. -/
def route1416 : Chain :=
  ⟨⟨71944940318482, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71944940318482 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 7623657 (mod 8388608): B = 71945855725330 (mod 79164837199872), clock 43, endpoint 9506481527 + 10460353203 z. -/
def route1417 : Chain :=
  ⟨⟨71945855725330, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71945855725330 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 7623715 (mod 8388608): B = 71946403082002 (mod 79164837199872), clock 43, endpoint 256676953970 + 282429536481 z. -/
def route1418 : Chain :=
  ⟨⟨71946403082002, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71946403082002 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 7624029 (mod 8388608): B = 71949366357778 (mod 79164837199872), clock 43, endpoint 256687525793 + 282429536481 z. -/
def route1419 : Chain :=
  ⟨⟨71949366357778, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71949366357778 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 7624362 (mod 8388608): B = 71952508940050 (mod 79164837199872), clock 43, endpoint 85566245771 + 94143178827 z. -/
def route1420 : Chain :=
  ⟨⟨71952508940050, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71952508940050 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 7624442 (mod 8388608): B = 71953263914770 (mod 79164837199872), clock 43, endpoint 85567143590 + 94143178827 z. -/
def route1421 : Chain :=
  ⟨⟨71953263914770, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71953263914770 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 7624720 (mod 8388608): B = 71955887451922 (mod 79164837199872), clock 43, endpoint 2310397114814 + 2541865828329 z. -/
def route1422 : Chain :=
  ⟨⟨71955887451922, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71955887451922 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 7625057 (mod 8388608): B = 71959067782930 (mod 79164837199872), clock 43, endpoint 85574045576 + 94143178827 z. -/
def route1423 : Chain :=
  ⟨⟨71959067782930, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71959067782930 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 7625769 (mod 8388608): B = 71965787057938 (mod 79164837199872), clock 43, endpoint 2310714976529 + 2541865828329 z. -/
def route1424 : Chain :=
  ⟨⟨71965787057938, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71965787057938 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 7625774 (mod 8388608): B = 71965834243858 (mod 79164837199872), clock 43, endpoint 770238830531 + 847288609443 z. -/
def route1425 : Chain :=
  ⟨⟨71965834243858, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71965834243858 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 7626163 (mod 8388608): B = 71969505308434 (mod 79164837199872), clock 43, endpoint 256759373783 + 282429536481 z. -/
def route1426 : Chain :=
  ⟨⟨71969505308434, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71969505308434 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 7626206 (mod 8388608): B = 71969911107346 (mod 79164837199872), clock 43, endpoint 85586940506 + 94143178827 z. -/
def route1427 : Chain :=
  ⟨⟨71969911107346, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71969911107346 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 7626625 (mod 8388608): B = 71973865287442 (mod 79164837199872), clock 43, endpoint 85591642835 + 94143178827 z. -/
def route1428 : Chain :=
  ⟨⟨71973865287442, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71973865287442 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 7626674 (mod 8388608): B = 71974327709458 (mod 79164837199872), clock 43, endpoint 256776578246 + 282429536481 z. -/
def route1429 : Chain :=
  ⟨⟨71974327709458, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71974327709458 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 7626728 (mod 8388608): B = 71974837317394 (mod 79164837199872), clock 43, endpoint 85592798777 + 94143178827 z. -/
def route1430 : Chain :=
  ⟨⟨71974837317394, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71974837317394 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 7626798 (mod 8388608): B = 71975497920274 (mod 79164837199872), clock 43, endpoint 85593584369 + 94143178827 z. -/
def route1431 : Chain :=
  ⟨⟨71975497920274, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71975497920274 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 7626883 (mod 8388608): B = 71976300080914 (mod 79164837199872), clock 43, endpoint 256783614905 + 282429536481 z. -/
def route1432 : Chain :=
  ⟨⟨71976300080914, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71976300080914 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 7626905 (mod 8388608): B = 71976507698962 (mod 79164837199872), clock 43, endpoint 85594785203 + 94143178827 z. -/
def route1433 : Chain :=
  ⟨⟨71976507698962, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71976507698962 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 7627242 (mod 8388608): B = 71979688029970 (mod 79164837199872), clock 43, endpoint 28532855756 + 31381059609 z. -/
def route1434 : Chain :=
  ⟨⟨71979688029970, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71979688029970 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 7627602 (mod 8388608): B = 71983085416210 (mod 79164837199872), clock 43, endpoint 85602607454 + 94143178827 z. -/
def route1435 : Chain :=
  ⟨⟨71983085416210, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71983085416210 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 7627801 (mod 8388608): B = 71984963415826 (mod 79164837199872), clock 43, endpoint 9511648976 + 10460353203 z. -/
def route1436 : Chain :=
  ⟨⟨71984963415826, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71984963415826 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 7627965 (mod 8388608): B = 71986511114002 (mod 79164837199872), clock 43, endpoint 256820043926 + 282429536481 z. -/
def route1437 : Chain :=
  ⟨⟨71986511114002, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71986511114002 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 7628089 (mod 8388608): B = 71987681324818 (mod 79164837199872), clock 43, endpoint 85608072929 + 94143178827 z. -/
def route1438 : Chain :=
  ⟨⟨71987681324818, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71987681324818 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 7628433 (mod 8388608): B = 71990927716114 (mod 79164837199872), clock 43, endpoint 770507401961 + 847288609443 z. -/
def route1439 : Chain :=
  ⟨⟨71990927716114, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71990927716114 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 7628659 (mod 8388608): B = 71993060519698 (mod 79164837199872), clock 43, endpoint 256843409672 + 282429536481 z. -/
def route1440 : Chain :=
  ⟨⟨71993060519698, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71993060519698 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 7628743 (mod 8388608): B = 71993853243154 (mod 79164837199872), clock 43, endpoint 256846237802 + 282429536481 z. -/
def route1441 : Chain :=
  ⟨⟨71993853243154, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71993853243154 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 7629359 (mod 8388608): B = 71999666548498 (mod 79164837199872), clock 43, endpoint 256866977432 + 282429536481 z. -/
def route1442 : Chain :=
  ⟨⟨71999666548498, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71999666548498 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 7629406 (mod 8388608): B = 72000110096146 (mod 79164837199872), clock 43, endpoint 770605679504 + 847288609443 z. -/
def route1443 : Chain :=
  ⟨⟨72000110096146, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72000110096146 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 7629679 (mod 8388608): B = 72002686447378 (mod 79164837199872), clock 43, endpoint 3171330263 + 3486784401 z. -/
def route1444 : Chain :=
  ⟨⟨72002686447378, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72002686447378 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 7629696 (mod 8388608): B = 72002846879506 (mod 79164837199872), clock 43, endpoint 770634970859 + 847288609443 z. -/
def route1445 : Chain :=
  ⟨⟨72002846879506, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72002846879506 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 7630244 (mod 8388608): B = 72008018456338 (mod 79164837199872), clock 43, endpoint 85632257936 + 94143178827 z. -/
def route1446 : Chain :=
  ⟨⟨72008018456338, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72008018456338 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 7630276 (mod 8388608): B = 72008320446226 (mod 79164837199872), clock 43, endpoint 6936241982123 + 7625597484987 z. -/
def route1447 : Chain :=
  ⟨⟨72008320446226, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72008320446226 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 7631046 (mod 8388608): B = 72015587077906 (mod 79164837199872), clock 43, endpoint 85641258575 + 94143178827 z. -/
def route1448 : Chain :=
  ⟨⟨72015587077906, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72015587077906 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 7631293 (mod 8388608): B = 72017918062354 (mod 79164837199872), clock 43, endpoint 256932091775 + 282429536481 z. -/
def route1449 : Chain :=
  ⟨⟨72017918062354, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72017918062354 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 7631469 (mod 8388608): B = 72019579006738 (mod 79164837199872), clock 43, endpoint 85646005796 + 94143178827 z. -/
def route1450 : Chain :=
  ⟨⟨72019579006738, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72019579006738 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 7631583 (mod 8388608): B = 72020654845714 (mod 79164837199872), clock 43, endpoint 256941855560 + 282429536481 z. -/
def route1451 : Chain :=
  ⟨⟨72020654845714, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72020654845714 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 7631808 (mod 8388608): B = 72022778212114 (mod 79164837199872), clock 43, endpoint 770848292729 + 847288609443 z. -/
def route1452 : Chain :=
  ⟨⟨72022778212114, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72022778212114 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 7631907 (mod 8388608): B = 72023712493330 (mod 79164837199872), clock 43, endpoint 256952764064 + 282429536481 z. -/
def route1453 : Chain :=
  ⟨⟨72023712493330, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72023712493330 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 7632233 (mod 8388608): B = 72026789015314 (mod 79164837199872), clock 43, endpoint 85654579970 + 94143178827 z. -/
def route1454 : Chain :=
  ⟨⟨72026789015314, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72026789015314 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 7632263 (mod 8388608): B = 72027072130834 (mod 79164837199872), clock 43, endpoint 85654916651 + 94143178827 z. -/
def route1455 : Chain :=
  ⟨⟨72027072130834, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72027072130834 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 7633502 (mod 8388608): B = 72038764801810 (mod 79164837199872), clock 43, endpoint 771019394645 + 847288609443 z. -/
def route1456 : Chain :=
  ⟨⟨72038764801810, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72038764801810 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 7633796 (mod 8388608): B = 72041539333906 (mod 79164837199872), clock 43, endpoint 771049090019 + 847288609443 z. -/
def route1457 : Chain :=
  ⟨⟨72041539333906, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72041539333906 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 7634036 (mod 8388608): B = 72043804258066 (mod 79164837199872), clock 43, endpoint 771073331141 + 847288609443 z. -/
def route1458 : Chain :=
  ⟨⟨72043804258066, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72043804258066 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 7634071 (mod 8388608): B = 72044134559506 (mod 79164837199872), clock 43, endpoint 771076866305 + 847288609443 z. -/
def route1459 : Chain :=
  ⟨⟨72044134559506, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72044134559506 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 7634878 (mod 8388608): B = 72051750366994 (mod 79164837199872), clock 43, endpoint 85684264121 + 94143178827 z. -/
def route1460 : Chain :=
  ⟨⟨72051750366994, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72051750366994 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 7635075 (mod 8388608): B = 72053609492242 (mod 79164837199872), clock 43, endpoint 257059424999 + 282429536481 z. -/
def route1461 : Chain :=
  ⟨⟨72053609492242, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72053609492242 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 7635187 (mod 8388608): B = 72054666456850 (mod 79164837199872), clock 43, endpoint 85687731947 + 94143178827 z. -/
def route1462 : Chain :=
  ⟨⟨72054666456850, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72054666456850 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 7635640 (mod 8388608): B = 72058941501202 (mod 79164837199872), clock 43, endpoint 85692815849 + 94143178827 z. -/
def route1463 : Chain :=
  ⟨⟨72058941501202, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72058941501202 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 7635664 (mod 8388608): B = 72059167993618 (mod 79164837199872), clock 43, endpoint 28564361732 + 31381059609 z. -/
def route1464 : Chain :=
  ⟨⟨72059167993618, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72059167993618 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 7635796 (mod 8388608): B = 72060413701906 (mod 79164837199872), clock 43, endpoint 2313753298094 + 2541865828329 z. -/
def route1465 : Chain :=
  ⟨⟨72060413701906, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72060413701906 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 7635899 (mod 8388608): B = 72061385731858 (mod 79164837199872), clock 43, endpoint 257087167616 + 282429536481 z. -/
def route1466 : Chain :=
  ⟨⟨72061385731858, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72061385731858 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 7636350 (mod 8388608): B = 72065641901842 (mod 79164837199872), clock 43, endpoint 771307055954 + 847288609443 z. -/
def route1467 : Chain :=
  ⟨⟨72065641901842, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72065641901842 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 7636568 (mod 8388608): B = 72067699207954 (mod 79164837199872), clock 43, endpoint 28567743518 + 31381059609 z. -/
def route1468 : Chain :=
  ⟨⟨72067699207954, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72067699207954 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 7636651 (mod 8388608): B = 72068482494226 (mod 79164837199872), clock 43, endpoint 85704162041 + 94143178827 z. -/
def route1469 : Chain :=
  ⟨⟨72068482494226, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72068482494226 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 7636754 (mod 8388608): B = 72069454524178 (mod 79164837199872), clock 43, endpoint 85705317983 + 94143178827 z. -/
def route1470 : Chain :=
  ⟨⟨72069454524178, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72069454524178 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 7637208 (mod 8388608): B = 72073739005714 (mod 79164837199872), clock 43, endpoint 85710413108 + 94143178827 z. -/
def route1471 : Chain :=
  ⟨⟨72073739005714, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72073739005714 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 7638936 (mod 8388608): B = 72090046459666 (mod 79164837199872), clock 43, endpoint 28576602002 + 31381059609 z. -/
def route1472 : Chain :=
  ⟨⟨72090046459666, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72090046459666 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 7639019 (mod 8388608): B = 72090829745938 (mod 79164837199872), clock 43, endpoint 85730737493 + 94143178827 z. -/
def route1473 : Chain :=
  ⟨⟨72090829745938, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72090829745938 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 7639051 (mod 8388608): B = 72091131735826 (mod 79164837199872), clock 43, endpoint 771579869582 + 847288609443 z. -/
def route1474 : Chain :=
  ⟨⟨72091131735826, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72091131735826 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 7639565 (mod 8388608): B = 72095982448402 (mod 79164837199872), clock 43, endpoint 9526318346 + 10460353203 z. -/
def route1475 : Chain :=
  ⟨⟨72095982448402, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72095982448402 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 7640201 (mod 8388608): B = 72101984497426 (mod 79164837199872), clock 43, endpoint 85744002773 + 94143178827 z. -/
def route1476 : Chain :=
  ⟨⟨72101984497426, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72101984497426 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 7640388 (mod 8388608): B = 72103749250834 (mod 79164837199872), clock 43, endpoint 771714912824 + 847288609443 z. -/
def route1477 : Chain :=
  ⟨⟨72103749250834, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72103749250834 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 7640467 (mod 8388608): B = 72104494788370 (mod 79164837199872), clock 43, endpoint 28582329341 + 31381059609 z. -/
def route1478 : Chain :=
  ⟨⟨72104494788370, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72104494788370 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 7640583 (mod 8388608): B = 72105589501714 (mod 79164837199872), clock 43, endpoint 85748289860 + 94143178827 z. -/
def route1479 : Chain :=
  ⟨⟨72105589501714, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72105589501714 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 7640598 (mod 8388608): B = 72105731059474 (mod 79164837199872), clock 43, endpoint 2315208371420 + 2541865828329 z. -/
def route1480 : Chain :=
  ⟨⟨72105731059474, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72105731059474 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 7640665 (mod 8388608): B = 72106363350802 (mod 79164837199872), clock 43, endpoint 85749210125 + 94143178827 z. -/
def route1481 : Chain :=
  ⟨⟨72106363350802, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72106363350802 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 7640708 (mod 8388608): B = 72106769149714 (mod 79164837199872), clock 43, endpoint 771747234320 + 847288609443 z. -/
def route1482 : Chain :=
  ⟨⟨72106769149714, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72106769149714 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 7640750 (mod 8388608): B = 72107165511442 (mod 79164837199872), clock 43, endpoint 28583388020 + 31381059609 z. -/
def route1483 : Chain :=
  ⟨⟨72107165511442, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72107165511442 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 7640962 (mod 8388608): B = 72109166194450 (mod 79164837199872), clock 43, endpoint 257257629836 + 282429536481 z. -/
def route1484 : Chain :=
  ⟨⟨72109166194450, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72109166194450 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 7641502 (mod 8388608): B = 72114262273810 (mod 79164837199872), clock 43, endpoint 771827432030 + 847288609443 z. -/
def route1485 : Chain :=
  ⟨⟨72114262273810, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72114262273810 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 7641822 (mod 8388608): B = 72117282172690 (mod 79164837199872), clock 43, endpoint 771859753526 + 847288609443 z. -/
def route1486 : Chain :=
  ⟨⟨72117282172690, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72117282172690 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 7642188 (mod 8388608): B = 72120736182034 (mod 79164837199872), clock 43, endpoint 257298907079 + 282429536481 z. -/
def route1487 : Chain :=
  ⟨⟨72120736182034, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72120736182034 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 7642358 (mod 8388608): B = 72122340503314 (mod 79164837199872), clock 43, endpoint 85768210226 + 94143178827 z. -/
def route1488 : Chain :=
  ⟨⟨72122340503314, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72122340503314 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 7642380 (mod 8388608): B = 72122548121362 (mod 79164837199872), clock 43, endpoint 771916114133 + 847288609443 z. -/
def route1489 : Chain :=
  ⟨⟨72122548121362, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72122548121362 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 7643012 (mod 8388608): B = 72128512421650 (mod 79164837199872), clock 43, endpoint 257326649696 + 282429536481 z. -/
def route1490 : Chain :=
  ⟨⟨72128512421650, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72128512421650 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 7643097 (mod 8388608): B = 72129314582290 (mod 79164837199872), clock 43, endpoint 9530722649 + 10460353203 z. -/
def route1491 : Chain :=
  ⟨⟨72129314582290, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72129314582290 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 7643329 (mod 8388608): B = 72131504008978 (mod 79164837199872), clock 43, endpoint 257337322523 + 282429536481 z. -/
def route1492 : Chain :=
  ⟨⟨72131504008978, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72131504008978 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 7643667 (mod 8388608): B = 72134693777170 (mod 79164837199872), clock 43, endpoint 772046107148 + 847288609443 z. -/
def route1493 : Chain :=
  ⟨⟨72134693777170, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72134693777170 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 7643940 (mod 8388608): B = 72137270128402 (mod 79164837199872), clock 43, endpoint 257357893808 + 282429536481 z. -/
def route1494 : Chain :=
  ⟨⟨72137270128402, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72137270128402 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 7644020 (mod 8388608): B = 72138025103122 (mod 79164837199872), clock 43, endpoint 772081761797 + 847288609443 z. -/
def route1495 : Chain :=
  ⟨⟨72138025103122, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72138025103122 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 7644121 (mod 8388608): B = 72138978258706 (mod 79164837199872), clock 43, endpoint 257363987762 + 282429536481 z. -/
def route1496 : Chain :=
  ⟨⟨72138978258706, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72138978258706 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 7644254 (mod 8388608): B = 72140233404178 (mod 79164837199872), clock 43, endpoint 257368465631 + 282429536481 z. -/
def route1497 : Chain :=
  ⟨⟨72140233404178, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72140233404178 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 7644412 (mod 8388608): B = 72141724479250 (mod 79164837199872), clock 43, endpoint 85791261737 + 94143178827 z. -/
def route1498 : Chain :=
  ⟨⟨72141724479250, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72141724479250 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 7644506 (mod 8388608): B = 72142611574546 (mod 79164837199872), clock 43, endpoint 28597438892 + 31381059609 z. -/
def route1499 : Chain :=
  ⟨⟨72142611574546, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72142611574546 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 7645040 (mod 8388608): B = 72147651030802 (mod 79164837199872), clock 43, endpoint 772184786564 + 847288609443 z. -/
def route1500 : Chain :=
  ⟨⟨72147651030802, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72147651030802 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 7645379 (mod 8388608): B = 72150850236178 (mod 79164837199872), clock 43, endpoint 257406342383 + 282429536481 z. -/
def route1501 : Chain :=
  ⟨⟨72150850236178, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72150850236178 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 7645389 (mod 8388608): B = 72150944608018 (mod 79164837199872), clock 43, endpoint 9533580707 + 10460353203 z. -/
def route1502 : Chain :=
  ⟨⟨72150944608018, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72150944608018 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 7645438 (mod 8388608): B = 72151407030034 (mod 79164837199872), clock 43, endpoint 257408328809 + 282429536481 z. -/
def route1503 : Chain :=
  ⟨⟨72151407030034, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72151407030034 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 7645690 (mod 8388608): B = 72153785200402 (mod 79164837199872), clock 43, endpoint 28601868134 + 31381059609 z. -/
def route1504 : Chain :=
  ⟨⟨72153785200402, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72153785200402 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 7645867 (mod 8388608): B = 72155455581970 (mod 79164837199872), clock 43, endpoint 257422772477 + 282429536481 z. -/
def route1505 : Chain :=
  ⟨⟨72155455581970, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72155455581970 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 7645972 (mod 8388608): B = 72156446486290 (mod 79164837199872), clock 43, endpoint 772278922919 + 847288609443 z. -/
def route1506 : Chain :=
  ⟨⟨72156446486290, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72156446486290 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 7646243 (mod 8388608): B = 72159003963154 (mod 79164837199872), clock 43, endpoint 772306295186 + 847288609443 z. -/
def route1507 : Chain :=
  ⟨⟨72159003963154, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72159003963154 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 7646359 (mod 8388608): B = 72160098676498 (mod 79164837199872), clock 43, endpoint 6950862105554 + 7625597484987 z. -/
def route1508 : Chain :=
  ⟨⟨72160098676498, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72160098676498 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 7646573 (mod 8388608): B = 72162118233874 (mod 79164837199872), clock 43, endpoint 9535057121 + 10460353203 z. -/
def route1509 : Chain :=
  ⟨⟨72162118233874, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72162118233874 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 7646642 (mod 8388608): B = 72162769399570 (mod 79164837199872), clock 43, endpoint 85816288451 + 94143178827 z. -/
def route1510 : Chain :=
  ⟨⟨72162769399570, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72162769399570 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 7647059 (mod 8388608): B = 72166704705298 (mod 79164837199872), clock 43, endpoint 85820968334 + 94143178827 z. -/
def route1511 : Chain :=
  ⟨⟨72166704705298, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72166704705298 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 7647063 (mod 8388608): B = 72166742454034 (mod 79164837199872), clock 43, endpoint 772389119018 + 847288609443 z. -/
def route1512 : Chain :=
  ⟨⟨72166742454034, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72166742454034 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 7647108 (mod 8388608): B = 72167167127314 (mod 79164837199872), clock 43, endpoint 257464554743 + 282429536481 z. -/
def route1513 : Chain :=
  ⟨⟨72167167127314, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72167167127314 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 7647186 (mod 8388608): B = 72167903227666 (mod 79164837199872), clock 43, endpoint 28607464541 + 31381059609 z. -/
def route1514 : Chain :=
  ⟨⟨72167903227666, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72167903227666 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 7647446 (mod 8388608): B = 72170356895506 (mod 79164837199872), clock 43, endpoint 772427803808 + 847288609443 z. -/
def route1515 : Chain :=
  ⟨⟨72170356895506, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72170356895506 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 7647457 (mod 8388608): B = 72170460704530 (mod 79164837199872), clock 43, endpoint 257476304954 + 282429536481 z. -/
def route1516 : Chain :=
  ⟨⟨72170460704530, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72170460704530 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 7647607 (mod 8388608): B = 72171876282130 (mod 79164837199872), clock 43, endpoint 257481355187 + 282429536481 z. -/
def route1517 : Chain :=
  ⟨⟨72171876282130, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72171876282130 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 7647732 (mod 8388608): B = 72173055930130 (mod 79164837199872), clock 43, endpoint 772456691144 + 847288609443 z. -/
def route1518 : Chain :=
  ⟨⟨72173055930130, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72173055930130 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 7648199 (mod 8388608): B = 72177463095058 (mod 79164837199872), clock 43, endpoint 257501286776 + 282429536481 z. -/
def route1519 : Chain :=
  ⟨⟨72177463095058, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72177463095058 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 7648346 (mod 8388608): B = 72178850361106 (mod 79164837199872), clock 43, endpoint 85835412002 + 94143178827 z. -/
def route1520 : Chain :=
  ⟨⟨72178850361106, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72178850361106 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 7648675 (mod 8388608): B = 72181955194642 (mod 79164837199872), clock 43, endpoint 257517312851 + 282429536481 z. -/
def route1521 : Chain :=
  ⟨⟨72181955194642, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72181955194642 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 7649057 (mod 8388608): B = 72185560198930 (mod 79164837199872), clock 43, endpoint 2317771567010 + 2541865828329 z. -/
def route1522 : Chain :=
  ⟨⟨72185560198930, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72185560198930 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 7649112 (mod 8388608): B = 72186079244050 (mod 79164837199872), clock 43, endpoint 85844008622 + 94143178827 z. -/
def route1523 : Chain :=
  ⟨⟨72186079244050, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72186079244050 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 7649620 (mod 8388608): B = 72190873333522 (mod 79164837199872), clock 43, endpoint 2317942163900 + 2541865828329 z. -/
def route1524 : Chain :=
  ⟨⟨72190873333522, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72190873333522 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 7649947 (mod 8388608): B = 72193959292690 (mod 79164837199872), clock 43, endpoint 85853379611 + 94143178827 z. -/
def route1525 : Chain :=
  ⟨⟨72193959292690, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72193959292690 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 7650647 (mod 8388608): B = 72200565321490 (mod 79164837199872), clock 43, endpoint 257583706589 + 282429536481 z. -/
def route1526 : Chain :=
  ⟨⟨72200565321490, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72200565321490 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 7650703 (mod 8388608): B = 72201093803794 (mod 79164837199872), clock 43, endpoint 28620621335 + 31381059609 z. -/
def route1527 : Chain :=
  ⟨⟨72201093803794, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72201093803794 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 7650986 (mod 8388608): B = 72203764526866 (mod 79164837199872), clock 43, endpoint 28621680014 + 31381059609 z. -/
def route1528 : Chain :=
  ⟨⟨72203764526866, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72203764526866 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 7651015 (mod 8388608): B = 72204038205202 (mod 79164837199872), clock 43, endpoint 28621788500 + 31381059609 z. -/
def route1529 : Chain :=
  ⟨⟨72204038205202, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72204038205202 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 7651198 (mod 8388608): B = 72205765209874 (mod 79164837199872), clock 43, endpoint 772806773342 + 847288609443 z. -/
def route1530 : Chain :=
  ⟨⟨72205765209874, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72205765209874 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 7651862 (mod 8388608): B = 72212031500050 (mod 79164837199872), clock 43, endpoint 85874871161 + 94143178827 z. -/
def route1531 : Chain :=
  ⟨⟨72212031500050, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72212031500050 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 7651887 (mod 8388608): B = 72212267429650 (mod 79164837199872), clock 43, endpoint 28625050577 + 31381059609 z. -/
def route1532 : Chain :=
  ⟨⟨72212267429650, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72212267429650 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 7652295 (mod 8388608): B = 72216117800722 (mod 79164837199872), clock 43, endpoint 2318752726409 + 2541865828329 z. -/
def route1533 : Chain :=
  ⟨⟨72216117800722, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72216117800722 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 7652459 (mod 8388608): B = 72217665498898 (mod 79164837199872), clock 43, endpoint 772934140235 + 847288609443 z. -/
def route1534 : Chain :=
  ⟨⟨72217665498898, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72217665498898 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 7652567 (mod 8388608): B = 72218684714770 (mod 79164837199872), clock 43, endpoint 772945048739 + 847288609443 z. -/
def route1535 : Chain :=
  ⟨⟨72218684714770, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72218684714770 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 7652718 (mod 8388608): B = 72220109729554 (mod 79164837199872), clock 43, endpoint 772960300445 + 847288609443 z. -/
def route1536 : Chain :=
  ⟨⟨72220109729554, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72220109729554 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 7652791 (mod 8388608): B = 72220798643986 (mod 79164837199872), clock 43, endpoint 28628432363 + 31381059609 z. -/
def route1537 : Chain :=
  ⟨⟨72220798643986, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72220798643986 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 7652907 (mod 8388608): B = 72221893357330 (mod 79164837199872), clock 43, endpoint 85886598926 + 94143178827 z. -/
def route1538 : Chain :=
  ⟨⟨72221893357330, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72221893357330 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 7652976 (mod 8388608): B = 72222544523026 (mod 79164837199872), clock 43, endpoint 85887373295 + 94143178827 z. -/
def route1539 : Chain :=
  ⟨⟨72222544523026, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72222544523026 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 7653071 (mod 8388608): B = 72223441055506 (mod 79164837199872), clock 43, endpoint 28629479819 + 31381059609 z. -/
def route1540 : Chain :=
  ⟨⟨72223441055506, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72223441055506 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 7653618 (mod 8388608): B = 72228603195154 (mod 79164837199872), clock 43, endpoint 257683734884 + 282429536481 z. -/
def route1541 : Chain :=
  ⟨⟨72228603195154, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72228603195154 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 7653746 (mod 8388608): B = 72229811154706 (mod 79164837199872), clock 43, endpoint 85896014807 + 94143178827 z. -/
def route1542 : Chain :=
  ⟨⟨72229811154706, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72229811154706 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 7653835 (mod 8388608): B = 72230651064082 (mod 79164837199872), clock 43, endpoint 28632337877 + 31381059609 z. -/
def route1543 : Chain :=
  ⟨⟨72230651064082, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72230651064082 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 7654386 (mod 8388608): B = 72235850952466 (mod 79164837199872), clock 43, endpoint 257709592082 + 282429536481 z. -/
def route1544 : Chain :=
  ⟨⟨72235850952466, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72235850952466 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 7654430 (mod 8388608): B = 72236266188562 (mod 79164837199872), clock 43, endpoint 257711073482 + 282429536481 z. -/
def route1545 : Chain :=
  ⟨⟨72236266188562, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72236266188562 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 7654784 (mod 8388608): B = 72239606951698 (mod 79164837199872), clock 43, endpoint 773168976101 + 847288609443 z. -/
def route1546 : Chain :=
  ⟨⟨72239606951698, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72239606951698 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 7654836 (mod 8388608): B = 72240097685266 (mod 79164837199872), clock 43, endpoint 257724742781 + 282429536481 z. -/
def route1547 : Chain :=
  ⟨⟨72240097685266, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72240097685266 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 7654927 (mod 8388608): B = 72240956469010 (mod 79164837199872), clock 43, endpoint 85909268864 + 94143178827 z. -/
def route1548 : Chain :=
  ⟨⟨72240956469010, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72240956469010 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 7654976 (mod 8388608): B = 72241418891026 (mod 79164837199872), clock 43, endpoint 257729456333 + 282429536481 z. -/
def route1549 : Chain :=
  ⟨⟨72241418891026, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72241418891026 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 7655323 (mod 8388608): B = 72244693593874 (mod 79164837199872), clock 43, endpoint 2319670252856 + 2541865828329 z. -/
def route1550 : Chain :=
  ⟨⟨72244693593874, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72244693593874 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 7655376 (mod 8388608): B = 72245193764626 (mod 79164837199872), clock 43, endpoint 773228770868 + 847288609443 z. -/
def route1551 : Chain :=
  ⟨⟨72245193764626, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72245193764626 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 7656179 (mod 8388608): B = 72252771823378 (mod 79164837199872), clock 43, endpoint 85923319736 + 94143178827 z. -/
def route1552 : Chain :=
  ⟨⟨72252771823378, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72252771823378 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 7656381 (mod 8388608): B = 72254678134546 (mod 79164837199872), clock 43, endpoint 28641862244 + 31381059609 z. -/
def route1553 : Chain :=
  ⟨⟨72254678134546, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72254678134546 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 7656573 (mod 8388608): B = 72256490073874 (mod 79164837199872), clock 43, endpoint 85927741496 + 94143178827 z. -/
def route1554 : Chain :=
  ⟨⟨72256490073874, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72256490073874 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 7656832 (mod 8388608): B = 72258934304530 (mod 79164837199872), clock 43, endpoint 257791944557 + 282429536481 z. -/
def route1555 : Chain :=
  ⟨⟨72258934304530, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72258934304530 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 7656840 (mod 8388608): B = 72259009802002 (mod 79164837199872), clock 43, endpoint 85930737968 + 94143178827 z. -/
def route1556 : Chain :=
  ⟨⟨72259009802002, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72259009802002 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 7657169 (mod 8388608): B = 72262114635538 (mod 79164837199872), clock 43, endpoint 257803290749 + 282429536481 z. -/
def route1557 : Chain :=
  ⟨⟨72262114635538, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72262114635538 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 7657282 (mod 8388608): B = 72263181037330 (mod 79164837199872), clock 43, endpoint 28645232807 + 31381059609 z. -/
def route1558 : Chain :=
  ⟨⟨72263181037330, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72263181037330 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 7657575 (mod 8388608): B = 72265946132242 (mod 79164837199872), clock 43, endpoint 85938986684 + 94143178827 z. -/
def route1559 : Chain :=
  ⟨⟨72265946132242, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72265946132242 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 7657833 (mod 8388608): B = 72268380925714 (mod 79164837199872), clock 43, endpoint 257825646452 + 282429536481 z. -/
def route1560 : Chain :=
  ⟨⟨72268380925714, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72268380925714 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 7658044 (mod 8388608): B = 72270372171538 (mod 79164837199872), clock 43, endpoint 773498251334 + 847288609443 z. -/
def route1561 : Chain :=
  ⟨⟨72270372171538, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72270372171538 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 7658407 (mod 8388608): B = 72273797869330 (mod 79164837199872), clock 43, endpoint 85948324004 + 94143178827 z. -/
def route1562 : Chain :=
  ⟨⟨72273797869330, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72273797869330 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 7658468 (mod 8388608): B = 72274373537554 (mod 79164837199872), clock 43, endpoint 257847025772 + 282429536481 z. -/
def route1563 : Chain :=
  ⟨⟨72274373537554, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72274373537554 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 7658564 (mod 8388608): B = 72275279507218 (mod 79164837199872), clock 43, endpoint 2320652321291 + 2541865828329 z. -/
def route1564 : Chain :=
  ⟨⟨72275279507218, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72275279507218 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 7658667 (mod 8388608): B = 72276251537170 (mod 79164837199872), clock 43, endpoint 257853725750 + 282429536481 z. -/
def route1565 : Chain :=
  ⟨⟨72276251537170, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72276251537170 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 7658759 (mod 8388608): B = 72277119758098 (mod 79164837199872), clock 43, endpoint 85952274410 + 94143178827 z. -/
def route1566 : Chain :=
  ⟨⟨72277119758098, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72277119758098 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 7658984 (mod 8388608): B = 72279243124498 (mod 79164837199872), clock 43, endpoint 773593195727 + 847288609443 z. -/
def route1567 : Chain :=
  ⟨⟨72279243124498, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72279243124498 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 7659582 (mod 8388608): B = 72284886560530 (mod 79164837199872), clock 43, endpoint 257884532174 + 282429536481 z. -/
def route1568 : Chain :=
  ⟨⟨72284886560530, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72284886560530 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 7659745 (mod 8388608): B = 72286424821522 (mod 79164837199872), clock 43, endpoint 257890020095 + 282429536481 z. -/
def route1569 : Chain :=
  ⟨⟨72286424821522, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72286424821522 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 7659961 (mod 8388608): B = 72288463253266 (mod 79164837199872), clock 43, endpoint 9551751572 + 10460353203 z. -/
def route1570 : Chain :=
  ⟨⟨72288463253266, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72288463253266 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 7660427 (mod 8388608): B = 72292860981010 (mod 79164837199872), clock 43, endpoint 85970993942 + 94143178827 z. -/
def route1571 : Chain :=
  ⟨⟨72292860981010, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72292860981010 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 7660519 (mod 8388608): B = 72293729201938 (mod 79164837199872), clock 43, endpoint 28657342145 + 31381059609 z. -/
def route1572 : Chain :=
  ⟨⟨72293729201938, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72293729201938 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 7660879 (mod 8388608): B = 72297126588178 (mod 79164837199872), clock 43, endpoint 773784599591 + 847288609443 z. -/
def route1573 : Chain :=
  ⟨⟨72297126588178, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72297126588178 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 7660895 (mod 8388608): B = 72297277583122 (mod 79164837199872), clock 43, endpoint 257928738554 + 282429536481 z. -/
def route1574 : Chain :=
  ⟨⟨72297277583122, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72297277583122 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 7660910 (mod 8388608): B = 72297419140882 (mod 79164837199872), clock 43, endpoint 6964089576545 + 7625597484987 z. -/
def route1575 : Chain :=
  ⟨⟨72297419140882, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72297419140882 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 7661083 (mod 8388608): B = 72299051773714 (mod 79164837199872), clock 43, endpoint 257935068179 + 282429536481 z. -/
def route1576 : Chain :=
  ⟨⟨72299051773714, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72299051773714 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 7661904 (mod 8388608): B = 72306799701778 (mod 79164837199872), clock 43, endpoint 257962709792 + 282429536481 z. -/
def route1577 : Chain :=
  ⟨⟨72306799701778, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72306799701778 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 7662268 (mod 8388608): B = 72310234836754 (mod 79164837199872), clock 43, endpoint 773924895074 + 847288609443 z. -/
def route1578 : Chain :=
  ⟨⟨72310234836754, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72310234836754 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 7662375 (mod 8388608): B = 72311244615442 (mod 79164837199872), clock 43, endpoint 85992855842 + 94143178827 z. -/
def route1579 : Chain :=
  ⟨⟨72311244615442, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72311244615442 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 7662547 (mod 8388608): B = 72312867811090 (mod 79164837199872), clock 43, endpoint 773953075379 + 847288609443 z. -/
def route1580 : Chain :=
  ⟨⟨72312867811090, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72312867811090 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 7662782 (mod 8388608): B = 72315085549330 (mod 79164837199872), clock 43, endpoint 28665807833 + 31381059609 z. -/
def route1581 : Chain :=
  ⟨⟨72315085549330, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72315085549330 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 7662793 (mod 8388608): B = 72315189358354 (mod 79164837199872), clock 43, endpoint 85997546948 + 94143178827 z. -/
def route1582 : Chain :=
  ⟨⟨72315189358354, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72315189358354 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 7662967 (mod 8388608): B = 72316831428370 (mod 79164837199872), clock 43, endpoint 85999499705 + 94143178827 z. -/
def route1583 : Chain :=
  ⟨⟨72316831428370, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72316831428370 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 7663440 (mod 8388608): B = 72321295216402 (mod 79164837199872), clock 43, endpoint 774043272551 + 847288609443 z. -/
def route1584 : Chain :=
  ⟨⟨72321295216402, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72321295216402 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 7663762 (mod 8388608): B = 72324333989650 (mod 79164837199872), clock 43, endpoint 28669473929 + 31381059609 z. -/
def route1585 : Chain :=
  ⟨⟨72324333989650, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72324333989650 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 7663769 (mod 8388608): B = 72324400049938 (mod 79164837199872), clock 43, endpoint 86008500344 + 94143178827 z. -/
def route1586 : Chain :=
  ⟨⟨72324400049938, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72324400049938 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 7664051 (mod 8388608): B = 72327061335826 (mod 79164837199872), clock 43, endpoint 774104986406 + 847288609443 z. -/
def route1587 : Chain :=
  ⟨⟨72327061335826, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72327061335826 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 7664466 (mod 8388608): B = 72330977767186 (mod 79164837199872), clock 43, endpoint 86016322595 + 94143178827 z. -/
def route1588 : Chain :=
  ⟨⟨72330977767186, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72330977767186 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 7664496 (mod 8388608): B = 72331260882706 (mod 79164837199872), clock 43, endpoint 774149933486 + 847288609443 z. -/
def route1589 : Chain :=
  ⟨⟨72331260882706, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72331260882706 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 7664515 (mod 8388608): B = 72331440189202 (mod 79164837199872), clock 43, endpoint 774151852574 + 847288609443 z. -/
def route1590 : Chain :=
  ⟨⟨72331440189202, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72331440189202 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 7665732 (mod 8388608): B = 72342925242130 (mod 79164837199872), clock 43, endpoint 258091591754 + 282429536481 z. -/
def route1591 : Chain :=
  ⟨⟨72342925242130, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72342925242130 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 7665838 (mod 8388608): B = 72343925583634 (mod 79164837199872), clock 43, endpoint 258095160587 + 282429536481 z. -/
def route1592 : Chain :=
  ⟨⟨72343925583634, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72343925583634 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 7665889 (mod 8388608): B = 72344406880018 (mod 79164837199872), clock 43, endpoint 774290632997 + 847288609443 z. -/
def route1593 : Chain :=
  ⟨⟨72344406880018, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72344406880018 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 7666190 (mod 8388608): B = 72347247472402 (mod 79164837199872), clock 43, endpoint 774321035402 + 847288609443 z. -/
def route1594 : Chain :=
  ⟨⟨72347247472402, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72347247472402 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 7666223 (mod 8388608): B = 72347558899474 (mod 79164837199872), clock 43, endpoint 258108122855 + 282429536481 z. -/
def route1595 : Chain :=
  ⟨⟨72347558899474, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72347558899474 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 7666622 (mod 8388608): B = 72351324335890 (mod 79164837199872), clock 43, endpoint 86040518825 + 94143178827 z. -/
def route1596 : Chain :=
  ⟨⟨72351324335890, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72351324335890 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 7666979 (mod 8388608): B = 72354693410578 (mod 79164837199872), clock 43, endpoint 774400728089 + 847288609443 z. -/
def route1597 : Chain :=
  ⟨⟨72354693410578, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72354693410578 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 7667588 (mod 8388608): B = 72360440655634 (mod 79164837199872), clock 43, endpoint 2323386719804 + 2541865828329 z. -/
def route1598 : Chain :=
  ⟨⟨72360440655634, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72360440655634 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 7667695 (mod 8388608): B = 72361450434322 (mod 79164837199872), clock 43, endpoint 9561395648 + 10460353203 z. -/
def route1599 : Chain :=
  ⟨⟨72361450434322, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72361450434322 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 7667856 (mod 8388608): B = 72362969820946 (mod 79164837199872), clock 43, endpoint 258163103063 + 282429536481 z. -/
def route1600 : Chain :=
  ⟨⟨72362969820946, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72362969820946 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 7668155 (mod 8388608): B = 72365791538962 (mod 79164837199872), clock 43, endpoint 86057723288 + 94143178827 z. -/
def route1601 : Chain :=
  ⟨⟨72365791538962, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72365791538962 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 7668575 (mod 8388608): B = 72369755156242 (mod 79164837199872), clock 43, endpoint 86062436840 + 94143178827 z. -/
def route1602 : Chain :=
  ⟨⟨72369755156242, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72369755156242 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 7668587 (mod 8388608): B = 72369868402450 (mod 79164837199872), clock 43, endpoint 258187714535 + 282429536481 z. -/
def route1603 : Chain :=
  ⟨⟨72369868402450, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72369868402450 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 7669145 (mod 8388608): B = 72375134351122 (mod 79164837199872), clock 43, endpoint 258206501405 + 282429536481 z. -/
def route1604 : Chain :=
  ⟨⟨72375134351122, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72375134351122 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 7669291 (mod 8388608): B = 72376512179986 (mod 79164837199872), clock 43, endpoint 28690157441 + 31381059609 z. -/
def route1605 : Chain :=
  ⟨⟨72376512179986, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72376512179986 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 7670026 (mod 8388608): B = 72383448510226 (mod 79164837199872), clock 43, endpoint 28692907013 + 31381059609 z. -/
def route1606 : Chain :=
  ⟨⟨72383448510226, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72383448510226 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 7671043 (mod 8388608): B = 72393046126354 (mod 79164837199872), clock 43, endpoint 86090134565 + 94143178827 z. -/
def route1607 : Chain :=
  ⟨⟨72393046126354, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72393046126354 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 7671218 (mod 8388608): B = 72394697633554 (mod 79164837199872), clock 43, endpoint 86092098545 + 94143178827 z. -/
def route1608 : Chain :=
  ⟨⟨72394697633554, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72394697633554 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 7671391 (mod 8388608): B = 72396330266386 (mod 79164837199872), clock 43, endpoint 28698013361 + 31381059609 z. -/
def route1609 : Chain :=
  ⟨⟨72396330266386, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72396330266386 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 7671454 (mod 8388608): B = 72396924808978 (mod 79164837199872), clock 43, endpoint 774852724001 + 847288609443 z. -/
def route1610 : Chain :=
  ⟨⟨72396924808978, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72396924808978 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 7672192 (mod 8388608): B = 72403889450770 (mod 79164837199872), clock 43, endpoint 86103029495 + 94143178827 z. -/
def route1611 : Chain :=
  ⟨⟨72403889450770, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72403889450770 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 7672495 (mod 8388608): B = 72406748917522 (mod 79164837199872), clock 43, endpoint 1063042346 + 1162261467 z. -/
def route1612 : Chain :=
  ⟨⟨72406748917522, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72406748917522 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 7672521 (mod 8388608): B = 72406994284306 (mod 79164837199872), clock 43, endpoint 258320165330 + 282429536481 z. -/
def route1613 : Chain :=
  ⟨⟨72406994284306, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72406994284306 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 7672835 (mod 8388608): B = 72409957560082 (mod 79164837199872), clock 43, endpoint 774992211455 + 847288609443 z. -/
def route1614 : Chain :=
  ⟨⟨72409957560082, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72409957560082 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 7673298 (mod 8388608): B = 72414326976274 (mod 79164837199872), clock 43, endpoint 258346325540 + 282429536481 z. -/
def route1615 : Chain :=
  ⟨⟨72414326976274, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72414326976274 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 7673600 (mod 8388608): B = 72417177005842 (mod 79164837199872), clock 43, endpoint 258356493344 + 282429536481 z. -/
def route1616 : Chain :=
  ⟨⟨72417177005842, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72417177005842 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 7673899 (mod 8388608): B = 72419998723858 (mod 79164837199872), clock 43, endpoint 86122186715 + 94143178827 z. -/
def route1617 : Chain :=
  ⟨⟨72419998723858, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72419998723858 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 7674820 (mod 8388608): B = 72428690370322 (mod 79164837199872), clock 43, endpoint 258397568579 + 282429536481 z. -/
def route1618 : Chain :=
  ⟨⟨72428690370322, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72428690370322 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 7676048 (mod 8388608): B = 72440279232274 (mod 79164837199872), clock 43, endpoint 258438913157 + 282429536481 z. -/
def route1619 : Chain :=
  ⟨⟨72440279232274, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72440279232274 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 7677025 (mod 8388608): B = 72449499361042 (mod 79164837199872), clock 43, endpoint 28719089669 + 31381059609 z. -/
def route1620 : Chain :=
  ⟨⟨72449499361042, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72449499361042 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 7677279 (mod 8388608): B = 72451896405778 (mod 79164837199872), clock 43, endpoint 258480358742 + 282429536481 z. -/
def route1621 : Chain :=
  ⟨⟨72451896405778, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72451896405778 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 7677506 (mod 8388608): B = 72454038646546 (mod 79164837199872), clock 43, endpoint 28720889048 + 31381059609 z. -/
def route1622 : Chain :=
  ⟨⟨72454038646546, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72454038646546 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 7677611 (mod 8388608): B = 72455029550866 (mod 79164837199872), clock 43, endpoint 28721281844 + 31381059609 z. -/
def route1623 : Chain :=
  ⟨⟨72455029550866, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72455029550866 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 7677627 (mod 8388608): B = 72455180545810 (mod 79164837199872), clock 43, endpoint 86164025096 + 94143178827 z. -/
def route1624 : Chain :=
  ⟨⟨72455180545810, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72455180545810 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 7677684 (mod 8388608): B = 72455718465298 (mod 79164837199872), clock 43, endpoint 258493994372 + 282429536481 z. -/
def route1625 : Chain :=
  ⟨⟨72455718465298, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72455718465298 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 7677762 (mod 8388608): B = 72456454565650 (mod 79164837199872), clock 43, endpoint 86165540165 + 94143178827 z. -/
def route1626 : Chain :=
  ⟨⟨72456454565650, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72456454565650 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 7678148 (mod 8388608): B = 72460097318674 (mod 79164837199872), clock 43, endpoint 258509616428 + 282429536481 z. -/
def route1627 : Chain :=
  ⟨⟨72460097318674, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72460097318674 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 7678381 (mod 8388608): B = 72462296182546 (mod 79164837199872), clock 43, endpoint 28724162348 + 31381059609 z. -/
def route1628 : Chain :=
  ⟨⟨72462296182546, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72462296182546 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 7678424 (mod 8388608): B = 72462701981458 (mod 79164837199872), clock 43, endpoint 86172969620 + 94143178827 z. -/
def route1629 : Chain :=
  ⟨⟨72462701981458, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72462701981458 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 7678690 (mod 8388608): B = 72465212272402 (mod 79164837199872), clock 43, endpoint 28725318290 + 31381059609 z. -/
def route1630 : Chain :=
  ⟨⟨72465212272402, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72465212272402 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 7679005 (mod 8388608): B = 72468184985362 (mod 79164837199872), clock 43, endpoint 28726496678 + 31381059609 z. -/
def route1631 : Chain :=
  ⟨⟨72468184985362, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72468184985362 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 7679359 (mod 8388608): B = 72471525748498 (mod 79164837199872), clock 43, endpoint 258550388648 + 282429536481 z. -/
def route1632 : Chain :=
  ⟨⟨72471525748498, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72471525748498 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 7679677 (mod 8388608): B = 72474526773010 (mod 79164837199872), clock 43, endpoint 86187031715 + 94143178827 z. -/
def route1633 : Chain :=
  ⟨⟨72474526773010, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72474526773010 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 7679716 (mod 8388608): B = 72474894823186 (mod 79164837199872), clock 43, endpoint 775687224611 + 847288609443 z. -/
def route1634 : Chain :=
  ⟨⟨72474894823186, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72474894823186 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 7679720 (mod 8388608): B = 72474932571922 (mod 79164837199872), clock 43, endpoint 775687628630 + 847288609443 z. -/
def route1635 : Chain :=
  ⟨⟨72474932571922, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72474932571922 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 7679946 (mod 8388608): B = 72477065375506 (mod 79164837199872), clock 43, endpoint 9576672293 + 10460353203 z. -/
def route1636 : Chain :=
  ⟨⟨72477065375506, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72477065375506 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 7680411 (mod 8388608): B = 72481453666066 (mod 79164837199872), clock 43, endpoint 258585807620 + 282429536481 z. -/
def route1637 : Chain :=
  ⟨⟨72481453666066, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72481453666066 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 7680771 (mod 8388608): B = 72484851052306 (mod 79164837199872), clock 43, endpoint 258597928181 + 282429536481 z. -/
def route1638 : Chain :=
  ⟨⟨72484851052306, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72484851052306 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 7680779 (mod 8388608): B = 72484926549778 (mod 79164837199872), clock 43, endpoint 28733133059 + 31381059609 z. -/
def route1639 : Chain :=
  ⟨⟨72484926549778, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72484926549778 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 7680841 (mod 8388608): B = 72485511655186 (mod 79164837199872), clock 43, endpoint 258600284957 + 282429536481 z. -/
def route1640 : Chain :=
  ⟨⟨72485511655186, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72485511655186 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 7681182 (mod 8388608): B = 72488729734930 (mod 79164837199872), clock 43, endpoint 775835297462 + 847288609443 z. -/
def route1641 : Chain :=
  ⟨⟨72488729734930, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72488729734930 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 7681200 (mod 8388608): B = 72488899604242 (mod 79164837199872), clock 43, endpoint 258612371849 + 282429536481 z. -/
def route1642 : Chain :=
  ⟨⟨72488899604242, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72488899604242 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 7681405 (mod 8388608): B = 72490834226962 (mod 79164837199872), clock 43, endpoint 28735474871 + 31381059609 z. -/
def route1643 : Chain :=
  ⟨⟨72490834226962, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72490834226962 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 7681536 (mod 8388608): B = 72492070498066 (mod 79164837199872), clock 43, endpoint 2327613159350 + 2541865828329 z. -/
def route1644 : Chain :=
  ⟨⟨72492070498066, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72492070498066 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 7681609 (mod 8388608): B = 72492759412498 (mod 79164837199872), clock 43, endpoint 258626142155 + 282429536481 z. -/
def route1645 : Chain :=
  ⟨⟨72492759412498, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72492759412498 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 7682409 (mod 8388608): B = 72500309159698 (mod 79164837199872), clock 43, endpoint 258653076734 + 282429536481 z. -/
def route1646 : Chain :=
  ⟨⟨72500309159698, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72500309159698 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 7682478 (mod 8388608): B = 72500960325394 (mod 79164837199872), clock 43, endpoint 258655399841 + 282429536481 z. -/
def route1647 : Chain :=
  ⟨⟨72500960325394, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72500960325394 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 7682563 (mod 8388608): B = 72501762486034 (mod 79164837199872), clock 43, endpoint 775974784916 + 847288609443 z. -/
def route1648 : Chain :=
  ⟨⟨72501762486034, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72501762486034 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 7683089 (mod 8388608): B = 72506726444818 (mod 79164837199872), clock 43, endpoint 86225323709 + 94143178827 z. -/
def route1649 : Chain :=
  ⟨⟨72506726444818, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72506726444818 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 7683627 (mod 8388608): B = 72511803649810 (mod 79164837199872), clock 43, endpoint 258694084631 + 282429536481 z. -/
def route1650 : Chain :=
  ⟨⟨72511803649810, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72511803649810 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 7683681 (mod 8388608): B = 72512313257746 (mod 79164837199872), clock 43, endpoint 86231967572 + 94143178827 z. -/
def route1651 : Chain :=
  ⟨⟨72512313257746, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72512313257746 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 7683784 (mod 8388608): B = 72513285287698 (mod 79164837199872), clock 43, endpoint 86233123514 + 94143178827 z. -/
def route1652 : Chain :=
  ⟨⟨72513285287698, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72513285287698 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 7683819 (mod 8388608): B = 72513615589138 (mod 79164837199872), clock 43, endpoint 86233516310 + 94143178827 z. -/
def route1653 : Chain :=
  ⟨⟨72513615589138, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72513615589138 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 7684114 (mod 8388608): B = 72516399558418 (mod 79164837199872), clock 43, endpoint 258710481056 + 282429536481 z. -/
def route1654 : Chain :=
  ⟨⟨72516399558418, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72516399558418 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 7684306 (mod 8388608): B = 72518211497746 (mod 79164837199872), clock 43, endpoint 86238981785 + 94143178827 z. -/
def route1655 : Chain :=
  ⟨⟨72518211497746, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72518211497746 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 7684402 (mod 8388608): B = 72519117467410 (mod 79164837199872), clock 43, endpoint 2328481597529 + 2541865828329 z. -/
def route1656 : Chain :=
  ⟨⟨72519117467410, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72519117467410 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 7685104 (mod 8388608): B = 72525742370578 (mod 79164837199872), clock 43, endpoint 6986082940112 + 7625597484987 z. -/
def route1657 : Chain :=
  ⟨⟨72525742370578, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72525742370578 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 7685529 (mod 8388608): B = 72529753173778 (mod 79164837199872), clock 43, endpoint 258758121593 + 282429536481 z. -/
def route1658 : Chain :=
  ⟨⟨72529753173778, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72529753173778 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 7685784 (mod 8388608): B = 72532159655698 (mod 79164837199872), clock 43, endpoint 258766706990 + 282429536481 z. -/
def route1659 : Chain :=
  ⟨⟨72532159655698, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72532159655698 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 7685794 (mod 8388608): B = 72532254027538 (mod 79164837199872), clock 43, endpoint 28751893742 + 31381059609 z. -/
def route1660 : Chain :=
  ⟨⟨72532254027538, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72532254027538 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 7685917 (mod 8388608): B = 72533414801170 (mod 79164837199872), clock 43, endpoint 776313554591 + 847288609443 z. -/
def route1661 : Chain :=
  ⟨⟨72533414801170, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72533414801170 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 7686109 (mod 8388608): B = 72535226740498 (mod 79164837199872), clock 43, endpoint 258777649163 + 282429536481 z. -/
def route1662 : Chain :=
  ⟨⟨72535226740498, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72535226740498 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 7686226 (mod 8388608): B = 72536330891026 (mod 79164837199872), clock 43, endpoint 776344765034 + 847288609443 z. -/
def route1663 : Chain :=
  ⟨⟨72536330891026, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72536330891026 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 7686387 (mod 8388608): B = 72537850277650 (mod 79164837199872), clock 43, endpoint 258787008929 + 282429536481 z. -/
def route1664 : Chain :=
  ⟨⟨72537850277650, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72537850277650 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 7686571 (mod 8388608): B = 72539586719506 (mod 79164837199872), clock 43, endpoint 86264401295 + 94143178827 z. -/
def route1665 : Chain :=
  ⟨⟨72539586719506, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72539586719506 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 7686707 (mod 8388608): B = 72540870176530 (mod 79164837199872), clock 43, endpoint 28755309197 + 31381059609 z. -/
def route1666 : Chain :=
  ⟨⟨72540870176530, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72540870176530 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 7687058 (mod 8388608): B = 72544182628114 (mod 79164837199872), clock 43, endpoint 86269866770 + 94143178827 z. -/
def route1667 : Chain :=
  ⟨⟨72544182628114, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72544182628114 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 7687126 (mod 8388608): B = 72544824356626 (mod 79164837199872), clock 43, endpoint 86270629916 + 94143178827 z. -/
def route1668 : Chain :=
  ⟨⟨72544824356626, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72544824356626 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 7687230 (mod 8388608): B = 72545805823762 (mod 79164837199872), clock 43, endpoint 86271797081 + 94143178827 z. -/
def route1669 : Chain :=
  ⟨⟨72545805823762, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72545805823762 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 7687634 (mod 8388608): B = 72549618446098 (mod 79164837199872), clock 43, endpoint 776486979614 + 847288609443 z. -/
def route1670 : Chain :=
  ⟨⟨72549618446098, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72549618446098 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 7687847 (mod 8388608): B = 72551628566290 (mod 79164837199872), clock 43, endpoint 28759573838 + 31381059609 z. -/
def route1671 : Chain :=
  ⟨⟨72551628566290, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72551628566290 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 7687924 (mod 8388608): B = 72552355229458 (mod 79164837199872), clock 43, endpoint 776516270969 + 847288609443 z. -/
def route1672 : Chain :=
  ⟨⟨72552355229458, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72552355229458 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 7687930 (mod 8388608): B = 72552411852562 (mod 79164837199872), clock 43, endpoint 86279653001 + 94143178827 z. -/
def route1673 : Chain :=
  ⟨⟨72552411852562, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72552411852562 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 7688174 (mod 8388608): B = 72554714525458 (mod 79164837199872), clock 43, endpoint 258847174046 + 282429536481 z. -/
def route1674 : Chain :=
  ⟨⟨72554714525458, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72554714525458 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 7688344 (mod 8388608): B = 72556318846738 (mod 79164837199872), clock 43, endpoint 86284299215 + 94143178827 z. -/
def route1675 : Chain :=
  ⟨⟨72556318846738, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72556318846738 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 7688832 (mod 8388608): B = 72560924192530 (mod 79164837199872), clock 43, endpoint 86289775913 + 94143178827 z. -/
def route1676 : Chain :=
  ⟨⟨72560924192530, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72560924192530 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 7689057 (mod 8388608): B = 72563047558930 (mod 79164837199872), clock 43, endpoint 258876903089 + 282429536481 z. -/
def route1677 : Chain :=
  ⟨⟨72563047558930, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72563047558930 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 7689284 (mod 8388608): B = 72565189799698 (mod 79164837199872), clock 43, endpoint 86294848592 + 94143178827 z. -/
def route1678 : Chain :=
  ⟨⟨72565189799698, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72565189799698 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 7689439 (mod 8388608): B = 72566652563218 (mod 79164837199872), clock 43, endpoint 2330007879152 + 2541865828329 z. -/
def route1679 : Chain :=
  ⟨⟨72566652563218, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72566652563218 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 7689444 (mod 8388608): B = 72566699749138 (mod 79164837199872), clock 43, endpoint 776669798072 + 847288609443 z. -/
def route1680 : Chain :=
  ⟨⟨72566699749138, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72566699749138 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 7689788 (mod 8388608): B = 72569946140434 (mod 79164837199872), clock 43, endpoint 776704543679 + 847288609443 z. -/
def route1681 : Chain :=
  ⟨⟨72569946140434, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72569946140434 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 7689841 (mod 8388608): B = 72570446311186 (mod 79164837199872), clock 43, endpoint 86301099659 + 94143178827 z. -/
def route1682 : Chain :=
  ⟨⟨72570446311186, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72570446311186 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 7689906 (mod 8388608): B = 72571059728146 (mod 79164837199872), clock 43, endpoint 28767276380 + 31381059609 z. -/
def route1683 : Chain :=
  ⟨⟨72571059728146, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72571059728146 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 7690247 (mod 8388608): B = 72574277807890 (mod 79164837199872), clock 43, endpoint 28768552031 + 31381059609 z. -/
def route1684 : Chain :=
  ⟨⟨72574277807890, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72574277807890 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 7690468 (mod 8388608): B = 72576363425554 (mod 79164837199872), clock 43, endpoint 86308136318 + 94143178827 z. -/
def route1685 : Chain :=
  ⟨⟨72576363425554, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72576363425554 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 7690647 (mod 8388608): B = 72578052681490 (mod 79164837199872), clock 43, endpoint 776791306694 + 847288609443 z. -/
def route1686 : Chain :=
  ⟨⟨72578052681490, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72578052681490 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 7690798 (mod 8388608): B = 72579477696274 (mod 79164837199872), clock 43, endpoint 258935519468 + 282429536481 z. -/
def route1687 : Chain :=
  ⟨⟨72579477696274, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72579477696274 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 7690841 (mod 8388608): B = 72579883495186 (mod 79164837199872), clock 43, endpoint 9590258045 + 10460353203 z. -/
def route1688 : Chain :=
  ⟨⟨72579883495186, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72579883495186 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 7690852 (mod 8388608): B = 72579987304210 (mod 79164837199872), clock 43, endpoint 86312445851 + 94143178827 z. -/
def route1689 : Chain :=
  ⟨⟨72579987304210, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72579987304210 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 7690990 (mod 8388608): B = 72581289635602 (mod 79164837199872), clock 43, endpoint 86313994589 + 94143178827 z. -/
def route1690 : Chain :=
  ⟨⟨72581289635602, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72581289635602 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 7691495 (mod 8388608): B = 72586055413522 (mod 79164837199872), clock 43, endpoint 258958986221 + 282429536481 z. -/
def route1691 : Chain :=
  ⟨⟨72586055413522, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72586055413522 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 7692020 (mod 8388608): B = 72591009935122 (mod 79164837199872), clock 43, endpoint 776929986110 + 847288609443 z. -/
def route1692 : Chain :=
  ⟨⟨72591009935122, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72591009935122 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 7692523 (mod 8388608): B = 72595756838674 (mod 79164837199872), clock 43, endpoint 86331199052 + 94143178827 z. -/
def route1693 : Chain :=
  ⟨⟨72595756838674, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72595756838674 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 7692540 (mod 8388608): B = 72595917270802 (mod 79164837199872), clock 43, endpoint 2330947525619 + 2541865828329 z. -/
def route1694 : Chain :=
  ⟨⟨72595917270802, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72595917270802 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 7692590 (mod 8388608): B = 72596389130002 (mod 79164837199872), clock 43, endpoint 776987558777 + 847288609443 z. -/
def route1695 : Chain :=
  ⟨⟨72596389130002, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72596389130002 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 7692731 (mod 8388608): B = 72597719772946 (mod 79164837199872), clock 43, endpoint 86333533382 + 94143178827 z. -/
def route1696 : Chain :=
  ⟨⟨72597719772946, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72597719772946 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 7693148 (mod 8388608): B = 72601655078674 (mod 79164837199872), clock 43, endpoint 86338213265 + 94143178827 z. -/
def route1697 : Chain :=
  ⟨⟨72601655078674, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72601655078674 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 7693195 (mod 8388608): B = 72602098626322 (mod 79164837199872), clock 43, endpoint 86338740734 + 94143178827 z. -/
def route1698 : Chain :=
  ⟨⟨72602098626322, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72602098626322 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 7694119 (mod 8388608): B = 72610818584338 (mod 79164837199872), clock 43, endpoint 259047331640 + 282429536481 z. -/
def route1699 : Chain :=
  ⟨⟨72610818584338, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72610818584338 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 7694150 (mod 8388608): B = 72611111137042 (mod 79164837199872), clock 43, endpoint 259048375355 + 282429536481 z. -/
def route1700 : Chain :=
  ⟨⟨72611111137042, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72611111137042 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 7694678 (mod 8388608): B = 72616093970194 (mod 79164837199872), clock 43, endpoint 777198456533 + 847288609443 z. -/
def route1701 : Chain :=
  ⟨⟨72616093970194, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72616093970194 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 7694913 (mod 8388608): B = 72618311708434 (mod 79164837199872), clock 43, endpoint 28786007135 + 31381059609 z. -/
def route1702 : Chain :=
  ⟨⟨72618311708434, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72618311708434 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 7694979 (mod 8388608): B = 72618934562578 (mod 79164837199872), clock 43, endpoint 777228858938 + 847288609443 z. -/
def route1703 : Chain :=
  ⟨⟨72618934562578, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72618934562578 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 7695951 (mod 8388608): B = 72628107505426 (mod 79164837199872), clock 43, endpoint 259109011829 + 282429536481 z. -/
def route1704 : Chain :=
  ⟨⟨72628107505426, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72628107505426 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 7696141 (mod 8388608): B = 72629900570386 (mod 79164837199872), clock 43, endpoint 28790600978 + 31381059609 z. -/
def route1705 : Chain :=
  ⟨⟨72629900570386, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72629900570386 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 7696298 (mod 8388608): B = 72631382208274 (mod 79164837199872), clock 43, endpoint 259120694702 + 282429536481 z. -/
def route1706 : Chain :=
  ⟨⟨72631382208274, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72631382208274 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 7696343 (mod 8388608): B = 72631806881554 (mod 79164837199872), clock 43, endpoint 259122209771 + 282429536481 z. -/
def route1707 : Chain :=
  ⟨⟨72631806881554, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72631806881554 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 7696799 (mod 8388608): B = 72636110237458 (mod 79164837199872), clock 43, endpoint 9597687500 + 10460353203 z. -/
def route1708 : Chain :=
  ⟨⟨72636110237458, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72636110237458 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 7697596 (mod 8388608): B = 72643631673106 (mod 79164837199872), clock 43, endpoint 259164396056 + 282429536481 z. -/
def route1709 : Chain :=
  ⟨⟨72643631673106, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72643631673106 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 7697840 (mod 8388608): B = 72645934346002 (mod 79164837199872), clock 43, endpoint 259172611103 + 282429536481 z. -/
def route1710 : Chain :=
  ⟨⟨72645934346002, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72645934346002 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 7697917 (mod 8388608): B = 72646661009170 (mod 79164837199872), clock 43, endpoint 28797244841 + 31381059609 z. -/
def route1711 : Chain :=
  ⟨⟨72646661009170, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72646661009170 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 7698045 (mod 8388608): B = 72647868968722 (mod 79164837199872), clock 43, endpoint 28797723677 + 31381059609 z. -/
def route1712 : Chain :=
  ⟨⟨72647868968722, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72647868968722 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 7698255 (mod 8388608): B = 72649850777362 (mod 79164837199872), clock 43, endpoint 28798509269 + 31381059609 z. -/
def route1713 : Chain :=
  ⟨⟨72649850777362, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72649850777362 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 7698441 (mod 8388608): B = 72651606093586 (mod 79164837199872), clock 43, endpoint 9599735027 + 10460353203 z. -/
def route1714 : Chain :=
  ⟨⟨72651606093586, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72651606093586 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 7698479 (mod 8388608): B = 72651964706578 (mod 79164837199872), clock 43, endpoint 9599782412 + 10460353203 z. -/
def route1715 : Chain :=
  ⟨⟨72651964706578, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72651964706578 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 7698820 (mod 8388608): B = 72655182786322 (mod 79164837199872), clock 43, endpoint 777616817888 + 847288609443 z. -/
def route1716 : Chain :=
  ⟨⟨72655182786322, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72655182786322 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 7699293 (mod 8388608): B = 72659646574354 (mod 79164837199872), clock 43, endpoint 259221531035 + 282429536481 z. -/
def route1717 : Chain :=
  ⟨⟨72659646574354, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72659646574354 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 7699934 (mod 8388608): B = 72665695809298 (mod 79164837199872), clock 43, endpoint 777729337094 + 847288609443 z. -/
def route1718 : Chain :=
  ⟨⟨72665695809298, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72665695809298 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 7700216 (mod 8388608): B = 72668357095186 (mod 79164837199872), clock 43, endpoint 86417535602 + 94143178827 z. -/
def route1719 : Chain :=
  ⟨⟨72668357095186, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72668357095186 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 7700321 (mod 8388608): B = 72669347999506 (mod 79164837199872), clock 43, endpoint 86418713990 + 94143178827 z. -/
def route1720 : Chain :=
  ⟨⟨72669347999506, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72669347999506 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 7700590 (mod 8388608): B = 72671886602002 (mod 79164837199872), clock 43, endpoint 259265198720 + 282429536481 z. -/
def route1721 : Chain :=
  ⟨⟨72671886602002, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72671886602002 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 7700906 (mod 8388608): B = 72674868752146 (mod 79164837199872), clock 43, endpoint 28808426432 + 31381059609 z. -/
def route1722 : Chain :=
  ⟨⟨72674868752146, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72674868752146 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 7700962 (mod 8388608): B = 72675397234450 (mod 79164837199872), clock 43, endpoint 259277723300 + 282429536481 z. -/
def route1723 : Chain :=
  ⟨⟨72675397234450, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72675397234450 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 7701345 (mod 8388608): B = 72679011675922 (mod 79164837199872), clock 43, endpoint 259290618230 + 282429536481 z. -/
def route1724 : Chain :=
  ⟨⟨72679011675922, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72679011675922 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 7701387 (mod 8388608): B = 72679408037650 (mod 79164837199872), clock 43, endpoint 28810225811 + 31381059609 z. -/
def route1725 : Chain :=
  ⟨⟨72679408037650, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72679408037650 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 7701887 (mod 8388608): B = 72684126629650 (mod 79164837199872), clock 43, endpoint 86436288803 + 94143178827 z. -/
def route1726 : Chain :=
  ⟨⟨72684126629650, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72684126629650 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 7702530 (mod 8388608): B = 72690194738962 (mod 79164837199872), clock 43, endpoint 259330515077 + 282429536481 z. -/
def route1727 : Chain :=
  ⟨⟨72690194738962, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72690194738962 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 7703468 (mod 8388608): B = 72699046817554 (mod 79164837199872), clock 43, endpoint 259362095870 + 282429536481 z. -/
def route1728 : Chain :=
  ⟨⟨72699046817554, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72699046817554 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 7704390 (mod 8388608): B = 72707747901202 (mod 79164837199872), clock 43, endpoint 778179413918 + 847288609443 z. -/
def route1729 : Chain :=
  ⟨⟨72707747901202, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72707747901202 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 7704436 (mod 8388608): B = 72708182011666 (mod 79164837199872), clock 43, endpoint 778184060132 + 847288609443 z. -/
def route1730 : Chain :=
  ⟨⟨72708182011666, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72708182011666 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 7704628 (mod 8388608): B = 72709993950994 (mod 79164837199872), clock 43, endpoint 259401151010 + 282429536481 z. -/
def route1731 : Chain :=
  ⟨⟨72709993950994, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72709993950994 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 7704632 (mod 8388608): B = 72710031699730 (mod 79164837199872), clock 43, endpoint 259401285683 + 282429536481 z. -/
def route1732 : Chain :=
  ⟨⟨72710031699730, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72710031699730 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 7704815 (mod 8388608): B = 72711758704402 (mod 79164837199872), clock 43, endpoint 259407446969 + 282429536481 z. -/
def route1733 : Chain :=
  ⟨⟨72711758704402, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72711758704402 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 7704834 (mod 8388608): B = 72711938010898 (mod 79164837199872), clock 43, endpoint 28823120741 + 31381059609 z. -/
def route1734 : Chain :=
  ⟨⟨72711938010898, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72711938010898 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 7704898 (mod 8388608): B = 72712541990674 (mod 79164837199872), clock 43, endpoint 259410241433 + 282429536481 z. -/
def route1735 : Chain :=
  ⟨⟨72712541990674, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72712541990674 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 7704991 (mod 8388608): B = 72713419648786 (mod 79164837199872), clock 43, endpoint 9607902689 + 10460353203 z. -/
def route1736 : Chain :=
  ⟨⟨72713419648786, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72713419648786 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 7705024 (mod 8388608): B = 72713731075858 (mod 79164837199872), clock 43, endpoint 778243450880 + 847288609443 z. -/
def route1737 : Chain :=
  ⟨⟨72713731075858, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72713731075858 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 7705156 (mod 8388608): B = 72714976784146 (mod 79164837199872), clock 43, endpoint 778256783498 + 847288609443 z. -/
def route1738 : Chain :=
  ⟨⟨72714976784146, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72714976784146 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 7705383 (mod 8388608): B = 72717119024914 (mod 79164837199872), clock 43, endpoint 259426570520 + 282429536481 z. -/
def route1739 : Chain :=
  ⟨⟨72717119024914, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72717119024914 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 7705437 (mod 8388608): B = 72717628632850 (mod 79164837199872), clock 43, endpoint 86476129535 + 94143178827 z. -/
def route1740 : Chain :=
  ⟨⟨72717628632850, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72717628632850 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 7705492 (mod 8388608): B = 72718147677970 (mod 79164837199872), clock 43, endpoint 778290721067 + 847288609443 z. -/
def route1741 : Chain :=
  ⟨⟨72718147677970, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72718147677970 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 7705870 (mod 8388608): B = 72721714933522 (mod 79164837199872), clock 43, endpoint 259442966945 + 282429536481 z. -/
def route1742 : Chain :=
  ⟨⟨72721714933522, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72721714933522 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 7706123 (mod 8388608): B = 72724102541074 (mod 79164837199872), clock 43, endpoint 28827942779 + 31381059609 z. -/
def route1743 : Chain :=
  ⟨⟨72724102541074, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72724102541074 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 7706311 (mod 8388608): B = 72725876731666 (mod 79164837199872), clock 43, endpoint 86485938212 + 94143178827 z. -/
def route1744 : Chain :=
  ⟨⟨72725876731666, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72725876731666 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 7706450 (mod 8388608): B = 72727188500242 (mod 79164837199872), clock 43, endpoint 259462494515 + 282429536481 z. -/
def route1745 : Chain :=
  ⟨⟨72727188500242, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72727188500242 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 7706569 (mod 8388608): B = 72728311525138 (mod 79164837199872), clock 43, endpoint 259466501036 + 282429536481 z. -/
def route1746 : Chain :=
  ⟨⟨72728311525138, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72728311525138 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 7706620 (mod 8388608): B = 72728792821522 (mod 79164837199872), clock 43, endpoint 86489406038 + 94143178827 z. -/
def route1747 : Chain :=
  ⟨⟨72728792821522, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72728792821522 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 7706729 (mod 8388608): B = 72729821474578 (mod 79164837199872), clock 43, endpoint 9610069925 + 10460353203 z. -/
def route1748 : Chain :=
  ⟨⟨72729821474578, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72729821474578 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 7706759 (mod 8388608): B = 72730104590098 (mod 79164837199872), clock 43, endpoint 28830322001 + 31381059609 z. -/
def route1749 : Chain :=
  ⟨⟨72730104590098, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72730104590098 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 7706798 (mod 8388608): B = 72730472640274 (mod 79164837199872), clock 43, endpoint 86491403687 + 94143178827 z. -/
def route1750 : Chain :=
  ⟨⟨72730472640274, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72730472640274 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 7706811 (mod 8388608): B = 72730595323666 (mod 79164837199872), clock 43, endpoint 259474648745 + 282429536481 z. -/
def route1751 : Chain :=
  ⟨⟨72730595323666, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72730595323666 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 7706812 (mod 8388608): B = 72730604760850 (mod 79164837199872), clock 43, endpoint 778424047235 + 847288609443 z. -/
def route1752 : Chain :=
  ⟨⟨72730604760850, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72730604760850 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 7707307 (mod 8388608): B = 72735276166930 (mod 79164837199872), clock 43, endpoint 28832372021 + 31381059609 z. -/
def route1753 : Chain :=
  ⟨⟨72735276166930, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72735276166930 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 7708481 (mod 8388608): B = 72746355420946 (mod 79164837199872), clock 43, endpoint 259530874679 + 282429536481 z. -/
def route1754 : Chain :=
  ⟨⟨72746355420946, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72746355420946 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 7708525 (mod 8388608): B = 72746770657042 (mod 79164837199872), clock 43, endpoint 9612309485 + 10460353203 z. -/
def route1755 : Chain :=
  ⟨⟨72746770657042, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72746770657042 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 7708593 (mod 8388608): B = 72747412385554 (mod 79164837199872), clock 43, endpoint 28837182836 + 31381059609 z. -/
def route1756 : Chain :=
  ⟨⟨72747412385554, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72747412385554 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 7708779 (mod 8388608): B = 72749167701778 (mod 79164837199872), clock 43, endpoint 86513635937 + 94143178827 z. -/
def route1757 : Chain :=
  ⟨⟨72749167701778, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72749167701778 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 7709163 (mod 8388608): B = 72752791580434 (mod 79164837199872), clock 43, endpoint 86517945470 + 94143178827 z. -/
def route1758 : Chain :=
  ⟨⟨72752791580434, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72752791580434 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 7709371 (mod 8388608): B = 72754754514706 (mod 79164837199872), clock 43, endpoint 86520279800 + 94143178827 z. -/
def route1759 : Chain :=
  ⟨⟨72754754514706, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72754754514706 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 7709537 (mod 8388608): B = 72756321087250 (mod 79164837199872), clock 43, endpoint 259566428324 + 282429536481 z. -/
def route1760 : Chain :=
  ⟨⟨72756321087250, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72756321087250 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 7709755 (mod 8388608): B = 72758378393362 (mod 79164837199872), clock 43, endpoint 86524589333 + 94143178827 z. -/
def route1761 : Chain :=
  ⟨⟨72758378393362, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72758378393362 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 7709986 (mod 8388608): B = 72760558382866 (mod 79164837199872), clock 43, endpoint 9614131310 + 10460353203 z. -/
def route1762 : Chain :=
  ⟨⟨72760558382866, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72760558382866 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 7710035 (mod 8388608): B = 72761020804882 (mod 79164837199872), clock 43, endpoint 86527731701 + 94143178827 z. -/
def route1763 : Chain :=
  ⟨⟨72761020804882, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72761020804882 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 7710121 (mod 8388608): B = 72761832402706 (mod 79164837199872), clock 43, endpoint 259586090570 + 282429536481 z. -/
def route1764 : Chain :=
  ⟨⟨72761832402706, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72761832402706 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 7710163 (mod 8388608): B = 72762228764434 (mod 79164837199872), clock 43, endpoint 259587504632 + 282429536481 z. -/
def route1765 : Chain :=
  ⟨⟨72762228764434, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72762228764434 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 7710691 (mod 8388608): B = 72767211597586 (mod 79164837199872), clock 43, endpoint 778815844364 + 847288609443 z. -/
def route1766 : Chain :=
  ⟨⟨72767211597586, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72767211597586 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 7711476 (mod 8388608): B = 72774619787026 (mod 79164837199872), clock 43, endpoint 2336685399092 + 2541865828329 z. -/
def route1767 : Chain :=
  ⟨⟨72774619787026, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72774619787026 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 7711486 (mod 8388608): B = 72774714158866 (mod 79164837199872), clock 43, endpoint 259632047693 + 282429536481 z. -/
def route1768 : Chain :=
  ⟨⟨72774714158866, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72774714158866 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 7711932 (mod 8388608): B = 72778923142930 (mod 79164837199872), clock 43, endpoint 778941191162 + 847288609443 z. -/
def route1769 : Chain :=
  ⟨⟨72778923142930, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72778923142930 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 7712250 (mod 8388608): B = 72781924167442 (mod 79164837199872), clock 43, endpoint 259657770224 + 282429536481 z. -/
def route1770 : Chain :=
  ⟨⟨72781924167442, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72781924167442 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 7712393 (mod 8388608): B = 72783273684754 (mod 79164837199872), clock 43, endpoint 28851398309 + 31381059609 z. -/
def route1771 : Chain :=
  ⟨⟨72783273684754, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72783273684754 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 7712503 (mod 8388608): B = 72784311774994 (mod 79164837199872), clock 43, endpoint 86555429426 + 94143178827 z. -/
def route1772 : Chain :=
  ⟨⟨72784311774994, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72784311774994 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 7712712 (mod 8388608): B = 72786284146450 (mod 79164837199872), clock 43, endpoint 86557774979 + 94143178827 z. -/
def route1773 : Chain :=
  ⟨⟨72786284146450, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72786284146450 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 7712985 (mod 8388608): B = 72788860497682 (mod 79164837199872), clock 43, endpoint 28853612930 + 31381059609 z. -/
def route1774 : Chain :=
  ⟨⟨72788860497682, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72788860497682 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 7713415 (mod 8388608): B = 72792918486802 (mod 79164837199872), clock 43, endpoint 86565664568 + 94143178827 z. -/
def route1775 : Chain :=
  ⟨⟨72792918486802, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72792918486802 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 7713584 (mod 8388608): B = 72794513370898 (mod 79164837199872), clock 43, endpoint 86567561210 + 94143178827 z. -/
def route1776 : Chain :=
  ⟨⟨72794513370898, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72794513370898 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 7714141 (mod 8388608): B = 72799769882386 (mod 79164837199872), clock 43, endpoint 86573812277 + 94143178827 z. -/
def route1777 : Chain :=
  ⟨⟨72799769882386, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72799769882386 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 7714163 (mod 8388608): B = 72799977500434 (mod 79164837199872), clock 43, endpoint 28858019726 + 31381059609 z. -/
def route1778 : Chain :=
  ⟨⟨72799977500434, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72799977500434 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 7714244 (mod 8388608): B = 72800741912338 (mod 79164837199872), clock 43, endpoint 86574968219 + 94143178827 z. -/
def route1779 : Chain :=
  ⟨⟨72800741912338, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72800741912338 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 7714619 (mod 8388608): B = 72804280856338 (mod 79164837199872), clock 43, endpoint 259737530240 + 282429536481 z. -/
def route1780 : Chain :=
  ⟨⟨72804280856338, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72804280856338 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 7714868 (mod 8388608): B = 72806630715154 (mod 79164837199872), clock 43, endpoint 779237740883 + 847288609443 z. -/
def route1781 : Chain :=
  ⟨⟨72806630715154, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72806630715154 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 7715251 (mod 8388608): B = 72810245156626 (mod 79164837199872), clock 43, endpoint 779276425673 + 847288609443 z. -/
def route1782 : Chain :=
  ⟨⟨72810245156626, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72810245156626 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 7715428 (mod 8388608): B = 72811915538194 (mod 79164837199872), clock 43, endpoint 86588255945 + 94143178827 z. -/
def route1783 : Chain :=
  ⟨⟨72811915538194, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72811915538194 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 7715950 (mod 8388608): B = 72816841748242 (mod 79164837199872), clock 43, endpoint 86594114216 + 94143178827 z. -/
def route1784 : Chain :=
  ⟨⟨72816841748242, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72816841748242 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 7716057 (mod 8388608): B = 72817851526930 (mod 79164837199872), clock 43, endpoint 86595315050 + 94143178827 z. -/
def route1785 : Chain :=
  ⟨⟨72817851526930, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72817851526930 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 7716129 (mod 8388608): B = 72818531004178 (mod 79164837199872), clock 43, endpoint 779365107776 + 847288609443 z. -/
def route1786 : Chain :=
  ⟨⟨72818531004178, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72818531004178 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 7716592 (mod 8388608): B = 72822900420370 (mod 79164837199872), clock 43, endpoint 259803957647 + 282429536481 z. -/
def route1787 : Chain :=
  ⟨⟨72822900420370, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72822900420370 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 7716814 (mod 8388608): B = 72824995475218 (mod 79164837199872), clock 43, endpoint 28867936889 + 31381059609 z. -/
def route1788 : Chain :=
  ⟨⟨72824995475218, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72824995475218 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 7717149 (mod 8388608): B = 72828156931858 (mod 79164837199872), clock 43, endpoint 2338404397634 + 2541865828329 z. -/
def route1789 : Chain :=
  ⟨⟨72828156931858, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72828156931858 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 7717276 (mod 8388608): B = 72829355454226 (mod 79164837199872), clock 43, endpoint 259826986712 + 282429536481 z. -/
def route1790 : Chain :=
  ⟨⟨72829355454226, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72829355454226 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 7717358 (mod 8388608): B = 72830129303314 (mod 79164837199872), clock 43, endpoint 259829747507 + 282429536481 z. -/
def route1791 : Chain :=
  ⟨⟨72830129303314, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72830129303314 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 7717505 (mod 8388608): B = 72831516569362 (mod 79164837199872), clock 43, endpoint 28870521860 + 31381059609 z. -/
def route1792 : Chain :=
  ⟨⟨72831516569362, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72831516569362 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 7718333 (mod 8388608): B = 72839330557714 (mod 79164837199872), clock 43, endpoint 2338763166236 + 2541865828329 z. -/
def route1793 : Chain :=
  ⟨⟨72839330557714, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72839330557714 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 7718368 (mod 8388608): B = 72839660859154 (mod 79164837199872), clock 43, endpoint 259863752414 + 282429536481 z. -/
def route1794 : Chain :=
  ⟨⟨72839660859154, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72839660859154 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 7719152 (mod 8388608): B = 72847059611410 (mod 79164837199872), clock 43, endpoint 86630049434 + 94143178827 z. -/
def route1795 : Chain :=
  ⟨⟨72847059611410, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72847059611410 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 7719698 (mod 8388608): B = 72852212313874 (mod 79164837199872), clock 43, endpoint 28878725684 + 31381059609 z. -/
def route1796 : Chain :=
  ⟨⟨72852212313874, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72852212313874 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 7719814 (mod 8388608): B = 72853307027218 (mod 79164837199872), clock 43, endpoint 86637478889 + 94143178827 z. -/
def route1797 : Chain :=
  ⟨⟨72853307027218, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72853307027218 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 7720178 (mod 8388608): B = 72856742162194 (mod 79164837199872), clock 43, endpoint 259924691900 + 282429536481 z. -/
def route1798 : Chain :=
  ⟨⟨72856742162194, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72856742162194 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 7720233 (mod 8388608): B = 72857261207314 (mod 79164837199872), clock 43, endpoint 86642181218 + 94143178827 z. -/
def route1799 : Chain :=
  ⟨⟨72857261207314, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72857261207314 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 7720475 (mod 8388608): B = 72859545005842 (mod 79164837199872), clock 43, endpoint 86644897121 + 94143178827 z. -/
def route1800 : Chain :=
  ⟨⟨72859545005842, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72859545005842 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 7720676 (mod 8388608): B = 72861441879826 (mod 79164837199872), clock 43, endpoint 259941458675 + 282429536481 z. -/
def route1801 : Chain :=
  ⟨⟨72861441879826, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72861441879826 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 7720836 (mod 8388608): B = 72862951829266 (mod 79164837199872), clock 43, endpoint 779840536772 + 847288609443 z. -/
def route1802 : Chain :=
  ⟨⟨72862951829266, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72862951829266 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 7721153 (mod 8388608): B = 72865943416594 (mod 79164837199872), clock 43, endpoint 259957518419 + 282429536481 z. -/
def route1803 : Chain :=
  ⟨⟨72865943416594, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72865943416594 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 7721309 (mod 8388608): B = 72867415617298 (mod 79164837199872), clock 43, endpoint 779888311985 + 847288609443 z. -/
def route1804 : Chain :=
  ⟨⟨72867415617298, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72867415617298 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 7721578 (mod 8388608): B = 72869954219794 (mod 79164837199872), clock 43, endpoint 9628586201 + 10460353203 z. -/
def route1805 : Chain :=
  ⟨⟨72869954219794, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72869954219794 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 7721837 (mod 8388608): B = 72872398450450 (mod 79164837199872), clock 43, endpoint 86660182496 + 94143178827 z. -/
def route1806 : Chain :=
  ⟨⟨72872398450450, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72872398450450 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 7721939 (mod 8388608): B = 72873361043218 (mod 79164837199872), clock 43, endpoint 86661327215 + 94143178827 z. -/
def route1807 : Chain :=
  ⟨⟨72873361043218, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72873361043218 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 7722824 (mod 8388608): B = 72881712951058 (mod 79164837199872), clock 43, endpoint 260013778022 + 282429536481 z. -/
def route1808 : Chain :=
  ⟨⟨72881712951058, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72881712951058 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 7723136 (mod 8388608): B = 72884657352466 (mod 79164837199872), clock 43, endpoint 2340218542565 + 2541865828329 z. -/
def route1809 : Chain :=
  ⟨⟨72884657352466, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72884657352466 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 7723348 (mod 8388608): B = 72886658035474 (mod 79164837199872), clock 43, endpoint 2340282781532 + 2541865828329 z. -/
def route1810 : Chain :=
  ⟨⟨72886658035474, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72886658035474 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 7723368 (mod 8388608): B = 72886846779154 (mod 79164837199872), clock 43, endpoint 260032093535 + 282429536481 z. -/
def route1811 : Chain :=
  ⟨⟨72886846779154, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72886846779154 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 7723399 (mod 8388608): B = 72887139331858 (mod 79164837199872), clock 43, endpoint 86677712417 + 94143178827 z. -/
def route1812 : Chain :=
  ⟨⟨72887139331858, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72887139331858 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 7724097 (mod 8388608): B = 72893726486290 (mod 79164837199872), clock 43, endpoint 86685545891 + 94143178827 z. -/
def route1813 : Chain :=
  ⟨⟨72893726486290, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72893726486290 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 7724189 (mod 8388608): B = 72894594707218 (mod 79164837199872), clock 43, endpoint 28895526128 + 31381059609 z. -/
def route1814 : Chain :=
  ⟨⟨72894594707218, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72894594707218 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 7724253 (mod 8388608): B = 72895198686994 (mod 79164837199872), clock 43, endpoint 260061889916 + 282429536481 z. -/
def route1815 : Chain :=
  ⟨⟨72895198686994, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72895198686994 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 7724270 (mod 8388608): B = 72895359119122 (mod 79164837199872), clock 43, endpoint 86687487425 + 94143178827 z. -/
def route1816 : Chain :=
  ⟨⟨72895359119122, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72895359119122 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 7724538 (mod 8388608): B = 72897888284434 (mod 79164837199872), clock 43, endpoint 9632277236 + 10460353203 z. -/
def route1817 : Chain :=
  ⟨⟨72897888284434, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72897888284434 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 7724784 (mod 8388608): B = 72900209831698 (mod 79164837199872), clock 43, endpoint 260079767741 + 282429536481 z. -/
def route1818 : Chain :=
  ⟨⟨72900209831698, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72900209831698 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 7724959 (mod 8388608): B = 72901861338898 (mod 79164837199872), clock 43, endpoint 28898406632 + 31381059609 z. -/
def route1819 : Chain :=
  ⟨⟨72901861338898, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72901861338898 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 7725138 (mod 8388608): B = 72903550594834 (mod 79164837199872), clock 43, endpoint 780275058878 + 847288609443 z. -/
def route1820 : Chain :=
  ⟨⟨72903550594834, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72903550594834 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 7725204 (mod 8388608): B = 72904173448978 (mod 79164837199872), clock 43, endpoint 780281725184 + 847288609443 z. -/
def route1821 : Chain :=
  ⟨⟨72904173448978, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72904173448978 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 7725373 (mod 8388608): B = 72905768333074 (mod 79164837199872), clock 43, endpoint 28899955370 + 31381059609 z. -/
def route1822 : Chain :=
  ⟨⟨72905768333074, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72905768333074 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 7725678 (mod 8388608): B = 72908646674194 (mod 79164837199872), clock 43, endpoint 260109867134 + 282429536481 z. -/
def route1823 : Chain :=
  ⟨⟨72908646674194, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72908646674194 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 7725822 (mod 8388608): B = 72910005628690 (mod 79164837199872), clock 43, endpoint 780344146073 + 847288609443 z. -/
def route1824 : Chain :=
  ⟨⟨72910005628690, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72910005628690 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 7726258 (mod 8388608): B = 72914120240914 (mod 79164837199872), clock 43, endpoint 86709798236 + 94143178827 z. -/
def route1825 : Chain :=
  ⟨⟨72914120240914, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72914120240914 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 7727439 (mod 8388608): B = 72925265555218 (mod 79164837199872), clock 43, endpoint 86723052293 + 94143178827 z. -/
def route1826 : Chain :=
  ⟨⟨72925265555218, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72925265555218 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 7727632 (mod 8388608): B = 72927086931730 (mod 79164837199872), clock 43, endpoint 780526964531 + 847288609443 z. -/
def route1827 : Chain :=
  ⟨⟨72927086931730, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72927086931730 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 7727836 (mod 8388608): B = 72929012117266 (mod 79164837199872), clock 43, endpoint 260182523162 + 282429536481 z. -/
def route1828 : Chain :=
  ⟨⟨72929012117266, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72929012117266 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 7727913 (mod 8388608): B = 72929738780434 (mod 79164837199872), clock 43, endpoint 28909457291 + 31381059609 z. -/
def route1829 : Chain :=
  ⟨⟨72929738780434, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72929738780434 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 7728034 (mod 8388608): B = 72930880679698 (mod 79164837199872), clock 43, endpoint 86729729825 + 94143178827 z. -/
def route1830 : Chain :=
  ⟨⟨72930880679698, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72930880679698 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 7728254 (mod 8388608): B = 72932956860178 (mod 79164837199872), clock 43, endpoint 260196596480 + 282429536481 z. -/
def route1831 : Chain :=
  ⟨⟨72932956860178, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72932956860178 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 7728498 (mod 8388608): B = 72935259533074 (mod 79164837199872), clock 43, endpoint 260204811527 + 282429536481 z. -/
def route1832 : Chain :=
  ⟨⟨72935259533074, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72935259533074 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 7728623 (mod 8388608): B = 72936439181074 (mod 79164837199872), clock 43, endpoint 86736340019 + 94143178827 z. -/
def route1833 : Chain :=
  ⟨⟨72936439181074, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72936439181074 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 7728682 (mod 8388608): B = 72936995974930 (mod 79164837199872), clock 43, endpoint 9637444685 + 10460353203 z. -/
def route1834 : Chain :=
  ⟨⟨72936995974930, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72936995974930 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 7728798 (mod 8388608): B = 72938090688274 (mod 79164837199872), clock 43, endpoint 2341934207939 + 2541865828329 z. -/
def route1835 : Chain :=
  ⟨⟨72938090688274, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72938090688274 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 7728893 (mod 8388608): B = 72938987220754 (mod 79164837199872), clock 43, endpoint 28913123387 + 31381059609 z. -/
def route1836 : Chain :=
  ⟨⟨72938987220754, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72938987220754 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 7728989 (mod 8388608): B = 72939893190418 (mod 79164837199872), clock 43, endpoint 260221342628 + 282429536481 z. -/
def route1837 : Chain :=
  ⟨⟨72939893190418, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72939893190418 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 7729485 (mod 8388608): B = 72944574033682 (mod 79164837199872), clock 43, endpoint 28915338008 + 31381059609 z. -/
def route1838 : Chain :=
  ⟨⟨72944574033682, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72944574033682 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 7729559 (mod 8388608): B = 72945272385298 (mod 79164837199872), clock 43, endpoint 780721600538 + 847288609443 z. -/
def route1839 : Chain :=
  ⟨⟨72945272385298, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72945272385298 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 7729739 (mod 8388608): B = 72946971078418 (mod 79164837199872), clock 43, endpoint 260246593793 + 282429536481 z. -/
def route1840 : Chain :=
  ⟨⟨72946971078418, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72946971078418 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 7730134 (mod 8388608): B = 72950698766098 (mod 79164837199872), clock 43, endpoint 260259892742 + 282429536481 z. -/
def route1841 : Chain :=
  ⟨⟨72950698766098, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72950698766098 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 7730240 (mod 8388608): B = 72951699107602 (mod 79164837199872), clock 43, endpoint 260263461575 + 282429536481 z. -/
def route1842 : Chain :=
  ⟨⟨72951699107602, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72951699107602 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 7730333 (mod 8388608): B = 72952576765714 (mod 79164837199872), clock 43, endpoint 9639503435 + 10460353203 z. -/
def route1843 : Chain :=
  ⟨⟨72952576765714, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72952576765714 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 7730482 (mod 8388608): B = 72953982906130 (mod 79164837199872), clock 43, endpoint 260271609284 + 282429536481 z. -/
def route1844 : Chain :=
  ⟨⟨72953982906130, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72953982906130 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 7731959 (mod 8388608): B = 72967921626898 (mod 79164837199872), clock 43, endpoint 260321337251 + 282429536481 z. -/
def route1845 : Chain :=
  ⟨⟨72967921626898, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72967921626898 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 7732212 (mod 8388608): B = 72970309234450 (mod 79164837199872), clock 43, endpoint 2342968697801 + 2541865828329 z. -/
def route1846 : Chain :=
  ⟨⟨72970309234450, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72970309234450 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 7732242 (mod 8388608): B = 72970592349970 (mod 79164837199872), clock 43, endpoint 86776955120 + 94143178827 z. -/
def route1847 : Chain :=
  ⟨⟨72970592349970, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72970592349970 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 7732455 (mod 8388608): B = 72972602470162 (mod 79164837199872), clock 43, endpoint 86779345565 + 94143178827 z. -/
def route1848 : Chain :=
  ⟨⟨72972602470162, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72972602470162 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 7732919 (mod 8388608): B = 72976981323538 (mod 79164837199872), clock 43, endpoint 260353658747 + 282429536481 z. -/
def route1849 : Chain :=
  ⟨⟨72976981323538, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72976981323538 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 7732926 (mod 8388608): B = 72977047383826 (mod 79164837199872), clock 43, endpoint 28928210492 + 31381059609 z. -/
def route1850 : Chain :=
  ⟨⟨72977047383826, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72977047383826 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 7732961 (mod 8388608): B = 72977377685266 (mod 79164837199872), clock 43, endpoint 28928341424 + 31381059609 z. -/
def route1851 : Chain :=
  ⟨⟨72977377685266, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72977377685266 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 7732971 (mod 8388608): B = 72977472057106 (mod 79164837199872), clock 43, endpoint 781066228484 + 847288609443 z. -/
def route1852 : Chain :=
  ⟨⟨72977472057106, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72977472057106 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 7733179 (mod 8388608): B = 72979434991378 (mod 79164837199872), clock 43, endpoint 781087237454 + 847288609443 z. -/
def route1853 : Chain :=
  ⟨⟨72979434991378, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72979434991378 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 7733371 (mod 8388608): B = 72981246930706 (mod 79164837199872), clock 43, endpoint 260368876784 + 282429536481 z. -/
def route1854 : Chain :=
  ⟨⟨72981246930706, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72981246930706 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 7733418 (mod 8388608): B = 72981690478354 (mod 79164837199872), clock 43, endpoint 260370459191 + 282429536481 z. -/
def route1855 : Chain :=
  ⟨⟨72981690478354, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72981690478354 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 7734221 (mod 8388608): B = 72989268537106 (mod 79164837199872), clock 43, endpoint 28933054976 + 31381059609 z. -/
def route1856 : Chain :=
  ⟨⟨72989268537106, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72989268537106 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 7735399 (mod 8388608): B = 73000385539858 (mod 79164837199872), clock 43, endpoint 28937461772 + 31381059609 z. -/
def route1857 : Chain :=
  ⟨⟨73000385539858, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73000385539858 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 7735952 (mod 8388608): B = 73005604302610 (mod 79164837199872), clock 43, endpoint 781367323412 + 847288609443 z. -/
def route1858 : Chain :=
  ⟨⟨73005604302610, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73005604302610 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 7735991 (mod 8388608): B = 73005972352786 (mod 79164837199872), clock 43, endpoint 28939676393 + 31381059609 z. -/
def route1859 : Chain :=
  ⟨⟨73005972352786, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73005972352786 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 7736131 (mod 8388608): B = 73007293558546 (mod 79164837199872), clock 43, endpoint 781385403248 + 847288609443 z. -/
def route1860 : Chain :=
  ⟨⟨73007293558546, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73007293558546 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 7736198 (mod 8388608): B = 73007925849874 (mod 79164837199872), clock 43, endpoint 28940450762 + 31381059609 z. -/
def route1861 : Chain :=
  ⟨⟨73007925849874, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73007925849874 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 7736219 (mod 8388608): B = 73008124030738 (mod 79164837199872), clock 43, endpoint 781394291660 + 847288609443 z. -/
def route1862 : Chain :=
  ⟨⟨73008124030738, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73008124030738 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 7736572 (mod 8388608): B = 73011455356690 (mod 79164837199872), clock 43, endpoint 781429946309 + 847288609443 z. -/
def route1863 : Chain :=
  ⟨⟨73011455356690, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73011455356690 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 7736574 (mod 8388608): B = 73011474231058 (mod 79164837199872), clock 43, endpoint 260476716107 + 282429536481 z. -/
def route1864 : Chain :=
  ⟨⟨73011474231058, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73011474231058 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 7736767 (mod 8388608): B = 73013295607570 (mod 79164837199872), clock 43, endpoint 86827738025 + 94143178827 z. -/
def route1865 : Chain :=
  ⟨⟨73013295607570, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73013295607570 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 7737600 (mod 8388608): B = 73021156781842 (mod 79164837199872), clock 43, endpoint 781533779114 + 847288609443 z. -/
def route1866 : Chain :=
  ⟨⟨73021156781842, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73021156781842 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 7737619 (mod 8388608): B = 73021336088338 (mod 79164837199872), clock 43, endpoint 781535698202 + 847288609443 z. -/
def route1867 : Chain :=
  ⟨⟨73021336088338, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73021336088338 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 7737686 (mod 8388608): B = 73021968379666 (mod 79164837199872), clock 43, endpoint 781542465515 + 847288609443 z. -/
def route1868 : Chain :=
  ⟨⟨73021968379666, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73021968379666 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 7737882 (mod 8388608): B = 73023818067730 (mod 79164837199872), clock 43, endpoint 86840251382 + 94143178827 z. -/
def route1869 : Chain :=
  ⟨⟨73023818067730, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73023818067730 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 7737984 (mod 8388608): B = 73024780660498 (mod 79164837199872), clock 43, endpoint 781572564911 + 847288609443 z. -/
def route1870 : Chain :=
  ⟨⟨73024780660498, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73024780660498 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 7738172 (mod 8388608): B = 73026554851090 (mod 79164837199872), clock 43, endpoint 781591553786 + 847288609443 z. -/
def route1871 : Chain :=
  ⟨⟨73026554851090, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73026554851090 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 7738350 (mod 8388608): B = 73028234669842 (mod 79164837199872), clock 43, endpoint 260536510874 + 282429536481 z. -/
def route1872 : Chain :=
  ⟨⟨73028234669842, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73028234669842 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 7738642 (mod 8388608): B = 73030990327570 (mod 79164837199872), clock 43, endpoint 28949593556 + 31381059609 z. -/
def route1873 : Chain :=
  ⟨⟨73030990327570, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73030990327570 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 7738674 (mod 8388608): B = 73031292317458 (mod 79164837199872), clock 43, endpoint 260547419378 + 282429536481 z. -/
def route1874 : Chain :=
  ⟨⟨73031292317458, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73031292317458 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 7738717 (mod 8388608): B = 73031698116370 (mod 79164837199872), clock 43, endpoint 86849622371 + 94143178827 z. -/
def route1875 : Chain :=
  ⟨⟨73031698116370, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73031698116370 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 7738857 (mod 8388608): B = 73033019322130 (mod 79164837199872), clock 43, endpoint 86851193555 + 94143178827 z. -/
def route1876 : Chain :=
  ⟨⟨73033019322130, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73033019322130 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 7738974 (mod 8388608): B = 73034123472658 (mod 79164837199872), clock 43, endpoint 781672559534 + 847288609443 z. -/
def route1877 : Chain :=
  ⟨⟨73034123472658, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73034123472658 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 7739134 (mod 8388608): B = 73035633422098 (mod 79164837199872), clock 43, endpoint 86854302254 + 94143178827 z. -/
def route1878 : Chain :=
  ⟨⟨73035633422098, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73035633422098 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 7739324 (mod 8388608): B = 73037426487058 (mod 79164837199872), clock 43, endpoint 260569303724 + 282429536481 z. -/
def route1879 : Chain :=
  ⟨⟨73037426487058, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73037426487058 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 7739460 (mod 8388608): B = 73038709944082 (mod 79164837199872), clock 43, endpoint 781721647805 + 847288609443 z. -/
def route1880 : Chain :=
  ⟨⟨73038709944082, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73038709944082 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 7739521 (mod 8388608): B = 73039285612306 (mod 79164837199872), clock 43, endpoint 86858645456 + 94143178827 z. -/
def route1881 : Chain :=
  ⟨⟨73039285612306, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73039285612306 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 7739544 (mod 8388608): B = 73039502667538 (mod 79164837199872), clock 43, endpoint 260576710733 + 282429536481 z. -/
def route1882 : Chain :=
  ⟨⟨73039502667538, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73039502667538 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 7739726 (mod 8388608): B = 73041220235026 (mod 79164837199872), clock 43, endpoint 86860946117 + 94143178827 z. -/
def route1883 : Chain :=
  ⟨⟨73041220235026, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73041220235026 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 7740020 (mod 8388608): B = 73043994767122 (mod 79164837199872), clock 43, endpoint 260592736808 + 282429536481 z. -/
def route1884 : Chain :=
  ⟨⟨73043994767122, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73043994767122 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 7740055 (mod 8388608): B = 73044325068562 (mod 79164837199872), clock 43, endpoint 260593915196 + 282429536481 z. -/
def route1885 : Chain :=
  ⟨⟨73044325068562, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73044325068562 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 7740385 (mod 8388608): B = 73047439339282 (mod 79164837199872), clock 43, endpoint 781815077129 + 847288609443 z. -/
def route1886 : Chain :=
  ⟨⟨73047439339282, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73047439339282 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 7740449 (mod 8388608): B = 73048043319058 (mod 79164837199872), clock 43, endpoint 260607180476 + 282429536481 z. -/
def route1887 : Chain :=
  ⟨⟨73048043319058, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73048043319058 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 7740542 (mod 8388608): B = 73048920977170 (mod 79164837199872), clock 43, endpoint 260610311621 + 282429536481 z. -/
def route1888 : Chain :=
  ⟨⟨73048920977170, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73048920977170 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 7740689 (mod 8388608): B = 73050308243218 (mod 79164837199872), clock 43, endpoint 28957251206 + 31381059609 z. -/
def route1889 : Chain :=
  ⟨⟨73050308243218, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73050308243218 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 7741258 (mod 8388608): B = 73055678000914 (mod 79164837199872), clock 43, endpoint 28959379787 + 31381059609 z. -/
def route1890 : Chain :=
  ⟨⟨73055678000914, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73055678000914 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 7741281 (mod 8388608): B = 73055895056146 (mod 79164837199872), clock 43, endpoint 28959465827 + 31381059609 z. -/
def route1891 : Chain :=
  ⟨⟨73055895056146, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73055895056146 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 7741371 (mod 8388608): B = 73056744402706 (mod 79164837199872), clock 43, endpoint 781914667736 + 847288609443 z. -/
def route1892 : Chain :=
  ⟨⟨73056744402706, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73056744402706 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 7741386 (mod 8388608): B = 73056885960466 (mod 79164837199872), clock 43, endpoint 28959858623 + 31381059609 z. -/
def route1893 : Chain :=
  ⟨⟨73056885960466, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73056885960466 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 7741563 (mod 8388608): B = 73058556342034 (mod 79164837199872), clock 43, endpoint 260644686878 + 282429536481 z. -/
def route1894 : Chain :=
  ⟨⟨73058556342034, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73058556342034 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 7741851 (mod 8388608): B = 73061274251026 (mod 79164837199872), clock 43, endpoint 86884794443 + 94143178827 z. -/
def route1895 : Chain :=
  ⟨⟨73061274251026, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73061274251026 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 7742059 (mod 8388608): B = 73063237185298 (mod 79164837199872), clock 43, endpoint 86887128773 + 94143178827 z. -/
def route1896 : Chain :=
  ⟨⟨73063237185298, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73063237185298 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 7742360 (mod 8388608): B = 73066077777682 (mod 79164837199872), clock 43, endpoint 28963502273 + 31381059609 z. -/
def route1897 : Chain :=
  ⟨⟨73066077777682, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73066077777682 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 7742465 (mod 8388608): B = 73067068682002 (mod 79164837199872), clock 43, endpoint 28963895069 + 31381059609 z. -/
def route1898 : Chain :=
  ⟨⟨73067068682002, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73067068682002 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 7742478 (mod 8388608): B = 73067191365394 (mod 79164837199872), clock 43, endpoint 86891831102 + 94143178827 z. -/
def route1899 : Chain :=
  ⟨⟨73067191365394, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73067191365394 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 7742634 (mod 8388608): B = 73068663566098 (mod 79164837199872), clock 43, endpoint 260680745549 + 282429536481 z. -/
def route1900 : Chain :=
  ⟨⟨73068663566098, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73068663566098 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 7743103 (mod 8388608): B = 73073089605394 (mod 79164837199872), clock 43, endpoint 86898845315 + 94143178827 z. -/
def route1901 : Chain :=
  ⟨⟨73073089605394, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73073089605394 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 7743337 (mod 8388608): B = 73075297906450 (mod 79164837199872), clock 43, endpoint 28967157146 + 31381059609 z. -/
def route1902 : Chain :=
  ⟨⟨73075297906450, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73075297906450 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 7743625 (mod 8388608): B = 73078015815442 (mod 79164837199872), clock 43, endpoint 86904703586 + 94143178827 z. -/
def route1903 : Chain :=
  ⟨⟨73078015815442, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73078015815442 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 7743675 (mod 8388608): B = 73078487674642 (mod 79164837199872), clock 43, endpoint 2346442147514 + 2541865828329 z. -/
def route1904 : Chain :=
  ⟨⟨73078487674642, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73078487674642 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 7743695 (mod 8388608): B = 73078676418322 (mod 79164837199872), clock 43, endpoint 86905489178 + 94143178827 z. -/
def route1905 : Chain :=
  ⟨⟨73078676418322, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73078676418322 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 7743903 (mod 8388608): B = 73080639352594 (mod 79164837199872), clock 43, endpoint 28969274504 + 31381059609 z. -/
def route1906 : Chain :=
  ⟨⟨73080639352594, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73080639352594 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 7744114 (mod 8388608): B = 73082630598418 (mod 79164837199872), clock 43, endpoint 86910191507 + 94143178827 z. -/
def route1907 : Chain :=
  ⟨⟨73082630598418, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73082630598418 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 7744481 (mod 8388608): B = 73086094044946 (mod 79164837199872), clock 43, endpoint 782228792270 + 847288609443 z. -/
def route1908 : Chain :=
  ⟨⟨73086094044946, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73086094044946 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 7744511 (mod 8388608): B = 73086377160466 (mod 79164837199872), clock 43, endpoint 260743940804 + 282429536481 z. -/
def route1909 : Chain :=
  ⟨⟨73086377160466, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73086377160466 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 7744809 (mod 8388608): B = 73089189441298 (mod 79164837199872), clock 43, endpoint 86917991312 + 94143178827 z. -/
def route1910 : Chain :=
  ⟨⟨73089189441298, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73089189441298 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 7744878 (mod 8388608): B = 73089840606994 (mod 79164837199872), clock 43, endpoint 86918765681 + 94143178827 z. -/
def route1911 : Chain :=
  ⟨⟨73089840606994, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73089840606994 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 7745088 (mod 8388608): B = 73091822415634 (mod 79164837199872), clock 43, endpoint 86921122457 + 94143178827 z. -/
def route1912 : Chain :=
  ⟨⟨73091822415634, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73091822415634 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 7745279 (mod 8388608): B = 73093624917778 (mod 79164837199872), clock 43, endpoint 260769798002 + 282429536481 z. -/
def route1913 : Chain :=
  ⟨⟨73093624917778, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73093624917778 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 7745636 (mod 8388608): B = 73096993992466 (mod 79164837199872), clock 43, endpoint 260781817556 + 282429536481 z. -/
def route1914 : Chain :=
  ⟨⟨73096993992466, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73096993992466 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 7745853 (mod 8388608): B = 73099041861394 (mod 79164837199872), clock 43, endpoint 86929707854 + 94143178827 z. -/
def route1915 : Chain :=
  ⟨⟨73099041861394, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73099041861394 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 7746113 (mod 8388608): B = 73101495529234 (mod 79164837199872), clock 43, endpoint 260797877300 + 282429536481 z. -/
def route1916 : Chain :=
  ⟨⟨73101495529234, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73101495529234 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 7746218 (mod 8388608): B = 73102486433554 (mod 79164837199872), clock 43, endpoint 260801412464 + 282429536481 z. -/
def route1917 : Chain :=
  ⟨⟨73102486433554, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73102486433554 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 7746492 (mod 8388608): B = 73105072221970 (mod 79164837199872), clock 43, endpoint 782431912667 + 847288609443 z. -/
def route1918 : Chain :=
  ⟨⟨73105072221970, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73105072221970 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 7746921 (mod 8388608): B = 73109120773906 (mod 79164837199872), clock 43, endpoint 28980564581 + 31381059609 z. -/
def route1919 : Chain :=
  ⟨⟨73109120773906, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73109120773906 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 7746931 (mod 8388608): B = 73109215145746 (mod 79164837199872), clock 43, endpoint 782476253723 + 847288609443 z. -/
def route1920 : Chain :=
  ⟨⟨73109215145746, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73109215145746 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 7747200 (mod 8388608): B = 73111753748242 (mod 79164837199872), clock 43, endpoint 782503423976 + 847288609443 z. -/
def route1921 : Chain :=
  ⟨⟨73111753748242, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73111753748242 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 7747473 (mod 8388608): B = 73114330099474 (mod 79164837199872), clock 43, endpoint 260843666084 + 282429536481 z. -/
def route1922 : Chain :=
  ⟨⟨73114330099474, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73114330099474 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 7747504 (mod 8388608): B = 73114622652178 (mod 79164837199872), clock 43, endpoint 2347602388193 + 2541865828329 z. -/
def route1923 : Chain :=
  ⟨⟨73114622652178, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73114622652178 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 7747600 (mod 8388608): B = 73115528621842 (mod 79164837199872), clock 43, endpoint 2347631477534 + 2541865828329 z. -/
def route1924 : Chain :=
  ⟨⟨73115528621842, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73115528621842 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 7748011 (mod 8388608): B = 73119407304466 (mod 79164837199872), clock 43, endpoint 86953926530 + 94143178827 z. -/
def route1925 : Chain :=
  ⟨⟨73119407304466, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73119407304466 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 7748306 (mod 8388608): B = 73122191273746 (mod 79164837199872), clock 43, endpoint 260871711716 + 282429536481 z. -/
def route1926 : Chain :=
  ⟨⟨73122191273746, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73122191273746 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 7749231 (mod 8388608): B = 73130920668946 (mod 79164837199872), clock 43, endpoint 28989206093 + 31381059609 z. -/
def route1927 : Chain :=
  ⟨⟨73130920668946, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73130920668946 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 7749454 (mod 8388608): B = 73133025160978 (mod 79164837199872), clock 43, endpoint 260910362837 + 282429536481 z. -/
def route1928 : Chain :=
  ⟨⟨73133025160978, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73133025160978 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 7749566 (mod 8388608): B = 73134082125586 (mod 79164837199872), clock 43, endpoint 28990459298 + 31381059609 z. -/
def route1929 : Chain :=
  ⟨⟨73134082125586, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73134082125586 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 7749976 (mod 8388608): B = 73137951371026 (mod 79164837199872), clock 43, endpoint 260927937650 + 282429536481 z. -/
def route1930 : Chain :=
  ⟨⟨73137951371026, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73137951371026 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 7750160 (mod 8388608): B = 73139687812882 (mod 79164837199872), clock 43, endpoint 782802397808 + 847288609443 z. -/
def route1931 : Chain :=
  ⟨⟨73139687812882, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73139687812882 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 7750568 (mod 8388608): B = 73143538183954 (mod 79164837199872), clock 43, endpoint 260947869239 + 282429536481 z. -/
def route1932 : Chain :=
  ⟨⟨73143538183954, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73143538183954 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 7750614 (mod 8388608): B = 73143972294418 (mod 79164837199872), clock 43, endpoint 260949417977 + 282429536481 z. -/
def route1933 : Chain :=
  ⟨⟨73143972294418, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73143972294418 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 7750715 (mod 8388608): B = 73144925450002 (mod 79164837199872), clock 43, endpoint 28994757608 + 31381059609 z. -/
def route1934 : Chain :=
  ⟨⟨73144925450002, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73144925450002 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 7750728 (mod 8388608): B = 73145048133394 (mod 79164837199872), clock 43, endpoint 86984418719 + 94143178827 z. -/
def route1935 : Chain :=
  ⟨⟨73145048133394, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73145048133394 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 7750792 (mod 8388608): B = 73145652113170 (mod 79164837199872), clock 43, endpoint 260955410921 + 282429536481 z. -/
def route1936 : Chain :=
  ⟨⟨73145652113170, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73145652113170 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 7750893 (mod 8388608): B = 73146605268754 (mod 79164837199872), clock 43, endpoint 28995423491 + 31381059609 z. -/
def route1937 : Chain :=
  ⟨⟨73146605268754, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73146605268754 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 7750916 (mod 8388608): B = 73146822323986 (mod 79164837199872), clock 43, endpoint 260959585781 + 282429536481 z. -/
def route1938 : Chain :=
  ⟨⟨73146822323986, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73146822323986 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 7751151 (mod 8388608): B = 73149040062226 (mod 79164837199872), clock 43, endpoint 86989165940 + 94143178827 z. -/
def route1939 : Chain :=
  ⟨⟨73149040062226, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73149040062226 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 7751369 (mod 8388608): B = 73151097368338 (mod 79164837199872), clock 43, endpoint 260974837487 + 282429536481 z. -/
def route1940 : Chain :=
  ⟨⟨73151097368338, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73151097368338 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 7751420 (mod 8388608): B = 73151578664722 (mod 79164837199872), clock 43, endpoint 782929663697 + 847288609443 z. -/
def route1941 : Chain :=
  ⟨⟨73151578664722, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73151578664722 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 7751737 (mod 8388608): B = 73154570252050 (mod 79164837199872), clock 43, endpoint 86995742465 + 94143178827 z. -/
def route1942 : Chain :=
  ⟨⟨73154570252050, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73154570252050 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 7752491 (mod 8388608): B = 73161685888786 (mod 79164837199872), clock 43, endpoint 29001401471 + 31381059609 z. -/
def route1943 : Chain :=
  ⟨⟨73161685888786, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73161685888786 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 7753376 (mod 8388608): B = 73170037796626 (mod 79164837199872), clock 43, endpoint 87014136539 + 94143178827 z. -/
def route1944 : Chain :=
  ⟨⟨73170037796626, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73170037796626 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 7754432 (mod 8388608): B = 73180003462930 (mod 79164837199872), clock 43, endpoint 261077963258 + 282429536481 z. -/
def route1945 : Chain :=
  ⟨⟨73180003462930, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73180003462930 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 7754445 (mod 8388608): B = 73180126146322 (mod 79164837199872), clock 43, endpoint 29008711217 + 31381059609 z. -/
def route1946 : Chain :=
  ⟨⟨73180126146322, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73180126146322 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 7754990 (mod 8388608): B = 73185269411602 (mod 79164837199872), clock 43, endpoint 261096750128 + 282429536481 z. -/
def route1947 : Chain :=
  ⟨⟨73185269411602, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73185269411602 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 7755305 (mod 8388608): B = 73188242124562 (mod 79164837199872), clock 43, endpoint 261107355620 + 282429536481 z. -/
def route1948 : Chain :=
  ⟨⟨73188242124562, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73188242124562 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 7755742 (mod 8388608): B = 73192366173970 (mod 79164837199872), clock 43, endpoint 2350098617681 + 2541865828329 z. -/
def route1949 : Chain :=
  ⟨⟨73192366173970, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73192366173970 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 7756215 (mod 8388608): B = 73196829962002 (mod 79164837199872), clock 43, endpoint 29015332634 + 31381059609 z. -/
def route1950 : Chain :=
  ⟨⟨73196829962002, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73196829962002 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 7756354 (mod 8388608): B = 73198141730578 (mod 79164837199872), clock 43, endpoint 9671950874 + 10460353203 z. -/
def route1951 : Chain :=
  ⟨⟨73198141730578, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73198141730578 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 7756626 (mod 8388608): B = 73200708644626 (mod 79164837199872), clock 43, endpoint 261151831343 + 282429536481 z. -/
def route1952 : Chain :=
  ⟨⟨73200708644626, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73200708644626 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 7757090 (mod 8388608): B = 73205087498002 (mod 79164837199872), clock 43, endpoint 29018605934 + 31381059609 z. -/
def route1953 : Chain :=
  ⟨⟨73205087498002, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73205087498002 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 7757102 (mod 8388608): B = 73205200744210 (mod 79164837199872), clock 43, endpoint 783503572250 + 847288609443 z. -/
def route1954 : Chain :=
  ⟨⟨73205200744210, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73205200744210 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 7757218 (mod 8388608): B = 73206295457554 (mod 79164837199872), clock 43, endpoint 261171762932 + 282429536481 z. -/
def route1955 : Chain :=
  ⟨⟨73206295457554, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73206295457554 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 7757234 (mod 8388608): B = 73206446452498 (mod 79164837199872), clock 43, endpoint 7051652143814 + 7625597484987 z. -/
def route1956 : Chain :=
  ⟨⟨73206446452498, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73206446452498 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 7757460 (mod 8388608): B = 73208579256082 (mod 79164837199872), clock 43, endpoint 261179910641 + 282429536481 z. -/
def route1957 : Chain :=
  ⟨⟨73208579256082, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73208579256082 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 7757501 (mod 8388608): B = 73208966180626 (mod 79164837199872), clock 43, endpoint 783543873116 + 847288609443 z. -/
def route1958 : Chain :=
  ⟨⟨73208966180626, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73208966180626 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 7758506 (mod 8388608): B = 73218450550546 (mod 79164837199872), clock 43, endpoint 261215127605 + 282429536481 z. -/
def route1959 : Chain :=
  ⟨⟨73218450550546, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73218450550546 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 7758889 (mod 8388608): B = 73222064992018 (mod 79164837199872), clock 43, endpoint 261228022535 + 282429536481 z. -/
def route1960 : Chain :=
  ⟨⟨73222064992018, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73222064992018 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 7759009 (mod 8388608): B = 73223197454098 (mod 79164837199872), clock 43, endpoint 783696188162 + 847288609443 z. -/
def route1961 : Chain :=
  ⟨⟨73223197454098, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73223197454098 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 7759108 (mod 8388608): B = 73224131735314 (mod 79164837199872), clock 43, endpoint 261235395875 + 282429536481 z. -/
def route1962 : Chain :=
  ⟨⟨73224131735314, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73224131735314 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 7759487 (mod 8388608): B = 73227708428050 (mod 79164837199872), clock 43, endpoint 29027572904 + 31381059609 z. -/
def route1963 : Chain :=
  ⟨⟨73227708428050, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73227708428050 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 7759778 (mod 8388608): B = 73230454648594 (mod 79164837199872), clock 43, endpoint 87085984529 + 94143178827 z. -/
def route1964 : Chain :=
  ⟨⟨73230454648594, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73230454648594 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 7759883 (mod 8388608): B = 73231445552914 (mod 79164837199872), clock 43, endpoint 87087162917 + 94143178827 z. -/
def route1965 : Chain :=
  ⟨⟨73231445552914, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73231445552914 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 7759977 (mod 8388608): B = 73232332648210 (mod 79164837199872), clock 43, endpoint 29029405952 + 31381059609 z. -/
def route1966 : Chain :=
  ⟨⟨73232332648210, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73232332648210 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 7760079 (mod 8388608): B = 73233295240978 (mod 79164837199872), clock 43, endpoint 29029787525 + 31381059609 z. -/
def route1967 : Chain :=
  ⟨⟨73233295240978, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73233295240978 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 7760162 (mod 8388608): B = 73234078527250 (mod 79164837199872), clock 43, endpoint 87090294062 + 94143178827 z. -/
def route1968 : Chain :=
  ⟨⟨73234078527250, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73234078527250 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 7760320 (mod 8388608): B = 73235569602322 (mod 79164837199872), clock 43, endpoint 783828605288 + 847288609443 z. -/
def route1969 : Chain :=
  ⟨⟨73235569602322, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73235569602322 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 7760668 (mod 8388608): B = 73238853742354 (mod 79164837199872), clock 43, endpoint 783863754914 + 847288609443 z. -/
def route1970 : Chain :=
  ⟨⟨73238853742354, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73238853742354 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 7760754 (mod 8388608): B = 73239665340178 (mod 79164837199872), clock 43, endpoint 87096937925 + 94143178827 z. -/
def route1971 : Chain :=
  ⟨⟨73239665340178, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73239665340178 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 7760926 (mod 8388608): B = 73241288535826 (mod 79164837199872), clock 43, endpoint 87098868236 + 94143178827 z. -/
def route1972 : Chain :=
  ⟨⟨73241288535826, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73241288535826 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 7760942 (mod 8388608): B = 73241439530770 (mod 79164837199872), clock 43, endpoint 261297143399 + 282429536481 z. -/
def route1973 : Chain :=
  ⟨⟨73241439530770, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73241439530770 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 7761136 (mod 8388608): B = 73243270344466 (mod 79164837199872), clock 43, endpoint 87101225012 + 94143178827 z. -/
def route1974 : Chain :=
  ⟨⟨73243270344466, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73243270344466 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 7761177 (mod 8388608): B = 73243657269010 (mod 79164837199872), clock 43, endpoint 87101685146 + 94143178827 z. -/
def route1975 : Chain :=
  ⟨⟨73243657269010, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73243657269010 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 7761626 (mod 8388608): B = 73247894564626 (mod 79164837199872), clock 43, endpoint 87106724156 + 94143178827 z. -/
def route1976 : Chain :=
  ⟨⟨73247894564626, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73247894564626 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 7762111 (mod 8388608): B = 73252471598866 (mod 79164837199872), clock 43, endpoint 9679129688 + 10460353203 z. -/
def route1977 : Chain :=
  ⟨⟨73252471598866, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73252471598866 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 7762542 (mod 8388608): B = 73256539025170 (mod 79164837199872), clock 43, endpoint 2352159113015 + 2541865828329 z. -/
def route1978 : Chain :=
  ⟨⟨73256539025170, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73256539025170 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 7764755 (mod 8388608): B = 73277423513362 (mod 79164837199872), clock 43, endpoint 87141840113 + 94143178827 z. -/
def route1979 : Chain :=
  ⟨⟨73277423513362, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73277423513362 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 7765026 (mod 8388608): B = 73279980990226 (mod 79164837199872), clock 43, endpoint 261434644427 + 282429536481 z. -/
def route1980 : Chain :=
  ⟨⟨73279980990226, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73279980990226 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 7765057 (mod 8388608): B = 73280273542930 (mod 79164837199872), clock 43, endpoint 29048409794 + 31381059609 z. -/
def route1981 : Chain :=
  ⟨⟨73280273542930, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73280273542930 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 7765754 (mod 8388608): B = 73286851260178 (mod 79164837199872), clock 43, endpoint 29051017211 + 31381059609 z. -/
def route1982 : Chain :=
  ⟨⟨73286851260178, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73286851260178 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 7766241 (mod 8388608): B = 73291447168786 (mod 79164837199872), clock 43, endpoint 29052839036 + 31381059609 z. -/
def route1983 : Chain :=
  ⟨⟨73291447168786, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73291447168786 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 7766346 (mod 8388608): B = 73292438073106 (mod 79164837199872), clock 43, endpoint 29053231832 + 31381059609 z. -/
def route1984 : Chain :=
  ⟨⟨73292438073106, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73292438073106 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 7766505 (mod 8388608): B = 73293938585362 (mod 79164837199872), clock 43, endpoint 87161479913 + 94143178827 z. -/
def route1985 : Chain :=
  ⟨⟨73293938585362, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73293938585362 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 7766616 (mod 8388608): B = 73294986112786 (mod 79164837199872), clock 43, endpoint 261488176904 + 282429536481 z. -/
def route1986 : Chain :=
  ⟨⟨73294986112786, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73294986112786 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 7766679 (mod 8388608): B = 73295580655378 (mod 79164837199872), clock 43, endpoint 784470894005 + 847288609443 z. -/
def route1987 : Chain :=
  ⟨⟨73295580655378, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73295580655378 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 7768083 (mod 8388608): B = 73308830461714 (mod 79164837199872), clock 43, endpoint 784612704566 + 847288609443 z. -/
def route1988 : Chain :=
  ⟨⟨73308830461714, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73308830461714 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 7768356 (mod 8388608): B = 73311406812946 (mod 79164837199872), clock 43, endpoint 261546759614 + 282429536481 z. -/
def route1989 : Chain :=
  ⟨⟨73311406812946, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73311406812946 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 7768434 (mod 8388608): B = 73312142913298 (mod 79164837199872), clock 43, endpoint 29061042860 + 31381059609 z. -/
def route1990 : Chain :=
  ⟨⟨73312142913298, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73312142913298 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 7768530 (mod 8388608): B = 73313048882962 (mod 79164837199872), clock 43, endpoint 2353973560967 + 2541865828329 z. -/
def route1991 : Chain :=
  ⟨⟨73313048882962, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73313048882962 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 7769053 (mod 8388608): B = 73317984530194 (mod 79164837199872), clock 43, endpoint 261570226367 + 282429536481 z. -/
def route1992 : Chain :=
  ⟨⟨73317984530194, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73317984530194 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 7769072 (mod 8388608): B = 73318163836690 (mod 79164837199872), clock 43, endpoint 87190288688 + 94143178827 z. -/
def route1993 : Chain :=
  ⟨⟨73318163836690, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73318163836690 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 7769211 (mod 8388608): B = 73319475605266 (mod 79164837199872), clock 43, endpoint 87191848649 + 94143178827 z. -/
def route1994 : Chain :=
  ⟨⟨73319475605266, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73319475605266 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 7769251 (mod 8388608): B = 73319853092626 (mod 79164837199872), clock 43, endpoint 784730678024 + 847288609443 z. -/
def route1995 : Chain :=
  ⟨⟨73319853092626, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73319853092626 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 7769559 (mod 8388608): B = 73322759745298 (mod 79164837199872), clock 43, endpoint 87195754163 + 94143178827 z. -/
def route1996 : Chain :=
  ⟨⟨73322759745298, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73322759745298 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 7769664 (mod 8388608): B = 73323750649618 (mod 79164837199872), clock 43, endpoint 87196932551 + 94143178827 z. -/
def route1997 : Chain :=
  ⟨⟨73323750649618, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73323750649618 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 7769982 (mod 8388608): B = 73326751674130 (mod 79164837199872), clock 43, endpoint 784804512440 + 847288609443 z. -/
def route1998 : Chain :=
  ⟨⟨73326751674130, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73326751674130 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 7770191 (mod 8388608): B = 73328724045586 (mod 79164837199872), clock 43, endpoint 87202846937 + 94143178827 z. -/
def route1999 : Chain :=
  ⟨⟨73328724045586, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73328724045586 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 7770353 (mod 8388608): B = 73330252869394 (mod 79164837199872), clock 43, endpoint 29068221674 + 31381059609 z. -/
def route2000 : Chain :=
  ⟨⟨73330252869394, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73330252869394 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 7770896 (mod 8388608): B = 73335377260306 (mod 79164837199872), clock 43, endpoint 784896830711 + 847288609443 z. -/
def route2001 : Chain :=
  ⟨⟨73335377260306, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73335377260306 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 7771675 (mod 8388608): B = 73342728826642 (mod 79164837199872), clock 43, endpoint 261658504451 + 282429536481 z. -/
def route2002 : Chain :=
  ⟨⟨73342728826642, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73342728826642 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 7772151 (mod 8388608): B = 73347220926226 (mod 79164837199872), clock 43, endpoint 261674530526 + 282429536481 z. -/
def route2003 : Chain :=
  ⟨⟨73347220926226, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73347220926226 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 7772311 (mod 8388608): B = 73348730875666 (mod 79164837199872), clock 43, endpoint 87226639148 + 94143178827 z. -/
def route2004 : Chain :=
  ⟨⟨73348730875666, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73348730875666 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 7772449 (mod 8388608): B = 73350033207058 (mod 79164837199872), clock 43, endpoint 87228187886 + 94143178827 z. -/
def route2005 : Chain :=
  ⟨⟨73350033207058, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73350033207058 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 7772989 (mod 8388608): B = 73355129286418 (mod 79164837199872), clock 43, endpoint 261702744500 + 282429536481 z. -/
def route2006 : Chain :=
  ⟨⟨73355129286418, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73355129286418 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 7773447 (mod 8388608): B = 73359451516690 (mod 79164837199872), clock 43, endpoint 29079796061 + 31381059609 z. -/
def route2007 : Chain :=
  ⟨⟨73359451516690, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73359451516690 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 7773656 (mod 8388608): B = 73361423888146 (mod 79164837199872), clock 43, endpoint 9693525971 + 10460353203 z. -/
def route2008 : Chain :=
  ⟨⟨73361423888146, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73361423888146 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 7773729 (mod 8388608): B = 73362112802578 (mod 79164837199872), clock 43, endpoint 261727658984 + 282429536481 z. -/
def route2009 : Chain :=
  ⟨⟨73362112802578, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73362112802578 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 7773791 (mod 8388608): B = 73362697907986 (mod 79164837199872), clock 43, endpoint 261729746417 + 282429536481 z. -/
def route2010 : Chain :=
  ⟨⟨73362697907986, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73362697907986 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 7773822 (mod 8388608): B = 73362990460690 (mod 79164837199872), clock 43, endpoint 261730790129 + 282429536481 z. -/
def route2011 : Chain :=
  ⟨⟨73362990460690, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73362990460690 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 7773857 (mod 8388608): B = 73363320762130 (mod 79164837199872), clock 43, endpoint 261731968517 + 282429536481 z. -/
def route2012 : Chain :=
  ⟨⟨73363320762130, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73363320762130 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 7773899 (mod 8388608): B = 73363717123858 (mod 79164837199872), clock 43, endpoint 29081486954 + 31381059609 z. -/
def route2013 : Chain :=
  ⟨⟨73363717123858, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73363717123858 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 7773980 (mod 8388608): B = 73364481535762 (mod 79164837199872), clock 43, endpoint 87245369903 + 94143178827 z. -/
def route2014 : Chain :=
  ⟨⟨73364481535762, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73364481535762 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 7774122 (mod 8388608): B = 73365821615890 (mod 79164837199872), clock 43, endpoint 87246963533 + 94143178827 z. -/
def route2015 : Chain :=
  ⟨⟨73365821615890, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73365821615890 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 7774164 (mod 8388608): B = 73366217977618 (mod 79164837199872), clock 43, endpoint 2355680741948 + 2541865828329 z. -/
def route2016 : Chain :=
  ⟨⟨73366217977618, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73366217977618 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 7775567 (mod 8388608): B = 73379458346770 (mod 79164837199872), clock 43, endpoint 261789541184 + 282429536481 z. -/
def route2017 : Chain :=
  ⟨⟨73379458346770, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73379458346770 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 7775686 (mod 8388608): B = 73380581371666 (mod 79164837199872), clock 43, endpoint 87264515900 + 94143178827 z. -/
def route2018 : Chain :=
  ⟨⟨73380581371666, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73380581371666 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 7775849 (mod 8388608): B = 73382119632658 (mod 79164837199872), clock 43, endpoint 3232086860 + 3486784401 z. -/
def route2019 : Chain :=
  ⟨⟨73382119632658, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73382119632658 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 7775876 (mod 8388608): B = 73382374436626 (mod 79164837199872), clock 43, endpoint 261799944662 + 282429536481 z. -/
def route2020 : Chain :=
  ⟨⟨73382374436626, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73382374436626 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 7776063 (mod 8388608): B = 73384139190034 (mod 79164837199872), clock 43, endpoint 29089582292 + 31381059609 z. -/
def route2021 : Chain :=
  ⟨⟨73384139190034, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73384139190034 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 7776226 (mod 8388608): B = 73385677451026 (mod 79164837199872), clock 43, endpoint 261811728542 + 282429536481 z. -/
def route2022 : Chain :=
  ⟨⟨73385677451026, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73385677451026 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 7776313 (mod 8388608): B = 73386498486034 (mod 79164837199872), clock 43, endpoint 87271552559 + 94143178827 z. -/
def route2023 : Chain :=
  ⟨⟨73386498486034, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73386498486034 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 7776655 (mod 8388608): B = 73389726002962 (mod 79164837199872), clock 43, endpoint 29091796913 + 31381059609 z. -/
def route2024 : Chain :=
  ⟨⟨73389726002962, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73389726002962 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 7776803 (mod 8388608): B = 73391122706194 (mod 79164837199872), clock 43, endpoint 2356480395947 + 2541865828329 z. -/
def route2025 : Chain :=
  ⟨⟨73391122706194, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73391122706194 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 7777476 (mod 8388608): B = 73397473931026 (mod 79164837199872), clock 43, endpoint 2356684324382 + 2541865828329 z. -/
def route2026 : Chain :=
  ⟨⟨73397473931026, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73397473931026 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 7777617 (mod 8388608): B = 73398804573970 (mod 79164837199872), clock 43, endpoint 261858561041 + 282429536481 z. -/
def route2027 : Chain :=
  ⟨⟨73398804573970, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73398804573970 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 7777839 (mod 8388608): B = 73400899628818 (mod 79164837199872), clock 43, endpoint 29096226155 + 31381059609 z. -/
def route2028 : Chain :=
  ⟨⟨73400899628818, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73400899628818 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 7777846 (mod 8388608): B = 73400965689106 (mod 79164837199872), clock 43, endpoint 87288757022 + 94143178827 z. -/
def route2029 : Chain :=
  ⟨⟨73400965689106, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73400965689106 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 7778707 (mod 8388608): B = 73409091104530 (mod 79164837199872), clock 43, endpoint 261895259405 + 282429536481 z. -/
def route2030 : Chain :=
  ⟨⟨73409091104530, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73409091104530 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 7779241 (mod 8388608): B = 73414130560786 (mod 79164837199872), clock 43, endpoint 9700490306 + 10460353203 z. -/
def route2031 : Chain :=
  ⟨⟨73414130560786, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73414130560786 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 7779261 (mod 8388608): B = 73414319304466 (mod 79164837199872), clock 43, endpoint 9700515245 + 10460353203 z. -/
def route2032 : Chain :=
  ⟨⟨73414319304466, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73414319304466 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 7779310 (mod 8388608): B = 73414781726482 (mod 79164837199872), clock 43, endpoint 87305187116 + 94143178827 z. -/
def route2033 : Chain :=
  ⟨⟨73414781726482, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73414781726482 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 7779727 (mod 8388608): B = 73418717032210 (mod 79164837199872), clock 43, endpoint 87309866999 + 94143178827 z. -/
def route2034 : Chain :=
  ⟨⟨73418717032210, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73418717032210 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 7779794 (mod 8388608): B = 73419349323538 (mod 79164837199872), clock 43, endpoint 87310618922 + 94143178827 z. -/
def route2035 : Chain :=
  ⟨⟨73419349323538, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73419349323538 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 7780471 (mod 8388608): B = 73425738297106 (mod 79164837199872), clock 43, endpoint 261954650153 + 282429536481 z. -/
def route2036 : Chain :=
  ⟨⟨73425738297106, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73425738297106 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 7780722 (mod 8388608): B = 73428107030290 (mod 79164837199872), clock 43, endpoint 9702337070 + 10460353203 z. -/
def route2037 : Chain :=
  ⟨⟨73428107030290, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73428107030290 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 7781175 (mod 8388608): B = 73432382074642 (mod 79164837199872), clock 43, endpoint 29108705843 + 31381059609 z. -/
def route2038 : Chain :=
  ⟨⟨73432382074642, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73432382074642 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 7781248 (mod 8388608): B = 73433070989074 (mod 79164837199872), clock 43, endpoint 261980810363 + 282429536481 z. -/
def route2039 : Chain :=
  ⟨⟨73433070989074, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73433070989074 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 7781404 (mod 8388608): B = 73434543189778 (mod 79164837199872), clock 43, endpoint 785958187817 + 847288609443 z. -/
def route2040 : Chain :=
  ⟨⟨73434543189778, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73434543189778 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 7781758 (mod 8388608): B = 73437883952914 (mod 79164837199872), clock 43, endpoint 2357981830415 + 2541865828329 z. -/
def route2041 : Chain :=
  ⟨⟨73437883952914, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73437883952914 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 7782194 (mod 8388608): B = 73441998565138 (mod 79164837199872), clock 43, endpoint 786037981511 + 847288609443 z. -/
def route2042 : Chain :=
  ⟨⟨73441998565138, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73441998565138 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 7782370 (mod 8388608): B = 73443659509522 (mod 79164837199872), clock 43, endpoint 87339528704 + 94143178827 z. -/
def route2043 : Chain :=
  ⟨⟨73443659509522, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73443659509522 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 7782460 (mod 8388608): B = 73444508856082 (mod 79164837199872), clock 43, endpoint 786064848752 + 847288609443 z. -/
def route2044 : Chain :=
  ⟨⟨73444508856082, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73444508856082 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 7782749 (mod 8388608): B = 73447236202258 (mod 79164837199872), clock 43, endpoint 262031346368 + 282429536481 z. -/
def route2045 : Chain :=
  ⟨⟨73447236202258, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73447236202258 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 7783031 (mod 8388608): B = 73449897488146 (mod 79164837199872), clock 43, endpoint 87346946936 + 94143178827 z. -/
def route2046 : Chain :=
  ⟨⟨73449897488146, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73449897488146 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 7783721 (mod 8388608): B = 73456409145106 (mod 79164837199872), clock 43, endpoint 29118230210 + 31381059609 z. -/
def route2047 : Chain :=
  ⟨⟨73456409145106, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73456409145106 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 7783748 (mod 8388608): B = 73456663949074 (mod 79164837199872), clock 43, endpoint 786194942771 + 847288609443 z. -/
def route2048 : Chain :=
  ⟨⟨73456663949074, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73456663949074 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 7783903 (mod 8388608): B = 73458126712594 (mod 79164837199872), clock 43, endpoint 87356733167 + 94143178827 z. -/
def route2049 : Chain :=
  ⟨⟨73458126712594, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73458126712594 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 7784043 (mod 8388608): B = 73459447918354 (mod 79164837199872), clock 43, endpoint 87358304351 + 94143178827 z. -/
def route2050 : Chain :=
  ⟨⟨73459447918354, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73459447918354 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 7784622 (mod 8388608): B = 73464912047890 (mod 79164837199872), clock 43, endpoint 29121600773 + 31381059609 z. -/
def route2051 : Chain :=
  ⟨⟨73464912047890, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73464912047890 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 7785120 (mod 8388608): B = 73469611765522 (mod 79164837199872), clock 43, endpoint 87370391243 + 94143178827 z. -/
def route2052 : Chain :=
  ⟨⟨73469611765522, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73469611765522 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 7785144 (mod 8388608): B = 73469838257938 (mod 79164837199872), clock 43, endpoint 29123553530 + 31381059609 z. -/
def route2053 : Chain :=
  ⟨⟨73469838257938, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73469838257938 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 7785249 (mod 8388608): B = 73470829162258 (mod 79164837199872), clock 43, endpoint 786346550786 + 847288609443 z. -/
def route2054 : Chain :=
  ⟨⟨73470829162258, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73470829162258 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 7785268 (mod 8388608): B = 73471008468754 (mod 79164837199872), clock 43, endpoint 786348469874 + 847288609443 z. -/
def route2055 : Chain :=
  ⟨⟨73471008468754, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73471008468754 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 7785497 (mod 8388608): B = 73473169583890 (mod 79164837199872), clock 43, endpoint 29124874073 + 31381059609 z. -/
def route2056 : Chain :=
  ⟨⟨73473169583890, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73473169583890 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 7786006 (mod 8388608): B = 73477973110546 (mod 79164837199872), clock 43, endpoint 262141003775 + 282429536481 z. -/
def route2057 : Chain :=
  ⟨⟨73477973110546, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73477973110546 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 7786345 (mod 8388608): B = 73481172315922 (mod 79164837199872), clock 43, endpoint 9709348790 + 10460353203 z. -/
def route2058 : Chain :=
  ⟨⟨73481172315922, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73481172315922 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 7786791 (mod 8388608): B = 73485381299986 (mod 79164837199872), clock 43, endpoint 87389144444 + 94143178827 z. -/
def route2059 : Chain :=
  ⟨⟨73485381299986, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73485381299986 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 7786912 (mod 8388608): B = 73486523199250 (mod 79164837199872), clock 43, endpoint 786514521557 + 847288609443 z. -/
def route2060 : Chain :=
  ⟨⟨73486523199250, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73486523199250 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 7786957 (mod 8388608): B = 73486947872530 (mod 79164837199872), clock 43, endpoint 9710111936 + 10460353203 z. -/
def route2061 : Chain :=
  ⟨⟨73486947872530, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73486947872530 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 7787264 (mod 8388608): B = 73489845088018 (mod 79164837199872), clock 43, endpoint 786550075202 + 847288609443 z. -/
def route2062 : Chain :=
  ⟨⟨73489845088018, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73489845088018 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 7787521 (mod 8388608): B = 73492270444306 (mod 79164837199872), clock 43, endpoint 29132445683 + 31381059609 z. -/
def route2063 : Chain :=
  ⟨⟨73492270444306, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73492270444306 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 7787837 (mod 8388608): B = 73495252594450 (mod 79164837199872), clock 43, endpoint 87400883432 + 94143178827 z. -/
def route2064 : Chain :=
  ⟨⟨73495252594450, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73495252594450 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 7787972 (mod 8388608): B = 73496526614290 (mod 79164837199872), clock 43, endpoint 786621586511 + 847288609443 z. -/
def route2065 : Chain :=
  ⟨⟨73496526614290, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73496526614290 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 7788457 (mod 8388608): B = 73501103648530 (mod 79164837199872), clock 43, endpoint 29135947178 + 31381059609 z. -/
def route2066 : Chain :=
  ⟨⟨73501103648530, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73501103648530 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 7788604 (mod 8388608): B = 73502490914578 (mod 79164837199872), clock 43, endpoint 2360056264391 + 2541865828329 z. -/
def route2067 : Chain :=
  ⟨⟨73502490914578, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73502490914578 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 7789145 (mod 8388608): B = 73507596431122 (mod 79164837199872), clock 43, endpoint 262246688336 + 282429536481 z. -/
def route2068 : Chain :=
  ⟨⟨73507596431122, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73507596431122 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 7789278 (mod 8388608): B = 73508851576594 (mod 79164837199872), clock 43, endpoint 262251166205 + 282429536481 z. -/
def route2069 : Chain :=
  ⟨⟨73508851576594, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73508851576594 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 7789376 (mod 8388608): B = 73509776420626 (mod 79164837199872), clock 43, endpoint 786763397072 + 847288609443 z. -/
def route2070 : Chain :=
  ⟨⟨73509776420626, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73509776420626 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 7789696 (mod 8388608): B = 73512796319506 (mod 79164837199872), clock 43, endpoint 262265239523 + 282429536481 z. -/
def route2071 : Chain :=
  ⟨⟨73512796319506, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73512796319506 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 7789951 (mod 8388608): B = 73515202801426 (mod 79164837199872), clock 43, endpoint 262273824920 + 282429536481 z. -/
def route2072 : Chain :=
  ⟨⟨73515202801426, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73515202801426 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 7790065 (mod 8388608): B = 73516278640402 (mod 79164837199872), clock 43, endpoint 87425887700 + 94143178827 z. -/
def route2073 : Chain :=
  ⟨⟨73516278640402, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73516278640402 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 7791074 (mod 8388608): B = 73525800759058 (mod 79164837199872), clock 43, endpoint 87437211446 + 94143178827 z. -/
def route2074 : Chain :=
  ⟨⟨73525800759058, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73525800759058 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 7791583 (mod 8388608): B = 73530604285714 (mod 79164837199872), clock 43, endpoint 29147641274 + 31381059609 z. -/
def route2075 : Chain :=
  ⟨⟨73530604285714, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73530604285714 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 7791666 (mod 8388608): B = 73531387571986 (mod 79164837199872), clock 43, endpoint 87443855309 + 94143178827 z. -/
def route2076 : Chain :=
  ⟨⟨73531387571986, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73531387571986 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 7791836 (mod 8388608): B = 73532991893266 (mod 79164837199872), clock 43, endpoint 787011868568 + 847288609443 z. -/
def route2077 : Chain :=
  ⟨⟨73532991893266, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73532991893266 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 7791933 (mod 8388608): B = 73533907300114 (mod 79164837199872), clock 43, endpoint 29148950594 + 31381059609 z. -/
def route2078 : Chain :=
  ⟨⟨73533907300114, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73533907300114 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 7792446 (mod 8388608): B = 73538748575506 (mod 79164837199872), clock 43, endpoint 262357827140 + 282429536481 z. -/
def route2079 : Chain :=
  ⟨⟨73538748575506, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73538748575506 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 7792458 (mod 8388608): B = 73538861821714 (mod 79164837199872), clock 43, endpoint 29150914574 + 31381059609 z. -/
def route2080 : Chain :=
  ⟨⟨73538861821714, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73538861821714 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 7792906 (mod 8388608): B = 73543089680146 (mod 79164837199872), clock 43, endpoint 9717530168 + 10460353203 z. -/
def route2081 : Chain :=
  ⟨⟨73543089680146, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73543089680146 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 7793533 (mod 8388608): B = 73549006794514 (mod 79164837199872), clock 43, endpoint 3239437340 + 3486784401 z. -/
def route2082 : Chain :=
  ⟨⟨73549006794514, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73549006794514 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 7793647 (mod 8388608): B = 73550082633490 (mod 79164837199872), clock 43, endpoint 3239484725 + 3486784401 z. -/
def route2083 : Chain :=
  ⟨⟨73550082633490, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73550082633490 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 7794082 (mod 8388608): B = 73554187808530 (mod 79164837199872), clock 43, endpoint 2361716175197 + 2541865828329 z. -/
def route2084 : Chain :=
  ⟨⟨73554187808530, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73554187808530 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 7794090 (mod 8388608): B = 73554263306002 (mod 79164837199872), clock 43, endpoint 9719006582 + 10460353203 z. -/
def route2085 : Chain :=
  ⟨⟨73554263306002, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73554263306002 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 7794849 (mod 8388608): B = 73561426128658 (mod 79164837199872), clock 43, endpoint 262438731884 + 282429536481 z. -/
def route2086 : Chain :=
  ⟨⟨73561426128658, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73561426128658 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 7794858 (mod 8388608): B = 73561511063314 (mod 79164837199872), clock 43, endpoint 29159892767 + 31381059609 z. -/
def route2087 : Chain :=
  ⟨⟨73561511063314, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73561511063314 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 7795169 (mod 8388608): B = 73564446027538 (mod 79164837199872), clock 43, endpoint 9720352064 + 10460353203 z. -/
def route2088 : Chain :=
  ⟨⟨73564446027538, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73564446027538 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 7795312 (mod 8388608): B = 73565795544850 (mod 79164837199872), clock 43, endpoint 262454320271 + 282429536481 z. -/
def route2089 : Chain :=
  ⟨⟨73565795544850, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73565795544850 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 7795495 (mod 8388608): B = 73567522549522 (mod 79164837199872), clock 43, endpoint 87486827186 + 94143178827 z. -/
def route2090 : Chain :=
  ⟨⟨73567522549522, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73567522549522 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 7796010 (mod 8388608): B = 73572382699282 (mod 79164837199872), clock 43, endpoint 29164202300 + 31381059609 z. -/
def route2091 : Chain :=
  ⟨⟨73572382699282, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73572382699282 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 7796087 (mod 8388608): B = 73573109362450 (mod 79164837199872), clock 43, endpoint 87493471049 + 94143178827 z. -/
def route2092 : Chain :=
  ⟨⟨73573109362450, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73573109362450 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 7797214 (mod 8388608): B = 73583745068818 (mod 79164837199872), clock 43, endpoint 21263986935893 + 22876792454961 z. -/
def route2093 : Chain :=
  ⟨⟨73583745068818, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73583745068818 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 7797470 (mod 8388608): B = 73586160987922 (mod 79164837199872), clock 43, endpoint 262526976299 + 282429536481 z. -/
def route2094 : Chain :=
  ⟨⟨73586160987922, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73586160987922 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 7797572 (mod 8388608): B = 73587123580690 (mod 79164837199872), clock 43, endpoint 787591231373 + 847288609443 z. -/
def route2095 : Chain :=
  ⟨⟨73587123580690, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73587123580690 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 7797586 (mod 8388608): B = 73587255701266 (mod 79164837199872), clock 43, endpoint 87510293939 + 94143178827 z. -/
def route2096 : Chain :=
  ⟨⟨73587255701266, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73587255701266 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 7797644 (mod 8388608): B = 73587803057938 (mod 79164837199872), clock 43, endpoint 262532834570 + 282429536481 z. -/
def route2097 : Chain :=
  ⟨⟨73587803057938, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73587803057938 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 7797956 (mod 8388608): B = 73590747459346 (mod 79164837199872), clock 43, endpoint 787630017167 + 847288609443 z. -/
def route2098 : Chain :=
  ⟨⟨73590747459346, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73590747459346 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 7798242 (mod 8388608): B = 73593446493970 (mod 79164837199872), clock 43, endpoint 787658904506 + 847288609443 z. -/
def route2099 : Chain :=
  ⟨⟨73593446493970, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73593446493970 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 7798422 (mod 8388608): B = 73595145187090 (mod 79164837199872), clock 43, endpoint 262559028449 + 282429536481 z. -/
def route2100 : Chain :=
  ⟨⟨73595145187090, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73595145187090 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 7798493 (mod 8388608): B = 73595815227154 (mod 79164837199872), clock 43, endpoint 87520472966 + 94143178827 z. -/
def route2101 : Chain :=
  ⟨⟨73595815227154, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73595815227154 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 7798861 (mod 8388608): B = 73599288110866 (mod 79164837199872), clock 43, endpoint 3241651961 + 3486784401 z. -/
def route2102 : Chain :=
  ⟨⟨73599288110866, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73599288110866 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 7799796 (mod 8388608): B = 73608111877906 (mod 79164837199872), clock 43, endpoint 787815865766 + 847288609443 z. -/
def route2103 : Chain :=
  ⟨⟨73608111877906, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73608111877906 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 7800000 (mod 8388608): B = 73610037063442 (mod 79164837199872), clock 43, endpoint 262612156907 + 282429536481 z. -/
def route2104 : Chain :=
  ⟨⟨73610037063442, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73610037063442 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 7800253 (mod 8388608): B = 73612424670994 (mod 79164837199872), clock 43, endpoint 29180074997 + 31381059609 z. -/
def route2105 : Chain :=
  ⟨⟨73612424670994, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73612424670994 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 7800433 (mod 8388608): B = 73614123364114 (mod 79164837199872), clock 43, endpoint 262626735248 + 282429536481 z. -/
def route2106 : Chain :=
  ⟨⟨73614123364114, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73614123364114 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 7800611 (mod 8388608): B = 73615803182866 (mod 79164837199872), clock 43, endpoint 87544242731 + 94143178827 z. -/
def route2107 : Chain :=
  ⟨⟨73615803182866, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73615803182866 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 7800638 (mod 8388608): B = 73616057986834 (mod 79164837199872), clock 43, endpoint 262633637234 + 282429536481 z. -/
def route2108 : Chain :=
  ⟨⟨73616057986834, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73616057986834 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 7800848 (mod 8388608): B = 73618039795474 (mod 79164837199872), clock 43, endpoint 787922122682 + 847288609443 z. -/
def route2109 : Chain :=
  ⟨⟨73618039795474, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73618039795474 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 7801122 (mod 8388608): B = 73620625583890 (mod 79164837199872), clock 43, endpoint 29183325851 + 31381059609 z. -/
def route2110 : Chain :=
  ⟨⟨73620625583890, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73620625583890 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 7801191 (mod 8388608): B = 73621276749586 (mod 79164837199872), clock 43, endpoint 3242620442 + 3486784401 z. -/
def route2111 : Chain :=
  ⟨⟨73621276749586, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73621276749586 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 7801356 (mod 8388608): B = 73622833884946 (mod 79164837199872), clock 43, endpoint 787973433056 + 847288609443 z. -/
def route2112 : Chain :=
  ⟨⟨73622833884946, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73622833884946 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 7801437 (mod 8388608): B = 73623598296850 (mod 79164837199872), clock 43, endpoint 29184504239 + 31381059609 z. -/
def route2113 : Chain :=
  ⟨⟨73623598296850, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73623598296850 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 7801532 (mod 8388608): B = 73624494829330 (mod 79164837199872), clock 43, endpoint 262663736627 + 282429536481 z. -/
def route2114 : Chain :=
  ⟨⟨73624494829330, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73624494829330 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 7801587 (mod 8388608): B = 73625013874450 (mod 79164837199872), clock 43, endpoint 87555196127 + 94143178827 z. -/
def route2115 : Chain :=
  ⟨⟨73625013874450, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73625013874450 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 7801714 (mod 8388608): B = 73626212396818 (mod 79164837199872), clock 43, endpoint 29185540472 + 31381059609 z. -/
def route2116 : Chain :=
  ⟨⟨73626212396818, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73626212396818 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 7802054 (mod 8388608): B = 73629421039378 (mod 79164837199872), clock 43, endpoint 262681311440 + 282429536481 z. -/
def route2117 : Chain :=
  ⟨⟨73629421039378, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73629421039378 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 7802457 (mod 8388608): B = 73633224224530 (mod 79164837199872), clock 43, endpoint 87564959912 + 94143178827 z. -/
def route2118 : Chain :=
  ⟨⟨73633224224530, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73633224224530 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 7802589 (mod 8388608): B = 73634469932818 (mod 79164837199872), clock 43, endpoint 29188813772 + 31381059609 z. -/
def route2119 : Chain :=
  ⟨⟨73634469932818, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73634469932818 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 7802663 (mod 8388608): B = 73635168284434 (mod 79164837199872), clock 43, endpoint 788105446166 + 847288609443 z. -/
def route2120 : Chain :=
  ⟨⟨73635168284434, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73635168284434 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 7803247 (mod 8388608): B = 73640679599890 (mod 79164837199872), clock 43, endpoint 9730425098 + 10460353203 z. -/
def route2121 : Chain :=
  ⟨⟨73640679599890, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73640679599890 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 7803396 (mod 8388608): B = 73642085740306 (mod 79164837199872), clock 43, endpoint 87575498066 + 94143178827 z. -/
def route2122 : Chain :=
  ⟨⟨73642085740306, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73642085740306 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 7803458 (mod 8388608): B = 73642670845714 (mod 79164837199872), clock 43, endpoint 29192064626 + 31381059609 z. -/
def route2123 : Chain :=
  ⟨⟨73642670845714, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73642670845714 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 7803922 (mod 8388608): B = 73647049699090 (mod 79164837199872), clock 43, endpoint 262744203683 + 282429536481 z. -/
def route2124 : Chain :=
  ⟨⟨73647049699090, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73647049699090 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 7804055 (mod 8388608): B = 73648304844562 (mod 79164837199872), clock 43, endpoint 788246044670 + 847288609443 z. -/
def route2125 : Chain :=
  ⟨⟨73648304844562, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73648304844562 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 7804082 (mod 8388608): B = 73648559648530 (mod 79164837199872), clock 43, endpoint 29194398956 + 31381059609 z. -/
def route2126 : Chain :=
  ⟨⟨73648559648530, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73648559648530 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 7804423 (mod 8388608): B = 73651777728274 (mod 79164837199872), clock 43, endpoint 262761071465 + 282429536481 z. -/
def route2127 : Chain :=
  ⟨⟨73651777728274, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73651777728274 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 7804475 (mod 8388608): B = 73652268461842 (mod 79164837199872), clock 43, endpoint 87587607404 + 94143178827 z. -/
def route2128 : Chain :=
  ⟨⟨73652268461842, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73652268461842 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 7804528 (mod 8388608): B = 73652768632594 (mod 79164837199872), clock 43, endpoint 262764606629 + 282429536481 z. -/
def route2129 : Chain :=
  ⟨⟨73652768632594, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73652768632594 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 7804619 (mod 8388608): B = 73653627416338 (mod 79164837199872), clock 43, endpoint 262767670436 + 282429536481 z. -/
def route2130 : Chain :=
  ⟨⟨73653627416338, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73653627416338 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 7804738 (mod 8388608): B = 73654750441234 (mod 79164837199872), clock 43, endpoint 262771676957 + 282429536481 z. -/
def route2131 : Chain :=
  ⟨⟨73654750441234, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73654750441234 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 7804803 (mod 8388608): B = 73655363858194 (mod 79164837199872), clock 43, endpoint 2364964788494 + 2541865828329 z. -/
def route2132 : Chain :=
  ⟨⟨73655363858194, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73655363858194 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 7805059 (mod 8388608): B = 73657779777298 (mod 79164837199872), clock 43, endpoint 262782484454 + 282429536481 z. -/
def route2133 : Chain :=
  ⟨⟨73657779777298, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73657779777298 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 7805691 (mod 8388608): B = 73663744077586 (mod 79164837199872), clock 43, endpoint 788411288315 + 847288609443 z. -/
def route2134 : Chain :=
  ⟨⟨73663744077586, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73663744077586 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 7805721 (mod 8388608): B = 73664027193106 (mod 79164837199872), clock 43, endpoint 29200530314 + 31381059609 z. -/
def route2135 : Chain :=
  ⟨⟨73664027193106, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73664027193106 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 7805728 (mod 8388608): B = 73664093253394 (mod 79164837199872), clock 43, endpoint 87601669499 + 94143178827 z. -/
def route2136 : Chain :=
  ⟨⟨73664093253394, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73664093253394 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 7805729 (mod 8388608): B = 73664102690578 (mod 79164837199872), clock 43, endpoint 87601680722 + 94143178827 z. -/
def route2137 : Chain :=
  ⟨⟨73664102690578, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73664102690578 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 7805922 (mod 8388608): B = 73665924067090 (mod 79164837199872), clock 43, endpoint 262811540135 + 282429536481 z. -/
def route2138 : Chain :=
  ⟨⟨73665924067090, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73665924067090 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 7806030 (mod 8388608): B = 73666943282962 (mod 79164837199872), clock 43, endpoint 29201686256 + 31381059609 z. -/
def route2139 : Chain :=
  ⟨⟨73666943282962, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73666943282962 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 7806075 (mod 8388608): B = 73667367956242 (mod 79164837199872), clock 43, endpoint 788450074112 + 847288609443 z. -/
def route2140 : Chain :=
  ⟨⟨73667367956242, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73667367956242 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 7806440 (mod 8388608): B = 73670812528402 (mod 79164837199872), clock 43, endpoint 262828980272 + 282429536481 z. -/
def route2141 : Chain :=
  ⟨⟨73670812528402, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73670812528402 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 7806672 (mod 8388608): B = 73673001955090 (mod 79164837199872), clock 43, endpoint 262836791300 + 282429536481 z. -/
def route2142 : Chain :=
  ⟨⟨73673001955090, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73673001955090 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 7806898 (mod 8388608): B = 73675134758674 (mod 79164837199872), clock 43, endpoint 788533200956 + 847288609443 z. -/
def route2143 : Chain :=
  ⟨⟨73675134758674, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73675134758674 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 7807602 (mod 8388608): B = 73681778536210 (mod 79164837199872), clock 43, endpoint 29207566973 + 31381059609 z. -/
def route2144 : Chain :=
  ⟨⟨73681778536210, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73681778536210 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 7807796 (mod 8388608): B = 73683609349906 (mod 79164837199872), clock 43, endpoint 788623903151 + 847288609443 z. -/
def route2145 : Chain :=
  ⟨⟨73683609349906, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73683609349906 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 7807911 (mod 8388608): B = 73684694626066 (mod 79164837199872), clock 43, endpoint 29208722915 + 31381059609 z. -/
def route2146 : Chain :=
  ⟨⟨73684694626066, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73684694626066 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 7808479 (mod 8388608): B = 73690054946578 (mod 79164837199872), clock 43, endpoint 87632543261 + 94143178827 z. -/
def route2147 : Chain :=
  ⟨⟨73690054946578, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73690054946578 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 7808871 (mod 8388608): B = 73693754322706 (mod 79164837199872), clock 43, endpoint 29212314194 + 31381059609 z. -/
def route2148 : Chain :=
  ⟨⟨73693754322706, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73693754322706 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 7809129 (mod 8388608): B = 73696189116178 (mod 79164837199872), clock 43, endpoint 9737759783 + 10460353203 z. -/
def route2149 : Chain :=
  ⟨⟨73696189116178, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73696189116178 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 7809488 (mod 8388608): B = 73699577065234 (mod 79164837199872), clock 43, endpoint 87643867007 + 94143178827 z. -/
def route2150 : Chain :=
  ⟨⟨73699577065234, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73699577065234 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 7809558 (mod 8388608): B = 73700237668114 (mod 79164837199872), clock 43, endpoint 87644652599 + 94143178827 z. -/
def route2151 : Chain :=
  ⟨⟨73700237668114, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73700237668114 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 7809582 (mod 8388608): B = 73700464160530 (mod 79164837199872), clock 43, endpoint 29214973982 + 31381059609 z. -/
def route2152 : Chain :=
  ⟨⟨73700464160530, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73700464160530 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 7809693 (mod 8388608): B = 73701511687954 (mod 79164837199872), clock 43, endpoint 29215389224 + 31381059609 z. -/
def route2153 : Chain :=
  ⟨⟨73701511687954, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73701511687954 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 7809783 (mod 8388608): B = 73702361034514 (mod 79164837199872), clock 43, endpoint 262941533147 + 282429536481 z. -/
def route2154 : Chain :=
  ⟨⟨73702361034514, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73702361034514 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 7810010 (mod 8388608): B = 73704503275282 (mod 79164837199872), clock 43, endpoint 87649725278 + 94143178827 z. -/
def route2155 : Chain :=
  ⟨⟨73704503275282, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73704503275282 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 7810279 (mod 8388608): B = 73707041877778 (mod 79164837199872), clock 43, endpoint 29217581399 + 31381059609 z. -/
def route2156 : Chain :=
  ⟨⟨73707041877778, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73707041877778 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 7810896 (mod 8388608): B = 73712864620306 (mod 79164837199872), clock 43, endpoint 262979005880 + 282429536481 z. -/
def route2157 : Chain :=
  ⟨⟨73712864620306, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73712864620306 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 7810942 (mod 8388608): B = 73713298730770 (mod 79164837199872), clock 43, endpoint 262980554618 + 282429536481 z. -/
def route2158 : Chain :=
  ⟨⟨73713298730770, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73713298730770 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 7811038 (mod 8388608): B = 73714204700434 (mod 79164837199872), clock 43, endpoint 2366854080905 + 2541865828329 z. -/
def route2159 : Chain :=
  ⟨⟨73714204700434, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73714204700434 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 7811774 (mod 8388608): B = 73721150467858 (mod 79164837199872), clock 43, endpoint 9741058022 + 10460353203 z. -/
def route2160 : Chain :=
  ⟨⟨73721150467858, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73721150467858 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 7812413 (mod 8388608): B = 73727180828434 (mod 79164837199872), clock 43, endpoint 87676693526 + 94143178827 z. -/
def route2161 : Chain :=
  ⟨⟨73727180828434, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73727180828434 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 7812719 (mod 8388608): B = 73730068606738 (mod 79164837199872), clock 43, endpoint 9742236410 + 10460353203 z. -/
def route2162 : Chain :=
  ⟨⟨73730068606738, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73730068606738 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 7812822 (mod 8388608): B = 73731040636690 (mod 79164837199872), clock 43, endpoint 263043850880 + 282429536481 z. -/
def route2163 : Chain :=
  ⟨⟨73731040636690, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73731040636690 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 7812934 (mod 8388608): B = 73732097601298 (mod 79164837199872), clock 43, endpoint 87682540574 + 94143178827 z. -/
def route2164 : Chain :=
  ⟨⟨73732097601298, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73732097601298 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 7812996 (mod 8388608): B = 73732682706706 (mod 79164837199872), clock 43, endpoint 263049709151 + 282429536481 z. -/
def route2165 : Chain :=
  ⟨⟨73732682706706, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73732682706706 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 7813257 (mod 8388608): B = 73735145811730 (mod 79164837199872), clock 43, endpoint 789175489673 + 847288609443 z. -/
def route2166 : Chain :=
  ⟨⟨73735145811730, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73735145811730 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 7813540 (mod 8388608): B = 73737816534802 (mod 79164837199872), clock 43, endpoint 789204073994 + 847288609443 z. -/
def route2167 : Chain :=
  ⟨⟨73737816534802, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73737816534802 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 7813646 (mod 8388608): B = 73738816876306 (mod 79164837199872), clock 43, endpoint 263071593497 + 282429536481 z. -/
def route2168 : Chain :=
  ⟨⟨73738816876306, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73738816876306 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 7813696 (mod 8388608): B = 73739288735506 (mod 79164837199872), clock 43, endpoint 263073276908 + 282429536481 z. -/
def route2169 : Chain :=
  ⟨⟨73739288735506, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73739288735506 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 7813911 (mod 8388608): B = 73741317730066 (mod 79164837199872), clock 43, endpoint 87693505193 + 94143178827 z. -/
def route2170 : Chain :=
  ⟨⟨73741317730066, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73741317730066 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 7813962 (mod 8388608): B = 73741799026450 (mod 79164837199872), clock 43, endpoint 263082232658 + 282429536481 z. -/
def route2171 : Chain :=
  ⟨⟨73741799026450, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73741799026450 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 7814284 (mod 8388608): B = 73744837799698 (mod 79164837199872), clock 43, endpoint 263093073824 + 282429536481 z. -/
def route2172 : Chain :=
  ⟨⟨73744837799698, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73744837799698 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 7814632 (mod 8388608): B = 73748121939730 (mod 79164837199872), clock 43, endpoint 263104790366 + 282429536481 z. -/
def route2173 : Chain :=
  ⟨⟨73748121939730, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73748121939730 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 7814702 (mod 8388608): B = 73748782542610 (mod 79164837199872), clock 43, endpoint 263107147142 + 282429536481 z. -/
def route2174 : Chain :=
  ⟨⟨73748782542610, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73748782542610 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 7814745 (mod 8388608): B = 73749188341522 (mod 79164837199872), clock 43, endpoint 789325784633 + 847288609443 z. -/
def route2175 : Chain :=
  ⟨⟨73749188341522, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73749188341522 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 7815650 (mod 8388608): B = 73757728993042 (mod 79164837199872), clock 43, endpoint 87713021540 + 94143178827 z. -/
def route2176 : Chain :=
  ⟨⟨73757728993042, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73757728993042 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 7815851 (mod 8388608): B = 73759625867026 (mod 79164837199872), clock 43, endpoint 263145831932 + 282429536481 z. -/
def route2177 : Chain :=
  ⟨⟨73759625867026, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73759625867026 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 7815955 (mod 8388608): B = 73760607334162 (mod 79164837199872), clock 43, endpoint 263149333427 + 282429536481 z. -/
def route2178 : Chain :=
  ⟨⟨73760607334162, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73760607334162 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 7816242 (mod 8388608): B = 73763315805970 (mod 79164837199872), clock 43, endpoint 87719665403 + 94143178827 z. -/
def route2179 : Chain :=
  ⟨⟨73763315805970, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73763315805970 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 7816467 (mod 8388608): B = 73765439172370 (mod 79164837199872), clock 43, endpoint 263166571559 + 282429536481 z. -/
def route2180 : Chain :=
  ⟨⟨73765439172370, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73765439172370 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 7816626 (mod 8388608): B = 73766939684626 (mod 79164837199872), clock 43, endpoint 87723974936 + 94143178827 z. -/
def route2181 : Chain :=
  ⟨⟨73766939684626, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73766939684626 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 7816733 (mod 8388608): B = 73767949463314 (mod 79164837199872), clock 43, endpoint 263175527306 + 282429536481 z. -/
def route2182 : Chain :=
  ⟨⟨73767949463314, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73767949463314 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 7816753 (mod 8388608): B = 73768138206994 (mod 79164837199872), clock 43, endpoint 29241800075 + 31381059609 z. -/
def route2183 : Chain :=
  ⟨⟨73768138206994, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73768138206994 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 7816988 (mod 8388608): B = 73770355945234 (mod 79164837199872), clock 43, endpoint 263184112703 + 282429536481 z. -/
def route2184 : Chain :=
  ⟨⟨73770355945234, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73770355945234 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 7817450 (mod 8388608): B = 73774715924242 (mod 79164837199872), clock 43, endpoint 29244407492 + 31381059609 z. -/
def route2185 : Chain :=
  ⟨⟨73774715924242, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73774715924242 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 7817875 (mod 8388608): B = 73778726727442 (mod 79164837199872), clock 43, endpoint 789641929253 + 847288609443 z. -/
def route2186 : Chain :=
  ⟨⟨73778726727442, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73778726727442 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 7817956 (mod 8388608): B = 73779491139346 (mod 79164837199872), clock 43, endpoint 789650110631 + 847288609443 z. -/
def route2187 : Chain :=
  ⟨⟨73779491139346, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73779491139346 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 7817987 (mod 8388608): B = 73779783692050 (mod 79164837199872), clock 43, endpoint 789653241776 + 847288609443 z. -/
def route2188 : Chain :=
  ⟨⟨73779783692050, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73779783692050 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 7818366 (mod 8388608): B = 73783360384786 (mod 79164837199872), clock 43, endpoint 789691522547 + 847288609443 z. -/
def route2189 : Chain :=
  ⟨⟨73783360384786, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73783360384786 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 7818838 (mod 8388608): B = 73787814735634 (mod 79164837199872), clock 43, endpoint 789739196753 + 847288609443 z. -/
def route2190 : Chain :=
  ⟨⟨73787814735634, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73787814735634 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 7818841 (mod 8388608): B = 73787843047186 (mod 79164837199872), clock 43, endpoint 29249611103 + 31381059609 z. -/
def route2191 : Chain :=
  ⟨⟨73787843047186, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73787843047186 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 7818975 (mod 8388608): B = 73789107629842 (mod 79164837199872), clock 43, endpoint 263251011467 + 282429536481 z. -/
def route2192 : Chain :=
  ⟨⟨73789107629842, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73789107629842 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 7819012 (mod 8388608): B = 73789456805650 (mod 79164837199872), clock 43, endpoint 789756771566 + 847288609443 z. -/
def route2193 : Chain :=
  ⟨⟨73789456805650, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73789456805650 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 7819088 (mod 8388608): B = 73790174031634 (mod 79164837199872), clock 43, endpoint 263254815974 + 282429536481 z. -/
def route2194 : Chain :=
  ⟨⟨73790174031634, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73790174031634 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 7819806 (mod 8388608): B = 73796949929746 (mod 79164837199872), clock 43, endpoint 789836969276 + 847288609443 z. -/
def route2195 : Chain :=
  ⟨⟨73796949929746, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73796949929746 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 7820071 (mod 8388608): B = 73799450783506 (mod 79164837199872), clock 43, endpoint 87762637280 + 94143178827 z. -/
def route2196 : Chain :=
  ⟨⟨73799450783506, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73799450783506 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 7820210 (mod 8388608): B = 73800762552082 (mod 79164837199872), clock 43, endpoint 87764197241 + 94143178827 z. -/
def route2197 : Chain :=
  ⟨⟨73800762552082, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73800762552082 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 7820651 (mod 8388608): B = 73804924350226 (mod 79164837199872), clock 43, endpoint 3250709129 + 3486784401 z. -/
def route2198 : Chain :=
  ⟨⟨73804924350226, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73804924350226 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 7820663 (mod 8388608): B = 73805037596434 (mod 79164837199872), clock 43, endpoint 87769281143 + 94143178827 z. -/
def route2199 : Chain :=
  ⟨⟨73805037596434, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73805037596434 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 7820760 (mod 8388608): B = 73805953003282 (mod 79164837199872), clock 43, endpoint 29256789917 + 31381059609 z. -/
def route2200 : Chain :=
  ⟨⟨73805953003282, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73805953003282 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 7821687 (mod 8388608): B = 73814701272850 (mod 79164837199872), clock 43, endpoint 2370080877203 + 2541865828329 z. -/
def route2201 : Chain :=
  ⟨⟨73814701272850, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73814701272850 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 7821696 (mod 8388608): B = 73814786207506 (mod 79164837199872), clock 43, endpoint 29260291412 + 31381059609 z. -/
def route2202 : Chain :=
  ⟨⟨73814786207506, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73814786207506 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 7822161 (mod 8388608): B = 73819174498066 (mod 79164837199872), clock 43, endpoint 87786092810 + 94143178827 z. -/
def route2203 : Chain :=
  ⟨⟨73819174498066, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73819174498066 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 7822558 (mod 8388608): B = 73822921060114 (mod 79164837199872), clock 43, endpoint 263371644713 + 282429536481 z. -/
def route2204 : Chain :=
  ⟨⟨73822921060114, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73822921060114 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 7822559 (mod 8388608): B = 73822930497298 (mod 79164837199872), clock 43, endpoint 263371678382 + 282429536481 z. -/
def route2205 : Chain :=
  ⟨⟨73822930497298, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73822930497298 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 7822641 (mod 8388608): B = 73823704346386 (mod 79164837199872), clock 43, endpoint 29263826576 + 31381059609 z. -/
def route2206 : Chain :=
  ⟨⟨73823704346386, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73823704346386 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 7822809 (mod 8388608): B = 73825289793298 (mod 79164837199872), clock 43, endpoint 1083868706 + 1162261467 z. -/
def route2207 : Chain :=
  ⟨⟨73825289793298, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73825289793298 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 7822833 (mod 8388608): B = 73825516285714 (mod 79164837199872), clock 43, endpoint 87793634492 + 94143178827 z. -/
def route2208 : Chain :=
  ⟨⟨73825516285714, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73825516285714 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 7823080 (mod 8388608): B = 73827847270162 (mod 79164837199872), clock 43, endpoint 263389219526 + 282429536481 z. -/
def route2209 : Chain :=
  ⟨⟨73827847270162, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73827847270162 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 7823683 (mod 8388608): B = 73833537892114 (mod 79164837199872), clock 43, endpoint 263409521465 + 282429536481 z. -/
def route2210 : Chain :=
  ⟨⟨73833537892114, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73833537892114 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 7823819 (mod 8388608): B = 73834821349138 (mod 79164837199872), clock 43, endpoint 29268233372 + 31381059609 z. -/
def route2211 : Chain :=
  ⟨⟨73834821349138, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73834821349138 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 7823832 (mod 8388608): B = 73834944032530 (mod 79164837199872), clock 43, endpoint 87804846011 + 94143178827 z. -/
def route2212 : Chain :=
  ⟨⟨73834944032530, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73834944032530 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 7824112 (mod 8388608): B = 73837586444050 (mod 79164837199872), clock 43, endpoint 87807988379 + 94143178827 z. -/
def route2213 : Chain :=
  ⟨⟨73837586444050, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73837586444050 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 7824239 (mod 8388608): B = 73838784966418 (mod 79164837199872), clock 43, endpoint 29269804556 + 31381059609 z. -/
def route2214 : Chain :=
  ⟨⟨73838784966418, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73838784966418 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 7824259 (mod 8388608): B = 73838973710098 (mod 79164837199872), clock 43, endpoint 2370860229257 + 2541865828329 z. -/
def route2215 : Chain :=
  ⟨⟨73838973710098, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73838973710098 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 7824306 (mod 8388608): B = 73839417257746 (mod 79164837199872), clock 43, endpoint 29270055197 + 31381059609 z. -/
def route2216 : Chain :=
  ⟨⟨73839417257746, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73839417257746 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 7824524 (mod 8388608): B = 73841474563858 (mod 79164837199872), clock 43, endpoint 790313509325 + 847288609443 z. -/
def route2217 : Chain :=
  ⟨⟨73841474563858, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73841474563858 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 7824621 (mod 8388608): B = 73842389970706 (mod 79164837199872), clock 43, endpoint 29271233585 + 31381059609 z. -/
def route2218 : Chain :=
  ⟨⟨73842389970706, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73842389970706 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 7825156 (mod 8388608): B = 73847438864146 (mod 79164837199872), clock 43, endpoint 2371132032833 + 2541865828329 z. -/
def route2219 : Chain :=
  ⟨⟨73847438864146, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73847438864146 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 7825238 (mod 8388608): B = 73848212713234 (mod 79164837199872), clock 43, endpoint 263461875554 + 282429536481 z. -/
def route2220 : Chain :=
  ⟨⟨73848212713234, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73848212713234 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 7826584 (mod 8388608): B = 73860915162898 (mod 79164837199872), clock 43, endpoint 263507192984 + 282429536481 z. -/
def route2221 : Chain :=
  ⟨⟨73860915162898, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73860915162898 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 7826633 (mod 8388608): B = 73861377584914 (mod 79164837199872), clock 43, endpoint 263508842729 + 282429536481 z. -/
def route2222 : Chain :=
  ⟨⟨73861377584914, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73861377584914 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 7827266 (mod 8388608): B = 73867351322386 (mod 79164837199872), clock 43, endpoint 29281128302 + 31381059609 z. -/
def route2223 : Chain :=
  ⟨⟨73867351322386, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73867351322386 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 7827339 (mod 8388608): B = 73868040236818 (mod 79164837199872), clock 43, endpoint 29281401389 + 31381059609 z. -/
def route2224 : Chain :=
  ⟨⟨73868040236818, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73868040236818 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 7827454 (mod 8388608): B = 73869125512978 (mod 79164837199872), clock 43, endpoint 87845494781 + 94143178827 z. -/
def route2225 : Chain :=
  ⟨⟨73869125512978, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73869125512978 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 7827502 (mod 8388608): B = 73869578497810 (mod 79164837199872), clock 43, endpoint 263538100415 + 282429536481 z. -/
def route2226 : Chain :=
  ⟨⟨73869578497810, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73869578497810 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 7827766 (mod 8388608): B = 73872069914386 (mod 79164837199872), clock 43, endpoint 87848996276 + 94143178827 z. -/
def route2227 : Chain :=
  ⟨⟨73872069914386, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73872069914386 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 7827924 (mod 8388608): B = 73873560989458 (mod 79164837199872), clock 43, endpoint 2371970775638 + 2541865828329 z. -/
def route2228 : Chain :=
  ⟨⟨73873560989458, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73873560989458 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 7828173 (mod 8388608): B = 73875910848274 (mod 79164837199872), clock 43, endpoint 29284521311 + 31381059609 z. -/
def route2229 : Chain :=
  ⟨⟨73875910848274, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73875910848274 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 7828253 (mod 8388608): B = 73876665822994 (mod 79164837199872), clock 43, endpoint 87854461751 + 94143178827 z. -/
def route2230 : Chain :=
  ⟨⟨73876665822994, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73876665822994 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 7828302 (mod 8388608): B = 73877128245010 (mod 79164837199872), clock 43, endpoint 263565034994 + 282429536481 z. -/
def route2231 : Chain :=
  ⟨⟨73877128245010, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73877128245010 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 7828496 (mod 8388608): B = 73878959058706 (mod 79164837199872), clock 43, endpoint 790714699886 + 847288609443 z. -/
def route2232 : Chain :=
  ⟨⟨73878959058706, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73878959058706 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 7828530 (mod 8388608): B = 73879279922962 (mod 79164837199872), clock 43, endpoint 87857570450 + 94143178827 z. -/
def route2233 : Chain :=
  ⟨⟨73879279922962, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73879279922962 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 7828696 (mod 8388608): B = 73880846495506 (mod 79164837199872), clock 43, endpoint 263578300274 + 282429536481 z. -/
def route2234 : Chain :=
  ⟨⟨73880846495506, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73880846495506 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 7829277 (mod 8388608): B = 73886329499410 (mod 79164837199872), clock 43, endpoint 263597861513 + 282429536481 z. -/
def route2235 : Chain :=
  ⟨⟨73886329499410, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73886329499410 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 7830444 (mod 8388608): B = 73897342693138 (mod 79164837199872), clock 43, endpoint 87879050777 + 94143178827 z. -/
def route2236 : Chain :=
  ⟨⟨73897342693138, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73897342693138 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 7830494 (mod 8388608): B = 73897814552338 (mod 79164837199872), clock 43, endpoint 2372749521671 + 2541865828329 z. -/
def route2237 : Chain :=
  ⟨⟨73897814552338, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73897814552338 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 7830537 (mod 8388608): B = 73898220351250 (mod 79164837199872), clock 43, endpoint 9764454944 + 10460353203 z. -/
def route2238 : Chain :=
  ⟨⟨73898220351250, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73898220351250 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 7830575 (mod 8388608): B = 73898578964242 (mod 79164837199872), clock 43, endpoint 9764502329 + 10460353203 z. -/
def route2239 : Chain :=
  ⟨⟨73898578964242, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73898578964242 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 7830818 (mod 8388608): B = 73900872199954 (mod 79164837199872), clock 43, endpoint 29294416028 + 31381059609 z. -/
def route2240 : Chain :=
  ⟨⟨73900872199954, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73900872199954 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 7831687 (mod 8388608): B = 73909073112850 (mod 79164837199872), clock 43, endpoint 29297666882 + 31381059609 z. -/
def route2241 : Chain :=
  ⟨⟨73909073112850, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73909073112850 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 7831748 (mod 8388608): B = 73909648781074 (mod 79164837199872), clock 43, endpoint 263681055695 + 282429536481 z. -/
def route2242 : Chain :=
  ⟨⟨73909648781074, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73909648781074 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 7832150 (mod 8388608): B = 73913442529042 (mod 79164837199872), clock 43, endpoint 87898196774 + 94143178827 z. -/
def route2243 : Chain :=
  ⟨⟨73913442529042, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73913442529042 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 7832238 (mod 8388608): B = 73914273001234 (mod 79164837199872), clock 43, endpoint 263697553127 + 282429536481 z. -/
def route2244 : Chain :=
  ⟨⟨73914273001234, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73914273001234 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 7832290 (mod 8388608): B = 73914763734802 (mod 79164837199872), clock 43, endpoint 87899767958 + 94143178827 z. -/
def route2245 : Chain :=
  ⟨⟨73914763734802, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73914763734802 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 7832480 (mod 8388608): B = 73916556799762 (mod 79164837199872), clock 43, endpoint 791117102504 + 847288609443 z. -/
def route2246 : Chain :=
  ⟨⟨73916556799762, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73916556799762 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 7832531 (mod 8388608): B = 73917038096146 (mod 79164837199872), clock 43, endpoint 791122253744 + 847288609443 z. -/
def route2247 : Chain :=
  ⟨⟨73917038096146, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73917038096146 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 7832777 (mod 8388608): B = 73919359643410 (mod 79164837199872), clock 43, endpoint 87905233433 + 94143178827 z. -/
def route2248 : Chain :=
  ⟨⟨73919359643410, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73919359643410 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 7832862 (mod 8388608): B = 73920161804050 (mod 79164837199872), clock 43, endpoint 263718562097 + 282429536481 z. -/
def route2249 : Chain :=
  ⟨⟨73920161804050, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73920161804050 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 7833264 (mod 8388608): B = 73923955552018 (mod 79164837199872), clock 43, endpoint 87910698908 + 94143178827 z. -/
def route2250 : Chain :=
  ⟨⟨73923955552018, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73923955552018 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 7833753 (mod 8388608): B = 73928570334994 (mod 79164837199872), clock 43, endpoint 87916186829 + 94143178827 z. -/
def route2251 : Chain :=
  ⟨⟨73928570334994, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73928570334994 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 7833790 (mod 8388608): B = 73928919510802 (mod 79164837199872), clock 43, endpoint 263749806209 + 282429536481 z. -/
def route2252 : Chain :=
  ⟨⟨73928919510802, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73928919510802 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 7833842 (mod 8388608): B = 73929410244370 (mod 79164837199872), clock 43, endpoint 791254670870 + 847288609443 z. -/
def route2253 : Chain :=
  ⟨⟨73929410244370, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73929410244370 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 7833917 (mod 8388608): B = 73930118033170 (mod 79164837199872), clock 43, endpoint 9768669707 + 10460353203 z. -/
def route2254 : Chain :=
  ⟨⟨73930118033170, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73930118033170 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 7834231 (mod 8388608): B = 73933081308946 (mod 79164837199872), clock 43, endpoint 263764653896 + 282429536481 z. -/
def route2255 : Chain :=
  ⟨⟨73933081308946, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73933081308946 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 7834428 (mod 8388608): B = 73934940434194 (mod 79164837199872), clock 43, endpoint 263771286536 + 282429536481 z. -/
def route2256 : Chain :=
  ⟨⟨73934940434194, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73934940434194 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 7834482 (mod 8388608): B = 73935450042130 (mod 79164837199872), clock 43, endpoint 791319313865 + 847288609443 z. -/
def route2257 : Chain :=
  ⟨⟨73935450042130, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73935450042130 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 7834579 (mod 8388608): B = 73936365448978 (mod 79164837199872), clock 43, endpoint 263776370438 + 282429536481 z. -/
def route2258 : Chain :=
  ⟨⟨73936365448978, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73936365448978 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 7835060 (mod 8388608): B = 73940904734482 (mod 79164837199872), clock 43, endpoint 791377694561 + 847288609443 z. -/
def route2259 : Chain :=
  ⟨⟨73940904734482, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73940904734482 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 7835562 (mod 8388608): B = 73945642200850 (mod 79164837199872), clock 43, endpoint 87936488768 + 94143178827 z. -/
def route2260 : Chain :=
  ⟨⟨73945642200850, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73945642200850 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 7835655 (mod 8388608): B = 73946519858962 (mod 79164837199872), clock 43, endpoint 9770836943 + 10460353203 z. -/
def route2261 : Chain :=
  ⟨⟨73946519858962, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73946519858962 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 7835856 (mod 8388608): B = 73948416732946 (mod 79164837199872), clock 43, endpoint 263819364761 + 282429536481 z. -/
def route2262 : Chain :=
  ⟨⟨73948416732946, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73948416732946 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 7835873 (mod 8388608): B = 73948577165074 (mod 79164837199872), clock 43, endpoint 791459811362 + 847288609443 z. -/
def route2263 : Chain :=
  ⟨⟨73948577165074, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73948577165074 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 7836014 (mod 8388608): B = 73949907808018 (mod 79164837199872), clock 43, endpoint 87941561447 + 94143178827 z. -/
def route2264 : Chain :=
  ⟨⟨73949907808018, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73949907808018 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 7836900 (mod 8388608): B = 73958269153042 (mod 79164837199872), clock 43, endpoint 263854514387 + 282429536481 z. -/
def route2265 : Chain :=
  ⟨⟨73958269153042, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73958269153042 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 7837060 (mod 8388608): B = 73959779102482 (mod 79164837199872), clock 43, endpoint 87953300435 + 94143178827 z. -/
def route2266 : Chain :=
  ⟨⟨73959779102482, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73959779102482 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 7837422 (mod 8388608): B = 73963195363090 (mod 79164837199872), clock 43, endpoint 263872089200 + 282429536481 z. -/
def route2267 : Chain :=
  ⟨⟨73963195363090, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73963195363090 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 7837527 (mod 8388608): B = 73964186267410 (mod 79164837199872), clock 43, endpoint 263875624364 + 282429536481 z. -/
def route2268 : Chain :=
  ⟨⟨73964186267410, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73964186267410 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 7837822 (mod 8388608): B = 73966970236690 (mod 79164837199872), clock 43, endpoint 791656669469 + 847288609443 z. -/
def route2269 : Chain :=
  ⟨⟨73966970236690, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73966970236690 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 7837956 (mod 8388608): B = 73968234819346 (mod 79164837199872), clock 43, endpoint 263890068032 + 282429536481 z. -/
def route2270 : Chain :=
  ⟨⟨73968234819346, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73968234819346 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 7838396 (mod 8388608): B = 73972387180306 (mod 79164837199872), clock 43, endpoint 2375143938452 + 2541865828329 z. -/
def route2271 : Chain :=
  ⟨⟨73972387180306, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73972387180306 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 7838731 (mod 8388608): B = 73975548636946 (mod 79164837199872), clock 43, endpoint 87972053636 + 94143178827 z. -/
def route2272 : Chain :=
  ⟨⟨73975548636946, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73975548636946 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 7839164 (mod 8388608): B = 73979634937618 (mod 79164837199872), clock 43, endpoint 263930739248 + 282429536481 z. -/
def route2273 : Chain :=
  ⟨⟨73979634937618, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73979634937618 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 7839198 (mod 8388608): B = 73979955801874 (mod 79164837199872), clock 43, endpoint 263931883967 + 282429536481 z. -/
def route2274 : Chain :=
  ⟨⟨73979955801874, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73979955801874 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 7839790 (mod 8388608): B = 73985542614802 (mod 79164837199872), clock 43, endpoint 263951815556 + 282429536481 z. -/
def route2275 : Chain :=
  ⟨⟨73985542614802, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73985542614802 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 7839940 (mod 8388608): B = 73986958192402 (mod 79164837199872), clock 43, endpoint 263956865789 + 282429536481 z. -/
def route2276 : Chain :=
  ⟨⟨73986958192402, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73986958192402 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 7839983 (mod 8388608): B = 73987363991314 (mod 79164837199872), clock 43, endpoint 87986104508 + 94143178827 z. -/
def route2277 : Chain :=
  ⟨⟨73987363991314, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73987363991314 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23N
