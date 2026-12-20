import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 M: 2279 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23M
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 6724695 (mod 8388608): B = 63462185922322 (mod 79164837199872), clock 43, endpoint 75469515626 + 94143178827 z. -/
def route0 : Chain :=
  ⟨⟨63462185922322, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63462185922322 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 6724858 (mod 8388608): B = 63463724183314 (mod 79164837199872), clock 43, endpoint 8385704993 + 10460353203 z. -/
def route1 : Chain :=
  ⟨⟨63463724183314, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63463724183314 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 6725024 (mod 8388608): B = 63465290755858 (mod 79164837199872), clock 43, endpoint 226419623723 + 282429536481 z. -/
def route2 : Chain :=
  ⟨⟨63465290755858, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63465290755858 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 6726091 (mod 8388608): B = 63475360231186 (mod 79164837199872), clock 43, endpoint 75485182574 + 94143178827 z. -/
def route3 : Chain :=
  ⟨⟨63475360231186, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63475360231186 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 6726985 (mod 8388608): B = 63483797073682 (mod 79164837199872), clock 43, endpoint 226485647111 + 282429536481 z. -/
def route4 : Chain :=
  ⟨⟨63483797073682, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63483797073682 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 6727048 (mod 8388608): B = 63484391616274 (mod 79164837199872), clock 43, endpoint 679463304626 + 847288609443 z. -/
def route5 : Chain :=
  ⟨⟨63484391616274, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63484391616274 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 6727167 (mod 8388608): B = 63485514641170 (mod 79164837199872), clock 43, endpoint 75497258243 + 94143178827 z. -/
def route6 : Chain :=
  ⟨⟨63485514641170, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63485514641170 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 6727379 (mod 8388608): B = 63487515324178 (mod 79164837199872), clock 43, endpoint 226498912391 + 282429536481 z. -/
def route7 : Chain :=
  ⟨⟨63487515324178, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63487515324178 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 6727503 (mod 8388608): B = 63488685534994 (mod 79164837199872), clock 43, endpoint 8389003232 + 10460353203 z. -/
def route8 : Chain :=
  ⟨⟨63488685534994, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63488685534994 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 6727608 (mod 8388608): B = 63489676439314 (mod 79164837199872), clock 43, endpoint 8389134164 + 10460353203 z. -/
def route9 : Chain :=
  ⟨⟨63489676439314, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63489676439314 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 6727936 (mod 8388608): B = 63492771835666 (mod 79164837199872), clock 43, endpoint 226517665592 + 282429536481 z. -/
def route10 : Chain :=
  ⟨⟨63492771835666, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63492771835666 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 6728132 (mod 8388608): B = 63494621523730 (mod 79164837199872), clock 43, endpoint 679572793691 + 847288609443 z. -/
def route11 : Chain :=
  ⟨⟨63494621523730, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63494621523730 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 6728553 (mod 8388608): B = 63498594578194 (mod 79164837199872), clock 43, endpoint 8390312552 + 10460353203 z. -/
def route12 : Chain :=
  ⟨⟨63498594578194, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63498594578194 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 6729151 (mod 8388608): B = 63504238014226 (mod 79164837199872), clock 43, endpoint 75519524162 + 94143178827 z. -/
def route13 : Chain :=
  ⟨⟨63504238014226, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63504238014226 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6729246 (mod 8388608): B = 63505134546706 (mod 79164837199872), clock 43, endpoint 679685312897 + 847288609443 z. -/
def route14 : Chain :=
  ⟨⟨63505134546706, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63505134546706 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6729258 (mod 8388608): B = 63505247792914 (mod 79164837199872), clock 43, endpoint 75520724996 + 94143178827 z. -/
def route15 : Chain :=
  ⟨⟨63505247792914, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63505247792914 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6729326 (mod 8388608): B = 63505889521426 (mod 79164837199872), clock 43, endpoint 679693393271 + 847288609443 z. -/
def route16 : Chain :=
  ⟨⟨63505889521426, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63505889521426 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 6730063 (mod 8388608): B = 63512844726034 (mod 79164837199872), clock 43, endpoint 75529759304 + 94143178827 z. -/
def route17 : Chain :=
  ⟨⟨63512844726034, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63512844726034 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 6730070 (mod 8388608): B = 63512910786322 (mod 79164837199872), clock 43, endpoint 679768540748 + 847288609443 z. -/
def route18 : Chain :=
  ⟨⟨63512910786322, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63512910786322 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 6730114 (mod 8388608): B = 63513326022418 (mod 79164837199872), clock 43, endpoint 25176777221 + 31381059609 z. -/
def route19 : Chain :=
  ⟨⟨63513326022418, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63513326022418 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 6730281 (mod 8388608): B = 63514902032146 (mod 79164837199872), clock 43, endpoint 226596617579 + 282429536481 z. -/
def route20 : Chain :=
  ⟨⟨63514902032146, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63514902032146 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 6730639 (mod 8388608): B = 63518280544018 (mod 79164837199872), clock 43, endpoint 25178741201 + 31381059609 z. -/
def route21 : Chain :=
  ⟨⟨63518280544018, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63518280544018 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6730706 (mod 8388608): B = 63518912835346 (mod 79164837199872), clock 43, endpoint 25178991842 + 31381059609 z. -/
def route22 : Chain :=
  ⟨⟨63518912835346, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63518912835346 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6730811 (mod 8388608): B = 63519903739666 (mod 79164837199872), clock 43, endpoint 25179384638 + 31381059609 z. -/
def route23 : Chain :=
  ⟨⟨63519903739666, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63519903739666 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6730989 (mod 8388608): B = 63521583558418 (mod 79164837199872), clock 43, endpoint 25180050521 + 31381059609 z. -/
def route24 : Chain :=
  ⟨⟨63521583558418, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63521583558418 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6731206 (mod 8388608): B = 63523631427346 (mod 79164837199872), clock 43, endpoint 75542586896 + 94143178827 z. -/
def route25 : Chain :=
  ⟨⟨63523631427346, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63523631427346 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6731343 (mod 8388608): B = 63524924321554 (mod 79164837199872), clock 43, endpoint 679897119701 + 847288609443 z. -/
def route26 : Chain :=
  ⟨⟨63524924321554, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63524924321554 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6731518 (mod 8388608): B = 63526575828754 (mod 79164837199872), clock 43, endpoint 75546088391 + 94143178827 z. -/
def route27 : Chain :=
  ⟨⟨63526575828754, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63526575828754 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6731708 (mod 8388608): B = 63528368893714 (mod 79164837199872), clock 43, endpoint 226644662135 + 282429536481 z. -/
def route28 : Chain :=
  ⟨⟨63528368893714, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63528368893714 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6731844 (mod 8388608): B = 63529652350738 (mod 79164837199872), clock 43, endpoint 679947723038 + 847288609443 z. -/
def route29 : Chain :=
  ⟨⟨63529652350738, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63529652350738 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6732441 (mod 8388608): B = 63535286349586 (mod 79164837199872), clock 43, endpoint 226669340945 + 282429536481 z. -/
def route30 : Chain :=
  ⟨⟨63535286349586, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63535286349586 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6732560 (mod 8388608): B = 63536409374482 (mod 79164837199872), clock 43, endpoint 680020042385 + 847288609443 z. -/
def route31 : Chain :=
  ⟨⟨63536409374482, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63536409374482 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6732699 (mod 8388608): B = 63537721143058 (mod 79164837199872), clock 43, endpoint 6120306738308 + 7625597484987 z. -/
def route32 : Chain :=
  ⟨⟨63537721143058, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63537721143058 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 6733587 (mod 8388608): B = 63546101362450 (mod 79164837199872), clock 43, endpoint 2040371322554 + 2541865828329 z. -/
def route33 : Chain :=
  ⟨⟨63546101362450, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63546101362450 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 6733947 (mod 8388608): B = 63549498748690 (mod 79164837199872), clock 43, endpoint 226720045289 + 282429536481 z. -/
def route34 : Chain :=
  ⟨⟨63549498748690, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63549498748690 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6733988 (mod 8388608): B = 63549885673234 (mod 79164837199872), clock 43, endpoint 680164277060 + 847288609443 z. -/
def route35 : Chain :=
  ⟨⟨63549885673234, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63549885673234 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6734094 (mod 8388608): B = 63550886014738 (mod 79164837199872), clock 43, endpoint 75574998173 + 94143178827 z. -/
def route36 : Chain :=
  ⟨⟨63550886014738, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63550886014738 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6734295 (mod 8388608): B = 63552782888722 (mod 79164837199872), clock 43, endpoint 226731761831 + 282429536481 z. -/
def route37 : Chain :=
  ⟨⟨63552782888722, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63552782888722 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 6734496 (mod 8388608): B = 63554679762706 (mod 79164837199872), clock 43, endpoint 226738529144 + 282429536481 z. -/
def route38 : Chain :=
  ⟨⟨63554679762706, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63554679762706 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6734535 (mod 8388608): B = 63555047812882 (mod 79164837199872), clock 43, endpoint 25193315801 + 31381059609 z. -/
def route39 : Chain :=
  ⟨⟨63555047812882, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63555047812882 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6734653 (mod 8388608): B = 63556161400594 (mod 79164837199872), clock 43, endpoint 75581271686 + 94143178827 z. -/
def route40 : Chain :=
  ⟨⟨63556161400594, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63556161400594 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6734723 (mod 8388608): B = 63556822003474 (mod 79164837199872), clock 43, endpoint 680238515492 + 847288609443 z. -/
def route41 : Chain :=
  ⟨⟨63556822003474, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63556822003474 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6735418 (mod 8388608): B = 63563380846354 (mod 79164837199872), clock 43, endpoint 8398873010 + 10460353203 z. -/
def route42 : Chain :=
  ⟨⟨63563380846354, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63563380846354 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 6735975 (mod 8388608): B = 63568637357842 (mod 79164837199872), clock 43, endpoint 75596108150 + 94143178827 z. -/
def route43 : Chain :=
  ⟨⟨63568637357842, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63568637357842 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 6736042 (mod 8388608): B = 63569269649170 (mod 79164837199872), clock 43, endpoint 680371740659 + 847288609443 z. -/
def route44 : Chain :=
  ⟨⟨63569269649170, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63569269649170 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 6736512 (mod 8388608): B = 63573705125650 (mod 79164837199872), clock 43, endpoint 226806404285 + 282429536481 z. -/
def route45 : Chain :=
  ⟨⟨63573705125650, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63573705125650 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6736914 (mod 8388608): B = 63577498873618 (mod 79164837199872), clock 43, endpoint 75606646304 + 94143178827 z. -/
def route46 : Chain :=
  ⟨⟨63577498873618, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63577498873618 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 6737556 (mod 8388608): B = 63583557545746 (mod 79164837199872), clock 43, endpoint 226841553911 + 282429536481 z. -/
def route47 : Chain :=
  ⟨⟨63583557545746, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63583557545746 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 6737568 (mod 8388608): B = 63583670791954 (mod 79164837199872), clock 43, endpoint 25204661993 + 31381059609 z. -/
def route48 : Chain :=
  ⟨⟨63583670791954, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63583670791954 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 6737810 (mod 8388608): B = 63585954590482 (mod 79164837199872), clock 43, endpoint 25205567294 + 31381059609 z. -/
def route49 : Chain :=
  ⟨⟨63585954590482, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63585954590482 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 6737890 (mod 8388608): B = 63586709565202 (mod 79164837199872), clock 43, endpoint 75617599700 + 94143178827 z. -/
def route50 : Chain :=
  ⟨⟨63586709565202, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63586709565202 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 6737936 (mod 8388608): B = 63587143675666 (mod 79164837199872), clock 43, endpoint 680563043507 + 847288609443 z. -/
def route51 : Chain :=
  ⟨⟨63587143675666, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63587143675666 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 6737993 (mod 8388608): B = 63587681595154 (mod 79164837199872), clock 43, endpoint 75618755642 + 94143178827 z. -/
def route52 : Chain :=
  ⟨⟨63587681595154, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63587681595154 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 6738323 (mod 8388608): B = 63590795865874 (mod 79164837199872), clock 43, endpoint 226867377440 + 282429536481 z. -/
def route53 : Chain :=
  ⟨⟨63590795865874, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63590795865874 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6738368 (mod 8388608): B = 63591220539154 (mod 79164837199872), clock 43, endpoint 226868892509 + 282429536481 z. -/
def route54 : Chain :=
  ⟨⟨63591220539154, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63591220539154 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 6739006 (mod 8388608): B = 63597241462546 (mod 79164837199872), clock 43, endpoint 226890372836 + 282429536481 z. -/
def route55 : Chain :=
  ⟨⟨63597241462546, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63597241462546 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 6739239 (mod 8388608): B = 63599440326418 (mod 79164837199872), clock 43, endpoint 25210913060 + 31381059609 z. -/
def route56 : Chain :=
  ⟨⟨63599440326418, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63599440326418 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 6739246 (mod 8388608): B = 63599506386706 (mod 79164837199872), clock 43, endpoint 75632817737 + 94143178827 z. -/
def route57 : Chain :=
  ⟨⟨63599506386706, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63599506386706 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 6739664 (mod 8388608): B = 63603451129618 (mod 79164837199872), clock 43, endpoint 75637508843 + 94143178827 z. -/
def route58 : Chain :=
  ⟨⟨63603451129618, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63603451129618 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 6739666 (mod 8388608): B = 63603470003986 (mod 79164837199872), clock 43, endpoint 75637531289 + 94143178827 z. -/
def route59 : Chain :=
  ⟨⟨63603470003986, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63603470003986 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 6740480 (mod 8388608): B = 63611151871762 (mod 79164837199872), clock 43, endpoint 226939999799 + 282429536481 z. -/
def route60 : Chain :=
  ⟨⟨63611151871762, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63611151871762 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 6740574 (mod 8388608): B = 63612038967058 (mod 79164837199872), clock 43, endpoint 680829493835 + 847288609443 z. -/
def route61 : Chain :=
  ⟨⟨63612038967058, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63612038967058 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 6740708 (mod 8388608): B = 63613303549714 (mod 79164837199872), clock 43, endpoint 75649225385 + 94143178827 z. -/
def route62 : Chain :=
  ⟨⟨63613303549714, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63613303549714 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 6741153 (mod 8388608): B = 63617503096594 (mod 79164837199872), clock 43, endpoint 226962658514 + 282429536481 z. -/
def route63 : Chain :=
  ⟨⟨63617503096594, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63617503096594 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 6741405 (mod 8388608): B = 63619881266962 (mod 79164837199872), clock 43, endpoint 75657047636 + 94143178827 z. -/
def route64 : Chain :=
  ⟨⟨63619881266962, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63619881266962 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 6742259 (mod 8388608): B = 63627940622098 (mod 79164837199872), clock 43, endpoint 226999895570 + 282429536481 z. -/
def route65 : Chain :=
  ⟨⟨63627940622098, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63627940622098 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 6742276 (mod 8388608): B = 63628101054226 (mod 79164837199872), clock 43, endpoint 75666822644 + 94143178827 z. -/
def route66 : Chain :=
  ⟨⟨63628101054226, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63628101054226 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 6742333 (mod 8388608): B = 63628638973714 (mod 79164837199872), clock 43, endpoint 25222487447 + 31381059609 z. -/
def route67 : Chain :=
  ⟨⟨63628638973714, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63628638973714 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 6742730 (mod 8388608): B = 63632385535762 (mod 79164837199872), clock 43, endpoint 75671917769 + 94143178827 z. -/
def route68 : Chain :=
  ⟨⟨63632385535762, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63632385535762 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 6742791 (mod 8388608): B = 63632961203986 (mod 79164837199872), clock 43, endpoint 25224200786 + 31381059609 z. -/
def route69 : Chain :=
  ⟨⟨63632961203986, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63632961203986 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 6742998 (mod 8388608): B = 63634914701074 (mod 79164837199872), clock 43, endpoint 227024776388 + 282429536481 z. -/
def route70 : Chain :=
  ⟨⟨63634914701074, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63634914701074 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 6743056 (mod 8388608): B = 63635462057746 (mod 79164837199872), clock 43, endpoint 227026729145 + 282429536481 z. -/
def route71 : Chain :=
  ⟨⟨63635462057746, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63635462057746 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 6743559 (mod 8388608): B = 63640208961298 (mod 79164837199872), clock 43, endpoint 227043664262 + 282429536481 z. -/
def route72 : Chain :=
  ⟨⟨63640208961298, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63640208961298 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 6744259 (mod 8388608): B = 63646814990098 (mod 79164837199872), clock 43, endpoint 75689077340 + 94143178827 z. -/
def route73 : Chain :=
  ⟨⟨63646814990098, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63646814990098 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 6744704 (mod 8388608): B = 63651014536978 (mod 79164837199872), clock 43, endpoint 227082214379 + 282429536481 z. -/
def route74 : Chain :=
  ⟨⟨63651014536978, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63651014536978 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 6744902 (mod 8388608): B = 63652883099410 (mod 79164837199872), clock 43, endpoint 227088880688 + 282429536481 z. -/
def route75 : Chain :=
  ⟨⟨63652883099410, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63652883099410 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 6745258 (mod 8388608): B = 63656242736914 (mod 79164837199872), clock 43, endpoint 25233429620 + 31381059609 z. -/
def route76 : Chain :=
  ⟨⟨63656242736914, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63656242736914 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 6745748 (mod 8388608): B = 63660866957074 (mod 79164837199872), clock 43, endpoint 227117364005 + 282429536481 z. -/
def route77 : Chain :=
  ⟨⟨63660866957074, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63660866957074 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 6746058 (mod 8388608): B = 63663792484114 (mod 79164837199872), clock 43, endpoint 25236422351 + 31381059609 z. -/
def route78 : Chain :=
  ⟨⟨63663792484114, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63663792484114 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 6746642 (mod 8388608): B = 63669303799570 (mod 79164837199872), clock 43, endpoint 227147463398 + 282429536481 z. -/
def route79 : Chain :=
  ⟨⟨63669303799570, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63669303799570 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 6746990 (mod 8388608): B = 63672587939602 (mod 79164837199872), clock 43, endpoint 227159179940 + 282429536481 z. -/
def route80 : Chain :=
  ⟨⟨63672587939602, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63672587939602 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 6747214 (mod 8388608): B = 63674701868818 (mod 79164837199872), clock 43, endpoint 227166721622 + 282429536481 z. -/
def route81 : Chain :=
  ⟨⟨63674701868818, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63674701868818 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 6747984 (mod 8388608): B = 63681968500498 (mod 79164837199872), clock 43, endpoint 75730882052 + 94143178827 z. -/
def route82 : Chain :=
  ⟨⟨63681968500498, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63681968500498 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 6748263 (mod 8388608): B = 63684601474834 (mod 79164837199872), clock 43, endpoint 681606118775 + 847288609443 z. -/
def route83 : Chain :=
  ⟨⟨63684601474834, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63684601474834 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 6748495 (mod 8388608): B = 63686790901522 (mod 79164837199872), clock 43, endpoint 25245538958 + 31381059609 z. -/
def route84 : Chain :=
  ⟨⟨63686790901522, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63686790901522 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 6748608 (mod 8388608): B = 63687857303314 (mod 79164837199872), clock 43, endpoint 681640965380 + 847288609443 z. -/
def route85 : Chain :=
  ⟨⟨63687857303314, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63687857303314 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 6749473 (mod 8388608): B = 63696020467474 (mod 79164837199872), clock 43, endpoint 227242778141 + 282429536481 z. -/
def route86 : Chain :=
  ⟨⟨63696020467474, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63696020467474 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 6749481 (mod 8388608): B = 63696095964946 (mod 79164837199872), clock 43, endpoint 75747682496 + 94143178827 z. -/
def route87 : Chain :=
  ⟨⟨63696095964946, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63696095964946 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 6749985 (mod 8388608): B = 63700852305682 (mod 79164837199872), clock 43, endpoint 227260016273 + 282429536481 z. -/
def route88 : Chain :=
  ⟨⟨63700852305682, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63700852305682 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 6750030 (mod 8388608): B = 63701276978962 (mod 79164837199872), clock 43, endpoint 227261531342 + 282429536481 z. -/
def route89 : Chain :=
  ⟨⟨63701276978962, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63701276978962 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 6750302 (mod 8388608): B = 63703843893010 (mod 79164837199872), clock 43, endpoint 681812067296 + 847288609443 z. -/
def route90 : Chain :=
  ⟨⟨63703843893010, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63703843893010 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 6750552 (mod 8388608): B = 63706203189010 (mod 79164837199872), clock 43, endpoint 227279106155 + 282429536481 z. -/
def route91 : Chain :=
  ⟨⟨63706203189010, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63706203189010 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 6750665 (mod 8388608): B = 63707269590802 (mod 79164837199872), clock 43, endpoint 75760970222 + 94143178827 z. -/
def route92 : Chain :=
  ⟨⟨63707269590802, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63707269590802 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 6750793 (mod 8388608): B = 63708477550354 (mod 79164837199872), clock 43, endpoint 25254135578 + 31381059609 z. -/
def route93 : Chain :=
  ⟨⟨63708477550354, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63708477550354 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 6750900 (mod 8388608): B = 63709487329042 (mod 79164837199872), clock 43, endpoint 227290822697 + 282429536481 z. -/
def route94 : Chain :=
  ⟨⟨63709487329042, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63709487329042 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 6750943 (mod 8388608): B = 63709893127954 (mod 79164837199872), clock 43, endpoint 75764090144 + 94143178827 z. -/
def route95 : Chain :=
  ⟨⟨63709893127954, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63709893127954 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 6751105 (mod 8388608): B = 63711421951762 (mod 79164837199872), clock 43, endpoint 25255302743 + 31381059609 z. -/
def route96 : Chain :=
  ⟨⟨63711421951762, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63711421951762 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 6751326 (mod 8388608): B = 63713507569426 (mod 79164837199872), clock 43, endpoint 75768388454 + 94143178827 z. -/
def route97 : Chain :=
  ⟨⟨63713507569426, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63713507569426 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 6751455 (mod 8388608): B = 63714724966162 (mod 79164837199872), clock 43, endpoint 25256612063 + 31381059609 z. -/
def route98 : Chain :=
  ⟨⟨63714724966162, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63714724966162 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 6751551 (mod 8388608): B = 63715630935826 (mod 79164837199872), clock 43, endpoint 227312740712 + 282429536481 z. -/
def route99 : Chain :=
  ⟨⟨63715630935826, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63715630935826 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 6751875 (mod 8388608): B = 63718688583442 (mod 79164837199872), clock 43, endpoint 227323649216 + 282429536481 z. -/
def route100 : Chain :=
  ⟨⟨63718688583442, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63718688583442 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 6752178 (mod 8388608): B = 63721548050194 (mod 79164837199872), clock 43, endpoint 227333850689 + 282429536481 z. -/
def route101 : Chain :=
  ⟨⟨63721548050194, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63721548050194 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 6752254 (mod 8388608): B = 63722265276178 (mod 79164837199872), clock 43, endpoint 25259601053 + 31381059609 z. -/
def route102 : Chain :=
  ⟨⟨63722265276178, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63722265276178 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 6752359 (mod 8388608): B = 63723256180498 (mod 79164837199872), clock 43, endpoint 25259993849 + 31381059609 z. -/
def route103 : Chain :=
  ⟨⟨63723256180498, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63723256180498 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 6752367 (mod 8388608): B = 63723331677970 (mod 79164837199872), clock 43, endpoint 8420007926 + 10460353203 z. -/
def route104 : Chain :=
  ⟨⟨63723331677970, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63723331677970 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 6752500 (mod 8388608): B = 63724586823442 (mod 79164837199872), clock 43, endpoint 682034075567 + 847288609443 z. -/
def route105 : Chain :=
  ⟨⟨63724586823442, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63724586823442 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 6752607 (mod 8388608): B = 63725596602130 (mod 79164837199872), clock 43, endpoint 25260921596 + 31381059609 z. -/
def route106 : Chain :=
  ⟨⟨63725596602130, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63725596602130 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 6753052 (mod 8388608): B = 63729796149010 (mod 79164837199872), clock 43, endpoint 682089830147 + 847288609443 z. -/
def route107 : Chain :=
  ⟨⟨63729796149010, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63729796149010 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 6753315 (mod 8388608): B = 63732278128402 (mod 79164837199872), clock 43, endpoint 682116394376 + 847288609443 z. -/
def route108 : Chain :=
  ⟨⟨63732278128402, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63732278128402 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 6753326 (mod 8388608): B = 63732381937426 (mod 79164837199872), clock 43, endpoint 227372501810 + 282429536481 z. -/
def route109 : Chain :=
  ⟨⟨63732381937426, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63732381937426 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 6753513 (mod 8388608): B = 63734146690834 (mod 79164837199872), clock 43, endpoint 8421436955 + 10460353203 z. -/
def route110 : Chain :=
  ⟨⟨63734146690834, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63734146690834 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 6753667 (mod 8388608): B = 63735600017170 (mod 79164837199872), clock 43, endpoint 682151948021 + 847288609443 z. -/
def route111 : Chain :=
  ⟨⟨63735600017170, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63735600017170 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 6753705 (mod 8388608): B = 63735958630162 (mod 79164837199872), clock 43, endpoint 75795087359 + 94143178827 z. -/
def route112 : Chain :=
  ⟨⟨63735958630162, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63735958630162 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 6753814 (mod 8388608): B = 63736987283218 (mod 79164837199872), clock 43, endpoint 227388931904 + 282429536481 z. -/
def route113 : Chain :=
  ⟨⟨63736987283218, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63736987283218 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 6754146 (mod 8388608): B = 63740120428306 (mod 79164837199872), clock 43, endpoint 75800036585 + 94143178827 z. -/
def route114 : Chain :=
  ⟨⟨63740120428306, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63740120428306 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 6754224 (mod 8388608): B = 63740856528658 (mod 79164837199872), clock 43, endpoint 682208207624 + 847288609443 z. -/
def route115 : Chain :=
  ⟨⟨63740856528658, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63740856528658 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 6754290 (mod 8388608): B = 63741479382802 (mod 79164837199872), clock 43, endpoint 682214873933 + 847288609443 z. -/
def route116 : Chain :=
  ⟨⟨63741479382802, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63741479382802 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 6754383 (mod 8388608): B = 63742357040914 (mod 79164837199872), clock 43, endpoint 25267565459 + 31381059609 z. -/
def route117 : Chain :=
  ⟨⟨63742357040914, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63742357040914 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 6754660 (mod 8388608): B = 63744971140882 (mod 79164837199872), clock 43, endpoint 25268601692 + 31381059609 z. -/
def route118 : Chain :=
  ⟨⟨63744971140882, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63744971140882 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 6755008 (mod 8388608): B = 63748255280914 (mod 79164837199872), clock 43, endpoint 227429131763 + 282429536481 z. -/
def route119 : Chain :=
  ⟨⟨63748255280914, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63748255280914 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 6755158 (mod 8388608): B = 63749670858514 (mod 79164837199872), clock 43, endpoint 2046907637966 + 2541865828329 z. -/
def route120 : Chain :=
  ⟨⟨63749670858514, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63749670858514 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 6755182 (mod 8388608): B = 63749897350930 (mod 79164837199872), clock 43, endpoint 227434990034 + 282429536481 z. -/
def route121 : Chain :=
  ⟨⟨63749897350930, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63749897350930 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 6755536 (mod 8388608): B = 63753238114066 (mod 79164837199872), clock 43, endpoint 682340725757 + 847288609443 z. -/
def route122 : Chain :=
  ⟨⟨63753238114066, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63753238114066 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 6756056 (mod 8388608): B = 63758145449746 (mod 79164837199872), clock 43, endpoint 227464416062 + 282429536481 z. -/
def route123 : Chain :=
  ⟨⟨63758145449746, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63758145449746 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 6756363 (mod 8388608): B = 63761042665234 (mod 79164837199872), clock 43, endpoint 25274972468 + 31381059609 z. -/
def route124 : Chain :=
  ⟨⟨63761042665234, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63761042665234 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 6756371 (mod 8388608): B = 63761118162706 (mod 79164837199872), clock 43, endpoint 682425064658 + 847288609443 z. -/
def route125 : Chain :=
  ⟨⟨63761118162706, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63761118162706 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 6756914 (mod 8388608): B = 63766242553618 (mod 79164837199872), clock 43, endpoint 227493303401 + 282429536481 z. -/
def route126 : Chain :=
  ⟨⟨63766242553618, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63766242553618 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 6756923 (mod 8388608): B = 63766327488274 (mod 79164837199872), clock 43, endpoint 25277067380 + 31381059609 z. -/
def route127 : Chain :=
  ⟨⟨63766327488274, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63766327488274 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 6757071 (mod 8388608): B = 63767724191506 (mod 79164837199872), clock 43, endpoint 75832863104 + 94143178827 z. -/
def route128 : Chain :=
  ⟨⟨63767724191506, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63767724191506 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 6757334 (mod 8388608): B = 63770206170898 (mod 79164837199872), clock 43, endpoint 682522332158 + 847288609443 z. -/
def route129 : Chain :=
  ⟨⟨63770206170898, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63770206170898 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 6757581 (mod 8388608): B = 63772537155346 (mod 79164837199872), clock 43, endpoint 8426509634 + 10460353203 z. -/
def route130 : Chain :=
  ⟨⟨63772537155346, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63772537155346 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 6757657 (mod 8388608): B = 63773254381330 (mod 79164837199872), clock 43, endpoint 8426604404 + 10460353203 z. -/
def route131 : Chain :=
  ⟨⟨63773254381330, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63773254381330 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 6757853 (mod 8388608): B = 63775104069394 (mod 79164837199872), clock 43, endpoint 227524917863 + 282429536481 z. -/
def route132 : Chain :=
  ⟨⟨63775104069394, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63775104069394 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 6758130 (mod 8388608): B = 63777718169362 (mod 79164837199872), clock 43, endpoint 227534243960 + 282429536481 z. -/
def route133 : Chain :=
  ⟨⟨63777718169362, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63777718169362 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 6758327 (mod 8388608): B = 63779577294610 (mod 79164837199872), clock 43, endpoint 75846958868 + 94143178827 z. -/
def route134 : Chain :=
  ⟨⟨63779577294610, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63779577294610 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 6759645 (mod 8388608): B = 63792015503122 (mod 79164837199872), clock 43, endpoint 682755753962 + 847288609443 z. -/
def route135 : Chain :=
  ⟨⟨63792015503122, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63792015503122 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 6759678 (mod 8388608): B = 63792326930194 (mod 79164837199872), clock 43, endpoint 682759087112 + 847288609443 z. -/
def route136 : Chain :=
  ⟨⟨63792326930194, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63792326930194 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 6759940 (mod 8388608): B = 63794799472402 (mod 79164837199872), clock 43, endpoint 227595183446 + 282429536481 z. -/
def route137 : Chain :=
  ⟨⟨63794799472402, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63794799472402 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 6760880 (mod 8388608): B = 63803670425362 (mod 79164837199872), clock 43, endpoint 227626831577 + 282429536481 z. -/
def route138 : Chain :=
  ⟨⟨63803670425362, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63803670425362 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 6761144 (mod 8388608): B = 63806161841938 (mod 79164837199872), clock 43, endpoint 75878573330 + 94143178827 z. -/
def route139 : Chain :=
  ⟨⟨63806161841938, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63806161841938 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 6761179 (mod 8388608): B = 63806492143378 (mod 79164837199872), clock 43, endpoint 75878966126 + 94143178827 z. -/
def route140 : Chain :=
  ⟨⟨63806492143378, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63806492143378 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 6761943 (mod 8388608): B = 63813702151954 (mod 79164837199872), clock 43, endpoint 75887540300 + 94143178827 z. -/
def route141 : Chain :=
  ⟨⟨63813702151954, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63813702151954 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 6762457 (mod 8388608): B = 63818552864530 (mod 79164837199872), clock 43, endpoint 2810863289 + 3486784401 z. -/
def route142 : Chain :=
  ⟨⟨63818552864530, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63818552864530 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 6762480 (mod 8388608): B = 63818769919762 (mod 79164837199872), clock 43, endpoint 2049126306617 + 2541865828329 z. -/
def route143 : Chain :=
  ⟨⟨63818769919762, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63818769919762 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 6762879 (mod 8388608): B = 63822535356178 (mod 79164837199872), clock 43, endpoint 227694134357 + 282429536481 z. -/
def route144 : Chain :=
  ⟨⟨63822535356178, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63822535356178 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 6763127 (mod 8388608): B = 63824875777810 (mod 79164837199872), clock 43, endpoint 75900828026 + 94143178827 z. -/
def route145 : Chain :=
  ⟨⟨63824875777810, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63824875777810 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 6763186 (mod 8388608): B = 63825432571666 (mod 79164837199872), clock 43, endpoint 8433498908 + 10460353203 z. -/
def route146 : Chain :=
  ⟨⟨63825432571666, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63825432571666 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 6763774 (mod 8388608): B = 63830981635858 (mod 79164837199872), clock 43, endpoint 683172802253 + 847288609443 z. -/
def route147 : Chain :=
  ⟨⟨63830981635858, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63830981635858 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 6763931 (mod 8388608): B = 63832463273746 (mod 79164837199872), clock 43, endpoint 227729553329 + 282429536481 z. -/
def route148 : Chain :=
  ⟨⟨63832463273746, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63832463273746 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 6764361 (mod 8388608): B = 63836521262866 (mod 79164837199872), clock 43, endpoint 227744030666 + 282429536481 z. -/
def route149 : Chain :=
  ⟨⟨63836521262866, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63836521262866 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 6764466 (mod 8388608): B = 63837512167186 (mod 79164837199872), clock 43, endpoint 227747565830 + 282429536481 z. -/
def route150 : Chain :=
  ⟨⟨63837512167186, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63837512167186 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 6764604 (mod 8388608): B = 63838814498578 (mod 79164837199872), clock 43, endpoint 227752212044 + 282429536481 z. -/
def route151 : Chain :=
  ⟨⟨63838814498578, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63838814498578 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 6764883 (mod 8388608): B = 63841447472914 (mod 79164837199872), clock 43, endpoint 227761605479 + 282429536481 z. -/
def route152 : Chain :=
  ⟨⟨63841447472914, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63841447472914 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 6765001 (mod 8388608): B = 63842561060626 (mod 79164837199872), clock 43, endpoint 25307286482 + 31381059609 z. -/
def route153 : Chain :=
  ⟨⟨63842561060626, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63842561060626 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 6765008 (mod 8388608): B = 63842627120914 (mod 79164837199872), clock 43, endpoint 75921938003 + 94143178827 z. -/
def route154 : Chain :=
  ⟨⟨63842627120914, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63842627120914 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 6765240 (mod 8388608): B = 63844816547602 (mod 79164837199872), clock 43, endpoint 25308180560 + 31381059609 z. -/
def route155 : Chain :=
  ⟨⟨63844816547602, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63844816547602 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 6765248 (mod 8388608): B = 63844892045074 (mod 79164837199872), clock 43, endpoint 683321683142 + 847288609443 z. -/
def route156 : Chain :=
  ⟨⟨63844892045074, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63844892045074 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 6765393 (mod 8388608): B = 63846260436754 (mod 79164837199872), clock 43, endpoint 75926258759 + 94143178827 z. -/
def route157 : Chain :=
  ⟨⟨63846260436754, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63846260436754 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 6765705 (mod 8388608): B = 63849204838162 (mod 79164837199872), clock 43, endpoint 75929760254 + 94143178827 z. -/
def route158 : Chain :=
  ⟨⟨63849204838162, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63849204838162 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 6765849 (mod 8388608): B = 63850563792658 (mod 79164837199872), clock 43, endpoint 8436819593 + 10460353203 z. -/
def route159 : Chain :=
  ⟨⟨63850563792658, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63850563792658 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 6766852 (mod 8388608): B = 63860029288210 (mod 79164837199872), clock 43, endpoint 75942632738 + 94143178827 z. -/
def route160 : Chain :=
  ⟨⟨63860029288210, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63860029288210 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 6766922 (mod 8388608): B = 63860689891090 (mod 79164837199872), clock 43, endpoint 75943418330 + 94143178827 z. -/
def route161 : Chain :=
  ⟨⟨63860689891090, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63860689891090 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 6767169 (mod 8388608): B = 63863020875538 (mod 79164837199872), clock 43, endpoint 75946190348 + 94143178827 z. -/
def route162 : Chain :=
  ⟨⟨63863020875538, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63863020875538 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 6767617 (mod 8388608): B = 63867248733970 (mod 79164837199872), clock 43, endpoint 25317072713 + 31381059609 z. -/
def route163 : Chain :=
  ⟨⟨63867248733970, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63867248733970 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 6768260 (mod 8388608): B = 63873316843282 (mod 79164837199872), clock 43, endpoint 227875303073 + 282429536481 z. -/
def route164 : Chain :=
  ⟨⟨63873316843282, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63873316843282 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 6768553 (mod 8388608): B = 63876081938194 (mod 79164837199872), clock 43, endpoint 25320574208 + 31381059609 z. -/
def route165 : Chain :=
  ⟨⟨63876081938194, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63876081938194 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 6768572 (mod 8388608): B = 63876261244690 (mod 79164837199872), clock 43, endpoint 2050972268024 + 2541865828329 z. -/
def route166 : Chain :=
  ⟨⟨63876261244690, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63876261244690 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 6768829 (mod 8388608): B = 63878686600978 (mod 79164837199872), clock 43, endpoint 227894460293 + 282429536481 z. -/
def route167 : Chain :=
  ⟨⟨63878686600978, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63878686600978 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 6768993 (mod 8388608): B = 63880234299154 (mod 79164837199872), clock 43, endpoint 227899981883 + 282429536481 z. -/
def route168 : Chain :=
  ⟨⟨63880234299154, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63880234299154 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 6770116 (mod 8388608): B = 63890832256786 (mod 79164837199872), clock 43, endpoint 227937791297 + 282429536481 z. -/
def route169 : Chain :=
  ⟨⟨63890832256786, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63890832256786 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 6770126 (mod 8388608): B = 63890926628626 (mod 79164837199872), clock 43, endpoint 75979375994 + 94143178827 z. -/
def route170 : Chain :=
  ⟨⟨63890926628626, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63890926628626 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 6770218 (mod 8388608): B = 63891794849554 (mod 79164837199872), clock 43, endpoint 25326802829 + 31381059609 z. -/
def route171 : Chain :=
  ⟨⟨63891794849554, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63891794849554 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 6770530 (mod 8388608): B = 63894739250962 (mod 79164837199872), clock 43, endpoint 25327969994 + 31381059609 z. -/
def route172 : Chain :=
  ⟨⟨63894739250962, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63894739250962 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 6770606 (mod 8388608): B = 63895456476946 (mod 79164837199872), clock 43, endpoint 25328254304 + 31381059609 z. -/
def route173 : Chain :=
  ⟨⟨63895456476946, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63895456476946 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 6770748 (mod 8388608): B = 63896796557074 (mod 79164837199872), clock 43, endpoint 683877208844 + 847288609443 z. -/
def route174 : Chain :=
  ⟨⟨63896796557074, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63896796557074 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 6770800 (mod 8388608): B = 63897287290642 (mod 79164837199872), clock 43, endpoint 2051647383260 + 2541865828329 z. -/
def route175 : Chain :=
  ⟨⟨63897287290642, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63897287290642 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 6771168 (mod 8388608): B = 63900760174354 (mod 79164837199872), clock 43, endpoint 75991070090 + 94143178827 z. -/
def route176 : Chain :=
  ⟨⟨63900760174354, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63900760174354 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 6771762 (mod 8388608): B = 63906365861650 (mod 79164837199872), clock 43, endpoint 75997736399 + 94143178827 z. -/
def route177 : Chain :=
  ⟨⟨63906365861650, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63906365861650 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 6771784 (mod 8388608): B = 63906573479698 (mod 79164837199872), clock 43, endpoint 25332661100 + 31381059609 z. -/
def route178 : Chain :=
  ⟨⟨63906573479698, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63906573479698 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 6772036 (mod 8388608): B = 63908951650066 (mod 79164837199872), clock 43, endpoint 684007302863 + 847288609443 z. -/
def route179 : Chain :=
  ⟨⟨63908951650066, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63908951650066 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 6772554 (mod 8388608): B = 63913840111378 (mod 79164837199872), clock 43, endpoint 25335541604 + 31381059609 z. -/
def route180 : Chain :=
  ⟨⟨63913840111378, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63913840111378 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 6772577 (mod 8388608): B = 63914057166610 (mod 79164837199872), clock 43, endpoint 228020648798 + 282429536481 z. -/
def route181 : Chain :=
  ⟨⟨63914057166610, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63914057166610 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 6772727 (mod 8388608): B = 63915472744210 (mod 79164837199872), clock 43, endpoint 228025699031 + 282429536481 z. -/
def route182 : Chain :=
  ⟨⟨63915472744210, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63915472744210 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 6773262 (mod 8388608): B = 63920521637650 (mod 79164837199872), clock 43, endpoint 684131134592 + 847288609443 z. -/
def route183 : Chain :=
  ⟨⟨63920521637650, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63920521637650 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 6773361 (mod 8388608): B = 63921455918866 (mod 79164837199872), clock 43, endpoint 76015681562 + 94143178827 z. -/
def route184 : Chain :=
  ⟨⟨63921455918866, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63921455918866 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 6773853 (mod 8388608): B = 63926099013394 (mod 79164837199872), clock 43, endpoint 76021203152 + 94143178827 z. -/
def route185 : Chain :=
  ⟨⟨63926099013394, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63926099013394 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 6774273 (mod 8388608): B = 63930062630674 (mod 79164837199872), clock 43, endpoint 76025916704 + 94143178827 z. -/
def route186 : Chain :=
  ⟨⟨63930062630674, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63930062630674 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 6774510 (mod 8388608): B = 63932299243282 (mod 79164837199872), clock 43, endpoint 76028576492 + 94143178827 z. -/
def route187 : Chain :=
  ⟨⟨63932299243282, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63932299243282 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 6774569 (mod 8388608): B = 63932856037138 (mod 79164837199872), clock 43, endpoint 25343079545 + 31381059609 z. -/
def route188 : Chain :=
  ⟨⟨63932856037138, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63932856037138 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 6774840 (mod 8388608): B = 63935413514002 (mod 79164837199872), clock 43, endpoint 228096839990 + 282429536481 z. -/
def route189 : Chain :=
  ⟨⟨63935413514002, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63935413514002 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 6775034 (mod 8388608): B = 63937244327698 (mod 79164837199872), clock 43, endpoint 76034457209 + 94143178827 z. -/
def route190 : Chain :=
  ⟨⟨63937244327698, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63937244327698 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 6775102 (mod 8388608): B = 63937886056210 (mod 79164837199872), clock 43, endpoint 76035220355 + 94143178827 z. -/
def route191 : Chain :=
  ⟨⟨63937886056210, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63937886056210 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 6775467 (mod 8388608): B = 63941330628370 (mod 79164837199872), clock 43, endpoint 228117949967 + 282429536481 z. -/
def route192 : Chain :=
  ⟨⟨63941330628370, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63941330628370 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 6776150 (mod 8388608): B = 63947776225042 (mod 79164837199872), clock 43, endpoint 228140945363 + 282429536481 z. -/
def route193 : Chain :=
  ⟨⟨63947776225042, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63947776225042 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 6776183 (mod 8388608): B = 63948087652114 (mod 79164837199872), clock 43, endpoint 76047352139 + 94143178827 z. -/
def route194 : Chain :=
  ⟨⟨63948087652114, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63948087652114 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 6777432 (mod 8388608): B = 63959874694930 (mod 79164837199872), clock 43, endpoint 684552324080 + 847288609443 z. -/
def route195 : Chain :=
  ⟨⟨63959874694930, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63959874694930 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 6777679 (mod 8388608): B = 63962205679378 (mod 79164837199872), clock 43, endpoint 76064141360 + 94143178827 z. -/
def route196 : Chain :=
  ⟨⟨63962205679378, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63962205679378 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 6777835 (mod 8388608): B = 63963677880082 (mod 79164837199872), clock 43, endpoint 228197676323 + 282429536481 z. -/
def route197 : Chain :=
  ⟨⟨63963677880082, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63963677880082 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 6777852 (mod 8388608): B = 63963838312210 (mod 79164837199872), clock 43, endpoint 76066082894 + 94143178827 z. -/
def route198 : Chain :=
  ⟨⟨63963838312210, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63963838312210 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 6778015 (mod 8388608): B = 63965376573202 (mod 79164837199872), clock 43, endpoint 8451990245 + 10460353203 z. -/
def route199 : Chain :=
  ⟨⟨63965376573202, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63965376573202 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 6778286 (mod 8388608): B = 63967934050066 (mod 79164837199872), clock 43, endpoint 228212860691 + 282429536481 z. -/
def route200 : Chain :=
  ⟨⟨63967934050066, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63967934050066 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 6778894 (mod 8388608): B = 63973671857938 (mod 79164837199872), clock 43, endpoint 684699992912 + 847288609443 z. -/
def route201 : Chain :=
  ⟨⟨63973671857938, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63973671857938 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 6778989 (mod 8388608): B = 63974568390418 (mod 79164837199872), clock 43, endpoint 8453204795 + 10460353203 z. -/
def route202 : Chain :=
  ⟨⟨63974568390418, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63974568390418 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 6779132 (mod 8388608): B = 63975917907730 (mod 79164837199872), clock 43, endpoint 228241344008 + 282429536481 z. -/
def route203 : Chain :=
  ⟨⟨63975917907730, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63975917907730 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 6779140 (mod 8388608): B = 63975993405202 (mod 79164837199872), clock 43, endpoint 76080537785 + 94143178827 z. -/
def route204 : Chain :=
  ⟨⟨63975993405202, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63975993405202 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 6779165 (mod 8388608): B = 63976229334802 (mod 79164837199872), clock 43, endpoint 25360272785 + 31381059609 z. -/
def route205 : Chain :=
  ⟨⟨63976229334802, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63976229334802 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 6779226 (mod 8388608): B = 63976805003026 (mod 79164837199872), clock 43, endpoint 228244508822 + 282429536481 z. -/
def route206 : Chain :=
  ⟨⟨63976805003026, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63976805003026 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 6779300 (mod 8388608): B = 63977503354642 (mod 79164837199872), clock 43, endpoint 684741000809 + 847288609443 z. -/
def route207 : Chain :=
  ⟨⟨63977503354642, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63977503354642 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 6779430 (mod 8388608): B = 63978730188562 (mod 79164837199872), clock 43, endpoint 76083792380 + 94143178827 z. -/
def route208 : Chain :=
  ⟨⟨63978730188562, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63978730188562 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 6779708 (mod 8388608): B = 63981353725714 (mod 79164837199872), clock 43, endpoint 2054346632144 + 2541865828329 z. -/
def route209 : Chain :=
  ⟨⟨63981353725714, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63981353725714 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 6779791 (mod 8388608): B = 63982137011986 (mod 79164837199872), clock 43, endpoint 8454204866 + 10460353203 z. -/
def route210 : Chain :=
  ⟨⟨63982137011986, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63982137011986 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 6780050 (mod 8388608): B = 63984581242642 (mod 79164837199872), clock 43, endpoint 76090750481 + 94143178827 z. -/
def route211 : Chain :=
  ⟨⟨63984581242642, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63984581242642 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 6780445 (mod 8388608): B = 63988308930322 (mod 79164837199872), clock 43, endpoint 228285550388 + 282429536481 z. -/
def route212 : Chain :=
  ⟨⟨63988308930322, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63988308930322 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 6781001 (mod 8388608): B = 63993556004626 (mod 79164837199872), clock 43, endpoint 228304269920 + 282429536481 z. -/
def route213 : Chain :=
  ⟨⟨63993556004626, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63993556004626 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 6781101 (mod 8388608): B = 63994499723026 (mod 79164837199872), clock 43, endpoint 76102545581 + 94143178827 z. -/
def route214 : Chain :=
  ⟨⟨63994499723026, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63994499723026 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 6781218 (mod 8388608): B = 63995603873554 (mod 79164837199872), clock 43, endpoint 25367952881 + 31381059609 z. -/
def route215 : Chain :=
  ⟨⟨63995603873554, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63995603873554 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 6781263 (mod 8388608): B = 63996028546834 (mod 79164837199872), clock 43, endpoint 684939272987 + 847288609443 z. -/
def route216 : Chain :=
  ⟨⟨63996028546834, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63996028546834 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 6781296 (mod 8388608): B = 63996339973906 (mod 79164837199872), clock 43, endpoint 684942606137 + 847288609443 z. -/
def route217 : Chain :=
  ⟨⟨63996339973906, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63996339973906 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 6781534 (mod 8388608): B = 63998586023698 (mod 79164837199872), clock 43, endpoint 228322215083 + 282429536481 z. -/
def route218 : Chain :=
  ⟨⟨63998586023698, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63998586023698 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 6781696 (mod 8388608): B = 64000114847506 (mod 79164837199872), clock 43, endpoint 2054949024017 + 2541865828329 z. -/
def route219 : Chain :=
  ⟨⟨64000114847506, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64000114847506 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 6781739 (mod 8388608): B = 64000520646418 (mod 79164837199872), clock 43, endpoint 8456633966 + 10460353203 z. -/
def route220 : Chain :=
  ⟨⟨64000520646418, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64000520646418 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 6781810 (mod 8388608): B = 64001190686482 (mod 79164837199872), clock 43, endpoint 25370167502 + 31381059609 z. -/
def route221 : Chain :=
  ⟨⟨64001190686482, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64001190686482 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 6782062 (mod 8388608): B = 64003568856850 (mod 79164837199872), clock 43, endpoint 685019975717 + 847288609443 z. -/
def route222 : Chain :=
  ⟨⟨64003568856850, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64003568856850 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 6782685 (mod 8388608): B = 64009448222482 (mod 79164837199872), clock 43, endpoint 25373440802 + 31381059609 z. -/
def route223 : Chain :=
  ⟨⟨64009448222482, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64009448222482 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 6782695 (mod 8388608): B = 64009542594322 (mod 79164837199872), clock 43, endpoint 76120434632 + 94143178827 z. -/
def route224 : Chain :=
  ⟨⟨64009542594322, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64009542594322 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 6782960 (mod 8388608): B = 64012043448082 (mod 79164837199872), clock 43, endpoint 685110677912 + 847288609443 z. -/
def route225 : Chain :=
  ⟨⟨64012043448082, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64012043448082 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 6783306 (mod 8388608): B = 64015308713746 (mod 79164837199872), clock 43, endpoint 25375763909 + 31381059609 z. -/
def route226 : Chain :=
  ⟨⟨64015308713746, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64015308713746 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 6783387 (mod 8388608): B = 64016073125650 (mod 79164837199872), clock 43, endpoint 76128200768 + 94143178827 z. -/
def route227 : Chain :=
  ⟨⟨64016073125650, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64016073125650 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 6783389 (mod 8388608): B = 64016092000018 (mod 79164837199872), clock 43, endpoint 76128223214 + 94143178827 z. -/
def route228 : Chain :=
  ⟨⟨64016092000018, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64016092000018 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 6783591 (mod 8388608): B = 64017998311186 (mod 79164837199872), clock 43, endpoint 8458943357 + 10460353203 z. -/
def route229 : Chain :=
  ⟨⟨64017998311186, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64017998311186 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 6784073 (mod 8388608): B = 64022547033874 (mod 79164837199872), clock 43, endpoint 25378633190 + 31381059609 z. -/
def route230 : Chain :=
  ⟨⟨64022547033874, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64022547033874 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 6784178 (mod 8388608): B = 64023537938194 (mod 79164837199872), clock 43, endpoint 25379025986 + 31381059609 z. -/
def route231 : Chain :=
  ⟨⟨64023537938194, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64023537938194 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 6784257 (mod 8388608): B = 64024283475730 (mod 79164837199872), clock 43, endpoint 76137964553 + 94143178827 z. -/
def route232 : Chain :=
  ⟨⟨64024283475730, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64024283475730 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 6784399 (mod 8388608): B = 64025623555858 (mod 79164837199872), clock 43, endpoint 76139558183 + 94143178827 z. -/
def route233 : Chain :=
  ⟨⟨64025623555858, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64025623555858 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 6784435 (mod 8388608): B = 64025963294482 (mod 79164837199872), clock 43, endpoint 228419886602 + 282429536481 z. -/
def route234 : Chain :=
  ⟨⟨64025963294482, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64025963294482 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 6784622 (mod 8388608): B = 64027728047890 (mod 79164837199872), clock 43, endpoint 685278547679 + 847288609443 z. -/
def route235 : Chain :=
  ⟨⟨64027728047890, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64027728047890 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 6784673 (mod 8388608): B = 64028209344274 (mod 79164837199872), clock 43, endpoint 685283698919 + 847288609443 z. -/
def route236 : Chain :=
  ⟨⟨64028209344274, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64028209344274 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 6784830 (mod 8388608): B = 64029690982162 (mod 79164837199872), clock 43, endpoint 228433185551 + 282429536481 z. -/
def route237 : Chain :=
  ⟨⟨64029690982162, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64029690982162 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 6784865 (mod 8388608): B = 64030021283602 (mod 79164837199872), clock 43, endpoint 228434363939 + 282429536481 z. -/
def route238 : Chain :=
  ⟨⟨64030021283602, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64030021283602 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 6785023 (mod 8388608): B = 64031512358674 (mod 79164837199872), clock 43, endpoint 76146561173 + 94143178827 z. -/
def route239 : Chain :=
  ⟨⟨64031512358674, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64031512358674 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 6785720 (mod 8388608): B = 64038090075922 (mod 79164837199872), clock 43, endpoint 76154383424 + 94143178827 z. -/
def route240 : Chain :=
  ⟨⟨64038090075922, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64038090075922 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 6785792 (mod 8388608): B = 64038769553170 (mod 79164837199872), clock 43, endpoint 2056190169440 + 2541865828329 z. -/
def route241 : Chain :=
  ⟨⟨64038769553170, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64038769553170 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 6785817 (mod 8388608): B = 64039005482770 (mod 79164837199872), clock 43, endpoint 25385157344 + 31381059609 z. -/
def route242 : Chain :=
  ⟨⟨64039005482770, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64039005482770 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 6785908 (mod 8388608): B = 64039864266514 (mod 79164837199872), clock 43, endpoint 2056225319066 + 2541865828329 z. -/
def route243 : Chain :=
  ⟨⟨64039864266514, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64039864266514 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 6785990 (mod 8388608): B = 64040638115602 (mod 79164837199872), clock 43, endpoint 228472240691 + 282429536481 z. -/
def route244 : Chain :=
  ⟨⟨64040638115602, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64040638115602 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 6786237 (mod 8388608): B = 64042969100050 (mod 79164837199872), clock 43, endpoint 25386728528 + 31381059609 z. -/
def route245 : Chain :=
  ⟨⟨64042969100050, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64042969100050 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 6786900 (mod 8388608): B = 64049225953042 (mod 79164837199872), clock 43, endpoint 6169577726918 + 7625597484987 z. -/
def route246 : Chain :=
  ⟨⟨64049225953042, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64049225953042 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 6787968 (mod 8388608): B = 64059304865554 (mod 79164837199872), clock 43, endpoint 685616509316 + 847288609443 z. -/
def route247 : Chain :=
  ⟨⟨64059304865554, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64059304865554 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 6788297 (mod 8388608): B = 64062409699090 (mod 79164837199872), clock 43, endpoint 76183304429 + 94143178827 z. -/
def route248 : Chain :=
  ⟨⟨64062409699090, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64062409699090 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 6788574 (mod 8388608): B = 64065023799058 (mod 79164837199872), clock 43, endpoint 76186413128 + 94143178827 z. -/
def route249 : Chain :=
  ⟨⟨64065023799058, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64065023799058 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 6788678 (mod 8388608): B = 64066005266194 (mod 79164837199872), clock 43, endpoint 76187580293 + 94143178827 z. -/
def route250 : Chain :=
  ⟨⟨64066005266194, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64066005266194 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 6788777 (mod 8388608): B = 64066939547410 (mod 79164837199872), clock 43, endpoint 25396230449 + 31381059609 z. -/
def route251 : Chain :=
  ⟨⟨64066939547410, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64066939547410 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 6789166 (mod 8388608): B = 64070610611986 (mod 79164837199872), clock 43, endpoint 76193056991 + 94143178827 z. -/
def route252 : Chain :=
  ⟨⟨64070610611986, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64070610611986 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 6789239 (mod 8388608): B = 64071299526418 (mod 79164837199872), clock 43, endpoint 228581628752 + 282429536481 z. -/
def route253 : Chain :=
  ⟨⟨64071299526418, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64071299526418 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 6789481 (mod 8388608): B = 64073583324946 (mod 79164837199872), clock 43, endpoint 76196592155 + 94143178827 z. -/
def route254 : Chain :=
  ⟨⟨64073583324946, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64073583324946 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 6789854 (mod 8388608): B = 64077103394578 (mod 79164837199872), clock 43, endpoint 228602334710 + 282429536481 z. -/
def route255 : Chain :=
  ⟨⟨64077103394578, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64077103394578 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 6790016 (mod 8388608): B = 64078632218386 (mod 79164837199872), clock 43, endpoint 2057470100660 + 2541865828329 z. -/
def route256 : Chain :=
  ⟨⟨64078632218386, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64078632218386 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 6790190 (mod 8388608): B = 64080274288402 (mod 79164837199872), clock 43, endpoint 2057522825099 + 2541865828329 z. -/
def route257 : Chain :=
  ⟨⟨64080274288402, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64080274288402 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 6790446 (mod 8388608): B = 64082690207506 (mod 79164837199872), clock 43, endpoint 228622266299 + 282429536481 z. -/
def route258 : Chain :=
  ⟨⟨64082690207506, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64082690207506 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 6790655 (mod 8388608): B = 64084662578962 (mod 79164837199872), clock 43, endpoint 228629302958 + 282429536481 z. -/
def route259 : Chain :=
  ⟨⟨64084662578962, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64084662578962 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 6790678 (mod 8388608): B = 64084879634194 (mod 79164837199872), clock 43, endpoint 2057670695945 + 2541865828329 z. -/
def route260 : Chain :=
  ⟨⟨64084879634194, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64084879634194 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 6790992 (mod 8388608): B = 64087842909970 (mod 79164837199872), clock 43, endpoint 228640649150 + 282429536481 z. -/
def route261 : Chain :=
  ⟨⟨64087842909970, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64087842909970 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 6791098 (mod 8388608): B = 64088843251474 (mod 79164837199872), clock 43, endpoint 228644217983 + 282429536481 z. -/
def route262 : Chain :=
  ⟨⟨64088843251474, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64088843251474 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 6791150 (mod 8388608): B = 64089333985042 (mod 79164837199872), clock 43, endpoint 76215322910 + 94143178827 z. -/
def route263 : Chain :=
  ⟨⟨64089333985042, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64089333985042 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 6791672 (mod 8388608): B = 64094260195090 (mod 79164837199872), clock 43, endpoint 76221181181 + 94143178827 z. -/
def route264 : Chain :=
  ⟨⟨64094260195090, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64094260195090 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 6792163 (mod 8388608): B = 64098893852434 (mod 79164837199872), clock 43, endpoint 228680074640 + 282429536481 z. -/
def route265 : Chain :=
  ⟨⟨64098893852434, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64098893852434 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 6792452 (mod 8388608): B = 64101621198610 (mod 79164837199872), clock 43, endpoint 686069414270 + 847288609443 z. -/
def route266 : Chain :=
  ⟨⟨64101621198610, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64101621198610 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 6792683 (mod 8388608): B = 64103801188114 (mod 79164837199872), clock 43, endpoint 76232527373 + 94143178827 z. -/
def route267 : Chain :=
  ⟨⟨64103801188114, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64103801188114 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 6792750 (mod 8388608): B = 64104433479442 (mod 79164837199872), clock 43, endpoint 686099513666 + 847288609443 z. -/
def route268 : Chain :=
  ⟨⟨64104433479442, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64104433479442 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 6792817 (mod 8388608): B = 64105065770770 (mod 79164837199872), clock 43, endpoint 228702093659 + 282429536481 z. -/
def route269 : Chain :=
  ⟨⟨64105065770770, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64105065770770 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 6793115 (mod 8388608): B = 64107878051602 (mod 79164837199872), clock 43, endpoint 228712126790 + 282429536481 z. -/
def route270 : Chain :=
  ⟨⟨64107878051602, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64107878051602 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 6793313 (mod 8388608): B = 64109746614034 (mod 79164837199872), clock 43, endpoint 76239597701 + 94143178827 z. -/
def route271 : Chain :=
  ⟨⟨64109746614034, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64109746614034 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 6793343 (mod 8388608): B = 64110029729554 (mod 79164837199872), clock 43, endpoint 76239934382 + 94143178827 z. -/
def route272 : Chain :=
  ⟨⟨64110029729554, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64110029729554 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 6793619 (mod 8388608): B = 64112634392338 (mod 79164837199872), clock 43, endpoint 6175685580518 + 7625597484987 z. -/
def route273 : Chain :=
  ⟨⟨64112634392338, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64112634392338 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 6793740 (mod 8388608): B = 64113776291602 (mod 79164837199872), clock 43, endpoint 686199508289 + 847288609443 z. -/
def route274 : Chain :=
  ⟨⟨64113776291602, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64113776291602 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 6793902 (mod 8388608): B = 64115305115410 (mod 79164837199872), clock 43, endpoint 76246207895 + 94143178827 z. -/
def route275 : Chain :=
  ⟨⟨64115305115410, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64115305115410 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 6793951 (mod 8388608): B = 64115767537426 (mod 79164837199872), clock 43, endpoint 228740273426 + 282429536481 z. -/
def route276 : Chain :=
  ⟨⟨64115767537426, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64115767537426 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 6793953 (mod 8388608): B = 64115786411794 (mod 79164837199872), clock 43, endpoint 228740340764 + 282429536481 z. -/
def route277 : Chain :=
  ⟨⟨64115786411794, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64115786411794 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 6794052 (mod 8388608): B = 64116720693010 (mod 79164837199872), clock 43, endpoint 686231021747 + 847288609443 z. -/
def route278 : Chain :=
  ⟨⟨64116720693010, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64116720693010 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 6794112 (mod 8388608): B = 64117286924050 (mod 79164837199872), clock 43, endpoint 2058711246083 + 2541865828329 z. -/
def route279 : Chain :=
  ⟨⟨64117286924050, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64117286924050 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 6794275 (mod 8388608): B = 64118825185042 (mod 79164837199872), clock 43, endpoint 228751181930 + 282429536481 z. -/
def route280 : Chain :=
  ⟨⟨64118825185042, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64118825185042 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 6795175 (mod 8388608): B = 64127318650642 (mod 79164837199872), clock 43, endpoint 228781483337 + 282429536481 z. -/
def route281 : Chain :=
  ⟨⟨64127318650642, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64127318650642 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 6795186 (mod 8388608): B = 64127422459666 (mod 79164837199872), clock 43, endpoint 686345561048 + 847288609443 z. -/
def route282 : Chain :=
  ⟨⟨64127422459666, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64127422459666 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 6795223 (mod 8388608): B = 64127771635474 (mod 79164837199872), clock 43, endpoint 76261033136 + 94143178827 z. -/
def route283 : Chain :=
  ⟨⟨64127771635474, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64127771635474 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 6795594 (mod 8388608): B = 64131272830738 (mod 79164837199872), clock 43, endpoint 8473910753 + 10460353203 z. -/
def route284 : Chain :=
  ⟨⟨64131272830738, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64131272830738 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 6795691 (mod 8388608): B = 64132188237586 (mod 79164837199872), clock 43, endpoint 2059189705226 + 2541865828329 z. -/
def route285 : Chain :=
  ⟨⟨64132188237586, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64132188237586 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 6796111 (mod 8388608): B = 64136151854866 (mod 79164837199872), clock 43, endpoint 228812996792 + 282429536481 z. -/
def route286 : Chain :=
  ⟨⟨64136151854866, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64136151854866 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 6796547 (mod 8388608): B = 64140266467090 (mod 79164837199872), clock 43, endpoint 76275892046 + 94143178827 z. -/
def route287 : Chain :=
  ⟨⟨64140266467090, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64140266467090 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 6796598 (mod 8388608): B = 64140747763474 (mod 79164837199872), clock 43, endpoint 228829393217 + 282429536481 z. -/
def route288 : Chain :=
  ⟨⟨64140747763474, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64140747763474 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 6797242 (mod 8388608): B = 64146825309970 (mod 79164837199872), clock 43, endpoint 76283691851 + 94143178827 z. -/
def route289 : Chain :=
  ⟨⟨64146825309970, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64146825309970 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 6797572 (mod 8388608): B = 64149939580690 (mod 79164837199872), clock 43, endpoint 228862186067 + 282429536481 z. -/
def route290 : Chain :=
  ⟨⟨64149939580690, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64149939580690 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 6797613 (mod 8388608): B = 64150326505234 (mod 79164837199872), clock 43, endpoint 25429285163 + 31381059609 z. -/
def route291 : Chain :=
  ⟨⟨64150326505234, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64150326505234 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 6797696 (mod 8388608): B = 64151109791506 (mod 79164837199872), clock 43, endpoint 76288786976 + 94143178827 z. -/
def route292 : Chain :=
  ⟨⟨64151109791506, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64151109791506 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 6797871 (mod 8388608): B = 64152761298706 (mod 79164837199872), clock 43, endpoint 76290750956 + 94143178827 z. -/
def route293 : Chain :=
  ⟨⟨64152761298706, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64152761298706 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 6797936 (mod 8388608): B = 64153374715666 (mod 79164837199872), clock 43, endpoint 686623323899 + 847288609443 z. -/
def route294 : Chain :=
  ⟨⟨64153374715666, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64153374715666 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 6798324 (mod 8388608): B = 64157036343058 (mod 79164837199872), clock 43, endpoint 2059987541132 + 2541865828329 z. -/
def route295 : Chain :=
  ⟨⟨64157036343058, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64157036343058 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 6798476 (mod 8388608): B = 64158470795026 (mod 79164837199872), clock 43, endpoint 228892622141 + 282429536481 z. -/
def route296 : Chain :=
  ⟨⟨64158470795026, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64158470795026 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 6798544 (mod 8388608): B = 64159112523538 (mod 79164837199872), clock 43, endpoint 686684734739 + 847288609443 z. -/
def route297 : Chain :=
  ⟨⟨64159112523538, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64159112523538 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 6798775 (mod 8388608): B = 64161292513042 (mod 79164837199872), clock 43, endpoint 76300896314 + 94143178827 z. -/
def route298 : Chain :=
  ⟨⟨64161292513042, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64161292513042 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 6798980 (mod 8388608): B = 64163227135762 (mod 79164837199872), clock 43, endpoint 686728772777 + 847288609443 z. -/
def route299 : Chain :=
  ⟨⟨64163227135762, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64163227135762 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 6799259 (mod 8388608): B = 64165860110098 (mod 79164837199872), clock 43, endpoint 686756953082 + 847288609443 z. -/
def route300 : Chain :=
  ⟨⟨64165860110098, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64165860110098 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 6799851 (mod 8388608): B = 64171446923026 (mod 79164837199872), clock 43, endpoint 686816747849 + 847288609443 z. -/
def route301 : Chain :=
  ⟨⟨64171446923026, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64171446923026 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 6799939 (mod 8388608): B = 64172277395218 (mod 79164837199872), clock 43, endpoint 686825636258 + 847288609443 z. -/
def route302 : Chain :=
  ⟨⟨64172277395218, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64172277395218 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 6800094 (mod 8388608): B = 64173740158738 (mod 79164837199872), clock 43, endpoint 686841291983 + 847288609443 z. -/
def route303 : Chain :=
  ⟨⟨64173740158738, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64173740158738 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 6800147 (mod 8388608): B = 64174240329490 (mod 79164837199872), clock 43, endpoint 228948881744 + 282429536481 z. -/
def route304 : Chain :=
  ⟨⟨64174240329490, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64174240329490 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 6801156 (mod 8388608): B = 64183762448146 (mod 79164837199872), clock 43, endpoint 228982852982 + 282429536481 z. -/
def route305 : Chain :=
  ⟨⟨64183762448146, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64183762448146 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 6801560 (mod 8388608): B = 64187575070482 (mod 79164837199872), clock 43, endpoint 76332151649 + 94143178827 z. -/
def route306 : Chain :=
  ⟨⟨64187575070482, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64187575070482 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 6801582 (mod 8388608): B = 64187782688530 (mod 79164837199872), clock 43, endpoint 25444132850 + 31381059609 z. -/
def route307 : Chain :=
  ⟨⟨64187782688530, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64187782688530 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 6801663 (mod 8388608): B = 64188547100434 (mod 79164837199872), clock 43, endpoint 76333307591 + 94143178827 z. -/
def route308 : Chain :=
  ⟨⟨64188547100434, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64188547100434 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 6801993 (mod 8388608): B = 64191661371154 (mod 79164837199872), clock 43, endpoint 229011033287 + 282429536481 z. -/
def route309 : Chain :=
  ⟨⟨64191661371154, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64191661371154 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 6802255 (mod 8388608): B = 64194133913362 (mod 79164837199872), clock 43, endpoint 76339951454 + 94143178827 z. -/
def route310 : Chain :=
  ⟨⟨64194133913362, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64194133913362 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 6802408 (mod 8388608): B = 64195577802514 (mod 79164837199872), clock 43, endpoint 687075016796 + 847288609443 z. -/
def route311 : Chain :=
  ⟨⟨64195577802514, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64195577802514 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 6802575 (mod 8388608): B = 64197153812242 (mod 79164837199872), clock 43, endpoint 76343542733 + 94143178827 z. -/
def route312 : Chain :=
  ⟨⟨64197153812242, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64197153812242 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 6802795 (mod 8388608): B = 64199229992722 (mod 79164837199872), clock 43, endpoint 229038035204 + 282429536481 z. -/
def route313 : Chain :=
  ⟨⟨64199229992722, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64199229992722 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 6803218 (mod 8388608): B = 64203221921554 (mod 79164837199872), clock 43, endpoint 25450252985 + 31381059609 z. -/
def route314 : Chain :=
  ⟨⟨64203221921554, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64203221921554 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 6803506 (mod 8388608): B = 64205939830546 (mod 79164837199872), clock 43, endpoint 687185919929 + 847288609443 z. -/
def route315 : Chain :=
  ⟨⟨64205939830546, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64205939830546 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 6803508 (mod 8388608): B = 64205958704914 (mod 79164837199872), clock 43, endpoint 76354013549 + 94143178827 z. -/
def route316 : Chain :=
  ⟨⟨64205958704914, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64205958704914 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 6803821 (mod 8388608): B = 64208912543506 (mod 79164837199872), clock 43, endpoint 2828056529 + 3486784401 z. -/
def route317 : Chain :=
  ⟨⟨64208912543506, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64208912543506 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 6804480 (mod 8388608): B = 64215131647762 (mod 79164837199872), clock 43, endpoint 687284298479 + 847288609443 z. -/
def route318 : Chain :=
  ⟨⟨64215131647762, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64215131647762 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 6804627 (mod 8388608): B = 64216518913810 (mod 79164837199872), clock 43, endpoint 687299146166 + 847288609443 z. -/
def route319 : Chain :=
  ⟨⟨64216518913810, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64216518913810 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 6804761 (mod 8388608): B = 64217783496466 (mod 79164837199872), clock 43, endpoint 25456025216 + 31381059609 z. -/
def route320 : Chain :=
  ⟨⟨64217783496466, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64217783496466 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 6805124 (mod 8388608): B = 64221209194258 (mod 79164837199872), clock 43, endpoint 2062048036466 + 2541865828329 z. -/
def route321 : Chain :=
  ⟨⟨64221209194258, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64221209194258 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 6805180 (mod 8388608): B = 64221737676562 (mod 79164837199872), clock 43, endpoint 687355001750 + 847288609443 z. -/
def route322 : Chain :=
  ⟨⟨64221737676562, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64221737676562 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 6805725 (mod 8388608): B = 64226880941842 (mod 79164837199872), clock 43, endpoint 8486543819 + 10460353203 z. -/
def route323 : Chain :=
  ⟨⟨64226880941842, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64226880941842 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 6805822 (mod 8388608): B = 64227796348690 (mod 79164837199872), clock 43, endpoint 229139948918 + 282429536481 z. -/
def route324 : Chain :=
  ⟨⟨64227796348690, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64227796348690 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 6805891 (mod 8388608): B = 64228447514386 (mod 79164837199872), clock 43, endpoint 229142272025 + 282429536481 z. -/
def route325 : Chain :=
  ⟨⟨64228447514386, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64228447514386 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 6805933 (mod 8388608): B = 64228843876114 (mod 79164837199872), clock 43, endpoint 25460409566 + 31381059609 z. -/
def route326 : Chain :=
  ⟨⟨64228843876114, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64228843876114 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 6806064 (mod 8388608): B = 64230080147218 (mod 79164837199872), clock 43, endpoint 2062332869645 + 2541865828329 z. -/
def route327 : Chain :=
  ⟨⟨64230080147218, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64230080147218 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 6806076 (mod 8388608): B = 64230193393426 (mod 79164837199872), clock 43, endpoint 229148500646 + 282429536481 z. -/
def route328 : Chain :=
  ⟨⟨64230193393426, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64230193393426 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 6806127 (mod 8388608): B = 64230674689810 (mod 79164837199872), clock 43, endpoint 76383405911 + 94143178827 z. -/
def route329 : Chain :=
  ⟨⟨64230674689810, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64230674689810 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 6806575 (mod 8388608): B = 64234902548242 (mod 79164837199872), clock 43, endpoint 25462811234 + 31381059609 z. -/
def route330 : Chain :=
  ⟨⟨64234902548242, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64234902548242 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 6806770 (mod 8388608): B = 64236742799122 (mod 79164837199872), clock 43, endpoint 25463540711 + 31381059609 z. -/
def route331 : Chain :=
  ⟨⟨64236742799122, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64236742799122 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 6807016 (mod 8388608): B = 64239064346386 (mod 79164837199872), clock 43, endpoint 229180148777 + 282429536481 z. -/
def route332 : Chain :=
  ⟨⟨64239064346386, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64239064346386 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 6807300 (mod 8388608): B = 64241744506642 (mod 79164837199872), clock 43, endpoint 687569131658 + 847288609443 z. -/
def route333 : Chain :=
  ⟨⟨64241744506642, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64241744506642 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 6807330 (mod 8388608): B = 64242027622162 (mod 79164837199872), clock 43, endpoint 25465635623 + 31381059609 z. -/
def route334 : Chain :=
  ⟨⟨64242027622162, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64242027622162 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 6807563 (mod 8388608): B = 64244226486034 (mod 79164837199872), clock 43, endpoint 229198565297 + 282429536481 z. -/
def route335 : Chain :=
  ⟨⟨64244226486034, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64244226486034 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 6808349 (mod 8388608): B = 64251644112658 (mod 79164837199872), clock 43, endpoint 76408342841 + 94143178827 z. -/
def route336 : Chain :=
  ⟨⟨64251644112658, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64251644112658 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 6808625 (mod 8388608): B = 64254248775442 (mod 79164837199872), clock 43, endpoint 76411440317 + 94143178827 z. -/
def route337 : Chain :=
  ⟨⟨64254248775442, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64254248775442 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 6808731 (mod 8388608): B = 64255249116946 (mod 79164837199872), clock 43, endpoint 76412629928 + 94143178827 z. -/
def route338 : Chain :=
  ⟨⟨64255249116946, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64255249116946 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 6809790 (mod 8388608): B = 64265243094802 (mod 79164837199872), clock 43, endpoint 229273544432 + 282429536481 z. -/
def route339 : Chain :=
  ⟨⟨64265243094802, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64265243094802 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 6810347 (mod 8388608): B = 64270499606290 (mod 79164837199872), clock 43, endpoint 229292297633 + 282429536481 z. -/
def route340 : Chain :=
  ⟨⟨64270499606290, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64270499606290 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 6810834 (mod 8388608): B = 64275095514898 (mod 79164837199872), clock 43, endpoint 229308694058 + 282429536481 z. -/
def route341 : Chain :=
  ⟨⟨64275095514898, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64275095514898 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 6811222 (mod 8388608): B = 64278757142290 (mod 79164837199872), clock 43, endpoint 687965271986 + 847288609443 z. -/
def route342 : Chain :=
  ⟨⟨64278757142290, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64278757142290 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 6811379 (mod 8388608): B = 64280238780178 (mod 79164837199872), clock 43, endpoint 76442347748 + 94143178827 z. -/
def route343 : Chain :=
  ⟨⟨64280238780178, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64280238780178 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 6811472 (mod 8388608): B = 64281116438290 (mod 79164837199872), clock 43, endpoint 229330174385 + 282429536481 z. -/
def route344 : Chain :=
  ⟨⟨64281116438290, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64281116438290 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 6811774 (mod 8388608): B = 64283966467858 (mod 79164837199872), clock 43, endpoint 229340342189 + 282429536481 z. -/
def route345 : Chain :=
  ⟨⟨64283966467858, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64283966467858 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 6811890 (mod 8388608): B = 64285061181202 (mod 79164837199872), clock 43, endpoint 229344247703 + 282429536481 z. -/
def route346 : Chain :=
  ⟨⟨64285061181202, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64285061181202 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 6812009 (mod 8388608): B = 64286184206098 (mod 79164837199872), clock 43, endpoint 76449418076 + 94143178827 z. -/
def route347 : Chain :=
  ⟨⟨64286184206098, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64286184206098 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 6813063 (mod 8388608): B = 64296130998034 (mod 79164837199872), clock 43, endpoint 229383740531 + 282429536481 z. -/
def route348 : Chain :=
  ⟨⟨64296130998034, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64296130998034 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 6813151 (mod 8388608): B = 64296961470226 (mod 79164837199872), clock 43, endpoint 76462234445 + 94143178827 z. -/
def route349 : Chain :=
  ⟨⟨64296961470226, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64296961470226 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 6813152 (mod 8388608): B = 64296970907410 (mod 79164837199872), clock 43, endpoint 76462245668 + 94143178827 z. -/
def route350 : Chain :=
  ⟨⟨64296970907410, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64296970907410 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 6813360 (mod 8388608): B = 64298933841682 (mod 79164837199872), clock 43, endpoint 76464579998 + 94143178827 z. -/
def route351 : Chain :=
  ⟨⟨64298933841682, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64298933841682 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 6813526 (mod 8388608): B = 64300500414226 (mod 79164837199872), clock 43, endpoint 229399328918 + 282429536481 z. -/
def route352 : Chain :=
  ⟨⟨64300500414226, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64300500414226 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 6813827 (mod 8388608): B = 64303341006610 (mod 79164837199872), clock 43, endpoint 2064685167479 + 2541865828329 z. -/
def route353 : Chain :=
  ⟨⟨64303341006610, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64303341006610 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 6813986 (mod 8388608): B = 64304841518866 (mod 79164837199872), clock 43, endpoint 688244448908 + 847288609443 z. -/
def route354 : Chain :=
  ⟨⟨64304841518866, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64304841518866 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 6814222 (mod 8388608): B = 64307068694290 (mod 79164837199872), clock 43, endpoint 229422762002 + 282429536481 z. -/
def route355 : Chain :=
  ⟨⟨64307068694290, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64307068694290 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 6814234 (mod 8388608): B = 64307181940498 (mod 79164837199872), clock 43, endpoint 76474388675 + 94143178827 z. -/
def route356 : Chain :=
  ⟨⟨64307181940498, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64307181940498 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 6814281 (mod 8388608): B = 64307625488146 (mod 79164837199872), clock 43, endpoint 229424748428 + 282429536481 z. -/
def route357 : Chain :=
  ⟨⟨64307625488146, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64307625488146 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 6814463 (mod 8388608): B = 64309343055634 (mod 79164837199872), clock 43, endpoint 25492319561 + 31381059609 z. -/
def route358 : Chain :=
  ⟨⟨64309343055634, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64309343055634 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 6814775 (mod 8388608): B = 64312287457042 (mod 79164837199872), clock 43, endpoint 25493486726 + 31381059609 z. -/
def route359 : Chain :=
  ⟨⟨64312287457042, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64312287457042 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 6815086 (mod 8388608): B = 64315222421266 (mod 79164837199872), clock 43, endpoint 688355554043 + 847288609443 z. -/
def route360 : Chain :=
  ⟨⟨64315222421266, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64315222421266 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 6815360 (mod 8388608): B = 64317808209682 (mod 79164837199872), clock 43, endpoint 229461076442 + 282429536481 z. -/
def route361 : Chain :=
  ⟨⟨64317808209682, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64317808209682 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 6815918 (mod 8388608): B = 64323074158354 (mod 79164837199872), clock 43, endpoint 229479863312 + 282429536481 z. -/
def route362 : Chain :=
  ⟨⟨64323074158354, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64323074158354 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 6816067 (mod 8388608): B = 64324480298770 (mod 79164837199872), clock 43, endpoint 229484879876 + 282429536481 z. -/
def route363 : Chain :=
  ⟨⟨64324480298770, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64324480298770 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 6816335 (mod 8388608): B = 64327009464082 (mod 79164837199872), clock 43, endpoint 2065445126651 + 2541865828329 z. -/
def route364 : Chain :=
  ⟨⟨64327009464082, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64327009464082 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 6816586 (mod 8388608): B = 64329378197266 (mod 79164837199872), clock 43, endpoint 25500261521 + 31381059609 z. -/
def route365 : Chain :=
  ⟨⟨64329378197266, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64329378197266 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 6816698 (mod 8388608): B = 64330435161874 (mod 79164837199872), clock 43, endpoint 229506124526 + 282429536481 z. -/
def route366 : Chain :=
  ⟨⟨64330435161874, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64330435161874 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 6816900 (mod 8388608): B = 64332341473042 (mod 79164837199872), clock 43, endpoint 688538776520 + 847288609443 z. -/
def route367 : Chain :=
  ⟨⟨64332341473042, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64332341473042 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 6817259 (mod 8388608): B = 64335729422098 (mod 79164837199872), clock 43, endpoint 76508337467 + 94143178827 z. -/
def route368 : Chain :=
  ⟨⟨64335729422098, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64335729422098 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 6817315 (mod 8388608): B = 64336257904402 (mod 79164837199872), clock 43, endpoint 688580693459 + 847288609443 z. -/
def route369 : Chain :=
  ⟨⟨64336257904402, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64336257904402 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 6817375 (mod 8388608): B = 64336824135442 (mod 79164837199872), clock 43, endpoint 76509639308 + 94143178827 z. -/
def route370 : Chain :=
  ⟨⟨64336824135442, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64336824135442 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 6817667 (mod 8388608): B = 64339579793170 (mod 79164837199872), clock 43, endpoint 688616247104 + 847288609443 z. -/
def route371 : Chain :=
  ⟨⟨64339579793170, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64339579793170 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 6817676 (mod 8388608): B = 64339664727826 (mod 79164837199872), clock 43, endpoint 76513017350 + 94143178827 z. -/
def route372 : Chain :=
  ⟨⟨64339664727826, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64339664727826 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 6818006 (mod 8388608): B = 64342778998546 (mod 79164837199872), clock 43, endpoint 229550162564 + 282429536481 z. -/
def route373 : Chain :=
  ⟨⟨64342778998546, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64342778998546 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 6818110 (mod 8388608): B = 64343760465682 (mod 79164837199872), clock 43, endpoint 229553664059 + 282429536481 z. -/
def route374 : Chain :=
  ⟨⟨64343760465682, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64343760465682 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 6818397 (mod 8388608): B = 64346468937490 (mod 79164837199872), clock 43, endpoint 25507036316 + 31381059609 z. -/
def route375 : Chain :=
  ⟨⟨64346468937490, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64346468937490 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 6818863 (mod 8388608): B = 64350866665234 (mod 79164837199872), clock 43, endpoint 8502926528 + 10460353203 z. -/
def route376 : Chain :=
  ⟨⟨64350866665234, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64350866665234 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 6819259 (mod 8388608): B = 64354603790098 (mod 79164837199872), clock 43, endpoint 229592348849 + 282429536481 z. -/
def route377 : Chain :=
  ⟨⟨64354603790098, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64354603790098 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 6819322 (mod 8388608): B = 64355198332690 (mod 79164837199872), clock 43, endpoint 25510496663 + 31381059609 z. -/
def route378 : Chain :=
  ⟨⟨64355198332690, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64355198332690 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 6819548 (mod 8388608): B = 64357331136274 (mod 79164837199872), clock 43, endpoint 229602078965 + 282429536481 z. -/
def route379 : Chain :=
  ⟨⟨64357331136274, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64357331136274 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 6819966 (mod 8388608): B = 64361275879186 (mod 79164837199872), clock 43, endpoint 229616152283 + 282429536481 z. -/
def route380 : Chain :=
  ⟨⟨64361275879186, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64361275879186 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 6820079 (mod 8388608): B = 64362342280978 (mod 79164837199872), clock 43, endpoint 76539985598 + 94143178827 z. -/
def route381 : Chain :=
  ⟨⟨64362342280978, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64362342280978 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 6820103 (mod 8388608): B = 64362568773394 (mod 79164837199872), clock 43, endpoint 25513418315 + 31381059609 z. -/
def route382 : Chain :=
  ⟨⟨64362568773394, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64362568773394 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 6820310 (mod 8388608): B = 64364522270482 (mod 79164837199872), clock 43, endpoint 25514192684 + 31381059609 z. -/
def route383 : Chain :=
  ⟨⟨64364522270482, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64364522270482 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 6820393 (mod 8388608): B = 64365305556754 (mod 79164837199872), clock 43, endpoint 76543509539 + 94143178827 z. -/
def route384 : Chain :=
  ⟨⟨64365305556754, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64365305556754 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 6820431 (mod 8388608): B = 64365664169746 (mod 79164837199872), clock 43, endpoint 76543936004 + 94143178827 z. -/
def route385 : Chain :=
  ⟨⟨64365664169746, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64365664169746 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 6820775 (mod 8388608): B = 64368910561042 (mod 79164837199872), clock 43, endpoint 688930169636 + 847288609443 z. -/
def route386 : Chain :=
  ⟨⟨64368910561042, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64368910561042 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 6821042 (mod 8388608): B = 64371430289170 (mod 79164837199872), clock 43, endpoint 25516931033 + 31381059609 z. -/
def route387 : Chain :=
  ⟨⟨64371430289170, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64371430289170 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 6821208 (mod 8388608): B = 64372996861714 (mod 79164837199872), clock 43, endpoint 229657968218 + 282429536481 z. -/
def route388 : Chain :=
  ⟨⟨64372996861714, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64372996861714 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 6821289 (mod 8388608): B = 64373761273618 (mod 79164837199872), clock 43, endpoint 8505951680 + 10460353203 z. -/
def route389 : Chain :=
  ⟨⟨64373761273618, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64373761273618 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 6821482 (mod 8388608): B = 64375582650130 (mod 79164837199872), clock 43, endpoint 76555731104 + 94143178827 z. -/
def route390 : Chain :=
  ⟨⟨64375582650130, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64375582650130 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 6822272 (mod 8388608): B = 64383038025490 (mod 79164837199872), clock 43, endpoint 76564597070 + 94143178827 z. -/
def route391 : Chain :=
  ⟨⟨64383038025490, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64383038025490 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 6822473 (mod 8388608): B = 64384934899474 (mod 79164837199872), clock 43, endpoint 229700558522 + 282429536481 z. -/
def route392 : Chain :=
  ⟨⟨64384934899474, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64384934899474 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 6823019 (mod 8388608): B = 64390087601938 (mod 79164837199872), clock 43, endpoint 229718941373 + 282429536481 z. -/
def route393 : Chain :=
  ⟨⟨64390087601938, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64390087601938 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 6823177 (mod 8388608): B = 64391578677010 (mod 79164837199872), clock 43, endpoint 76574753651 + 94143178827 z. -/
def route394 : Chain :=
  ⟨⟨64391578677010, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64391578677010 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 6823229 (mod 8388608): B = 64392069410578 (mod 79164837199872), clock 43, endpoint 229726011701 + 282429536481 z. -/
def route395 : Chain :=
  ⟨⟨64392069410578, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64392069410578 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 6823270 (mod 8388608): B = 64392456335122 (mod 79164837199872), clock 43, endpoint 25525265789 + 31381059609 z. -/
def route396 : Chain :=
  ⟨⟨64392456335122, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64392456335122 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 6823401 (mod 8388608): B = 64393692606226 (mod 79164837199872), clock 43, endpoint 18608276013374 + 22876792454961 z. -/
def route397 : Chain :=
  ⟨⟨64393692606226, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64393692606226 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 6823406 (mod 8388608): B = 64393739792146 (mod 79164837199872), clock 43, endpoint 689195912924 + 847288609443 z. -/
def route398 : Chain :=
  ⟨⟨64393739792146, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64393739792146 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 6823638 (mod 8388608): B = 64395929218834 (mod 79164837199872), clock 43, endpoint 689219346008 + 847288609443 z. -/
def route399 : Chain :=
  ⟨⟨64395929218834, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64395929218834 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 6824004 (mod 8388608): B = 64399383228178 (mod 79164837199872), clock 43, endpoint 229752104573 + 282429536481 z. -/
def route400 : Chain :=
  ⟨⟨64399383228178, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64399383228178 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 6824430 (mod 8388608): B = 64403403468562 (mod 79164837199872), clock 43, endpoint 76588815746 + 94143178827 z. -/
def route401 : Chain :=
  ⟨⟨64403403468562, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64403403468562 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 6824534 (mod 8388608): B = 64404384935698 (mod 79164837199872), clock 43, endpoint 76589982911 + 94143178827 z. -/
def route402 : Chain :=
  ⟨⟨64404384935698, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64404384935698 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 6824690 (mod 8388608): B = 64405857136402 (mod 79164837199872), clock 43, endpoint 229775200976 + 282429536481 z. -/
def route403 : Chain :=
  ⟨⟨64405857136402, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64405857136402 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 6824871 (mod 8388608): B = 64407565266706 (mod 79164837199872), clock 43, endpoint 25531254992 + 31381059609 z. -/
def route404 : Chain :=
  ⟨⟨64407565266706, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64407565266706 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 6824943 (mod 8388608): B = 64408244743954 (mod 79164837199872), clock 43, endpoint 2836836038 + 3486784401 z. -/
def route405 : Chain :=
  ⟨⟨64408244743954, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64408244743954 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 6824944 (mod 8388608): B = 64408254181138 (mod 79164837199872), clock 43, endpoint 229783752704 + 282429536481 z. -/
def route406 : Chain :=
  ⟨⟨64408254181138, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64408254181138 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 6825441 (mod 8388608): B = 64412944461586 (mod 79164837199872), clock 43, endpoint 76600161938 + 94143178827 z. -/
def route407 : Chain :=
  ⟨⟨64412944461586, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64412944461586 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 6825490 (mod 8388608): B = 64413406883602 (mod 79164837199872), clock 43, endpoint 229802135555 + 282429536481 z. -/
def route408 : Chain :=
  ⟨⟨64413406883602, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64413406883602 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 6825710 (mod 8388608): B = 64415483064082 (mod 79164837199872), clock 43, endpoint 229809542564 + 282429536481 z. -/
def route409 : Chain :=
  ⟨⟨64415483064082, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64415483064082 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 6826217 (mod 8388608): B = 64420267716370 (mod 79164837199872), clock 43, endpoint 76608870788 + 94143178827 z. -/
def route410 : Chain :=
  ⟨⟨64420267716370, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64420267716370 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 6826302 (mod 8388608): B = 64421069877010 (mod 79164837199872), clock 43, endpoint 229829474153 + 282429536481 z. -/
def route411 : Chain :=
  ⟨⟨64421069877010, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64421069877010 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 6826326 (mod 8388608): B = 64421296369426 (mod 79164837199872), clock 43, endpoint 229830282191 + 282429536481 z. -/
def route412 : Chain :=
  ⟨⟨64421296369426, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64421296369426 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 6826419 (mod 8388608): B = 64422174027538 (mod 79164837199872), clock 43, endpoint 689500240004 + 847288609443 z. -/
def route413 : Chain :=
  ⟨⟨64422174027538, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64422174027538 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 6826542 (mod 8388608): B = 64423334801170 (mod 79164837199872), clock 43, endpoint 25537506059 + 31381059609 z. -/
def route414 : Chain :=
  ⟨⟨64423334801170, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64423334801170 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 6826615 (mod 8388608): B = 64424023715602 (mod 79164837199872), clock 43, endpoint 229840012307 + 282429536481 z. -/
def route415 : Chain :=
  ⟨⟨64424023715602, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64424023715602 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 6826963 (mod 8388608): B = 64427307855634 (mod 79164837199872), clock 43, endpoint 229851728849 + 282429536481 z. -/
def route416 : Chain :=
  ⟨⟨64427307855634, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64427307855634 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 6827079 (mod 8388608): B = 64428402568978 (mod 79164837199872), clock 43, endpoint 229855634363 + 282429536481 z. -/
def route417 : Chain :=
  ⟨⟨64428402568978, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64428402568978 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 6827145 (mod 8388608): B = 64429025423122 (mod 79164837199872), clock 43, endpoint 76619285489 + 94143178827 z. -/
def route418 : Chain :=
  ⟨⟨64429025423122, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64429025423122 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 6827598 (mod 8388608): B = 64433300467474 (mod 79164837199872), clock 43, endpoint 76624369391 + 94143178827 z. -/
def route419 : Chain :=
  ⟨⟨64433300467474, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64433300467474 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 6827773 (mod 8388608): B = 64434951974674 (mod 79164837199872), clock 43, endpoint 25542111125 + 31381059609 z. -/
def route420 : Chain :=
  ⟨⟨64434951974674, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64434951974674 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 6827842 (mod 8388608): B = 64435603140370 (mod 79164837199872), clock 43, endpoint 76627107740 + 94143178827 z. -/
def route421 : Chain :=
  ⟨⟨64435603140370, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64435603140370 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 6828031 (mod 8388608): B = 64437386768146 (mod 79164837199872), clock 43, endpoint 229887686513 + 282429536481 z. -/
def route422 : Chain :=
  ⟨⟨64437386768146, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64437386768146 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 6828066 (mod 8388608): B = 64437717069586 (mod 79164837199872), clock 43, endpoint 229888864901 + 282429536481 z. -/
def route423 : Chain :=
  ⟨⟨64437717069586, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64437717069586 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 6828512 (mod 8388608): B = 64441926053650 (mod 79164837199872), clock 43, endpoint 689711642786 + 847288609443 z. -/
def route424 : Chain :=
  ⟨⟨64441926053650, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64441926053650 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 6828671 (mod 8388608): B = 64443426565906 (mod 79164837199872), clock 43, endpoint 25545470465 + 31381059609 z. -/
def route425 : Chain :=
  ⟨⟨64443426565906, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64443426565906 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 6829063 (mod 8388608): B = 64447125942034 (mod 79164837199872), clock 43, endpoint 76640810708 + 94143178827 z. -/
def route426 : Chain :=
  ⟨⟨64447125942034, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64447125942034 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 6829214 (mod 8388608): B = 64448550956818 (mod 79164837199872), clock 43, endpoint 229927516022 + 282429536481 z. -/
def route427 : Chain :=
  ⟨⟨64448550956818, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64448550956818 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 6829252 (mod 8388608): B = 64448909569810 (mod 79164837199872), clock 43, endpoint 2069359158728 + 2541865828329 z. -/
def route428 : Chain :=
  ⟨⟨64448909569810, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64448909569810 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 6829273 (mod 8388608): B = 64449107750674 (mod 79164837199872), clock 43, endpoint 76643167484 + 94143178827 z. -/
def route429 : Chain :=
  ⟨⟨64449107750674, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64449107750674 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 6829400 (mod 8388608): B = 64450306273042 (mod 79164837199872), clock 43, endpoint 229933778312 + 282429536481 z. -/
def route430 : Chain :=
  ⟨⟨64450306273042, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64450306273042 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 6829426 (mod 8388608): B = 64450551639826 (mod 79164837199872), clock 43, endpoint 229934653688 + 282429536481 z. -/
def route431 : Chain :=
  ⟨⟨64450551639826, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64450551639826 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 6829435 (mod 8388608): B = 64450636574482 (mod 79164837199872), clock 43, endpoint 25548328523 + 31381059609 z. -/
def route432 : Chain :=
  ⟨⟨64450636574482, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64450636574482 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 6829719 (mod 8388608): B = 64453316734738 (mod 79164837199872), clock 43, endpoint 689833555427 + 847288609443 z. -/
def route433 : Chain :=
  ⟨⟨64453316734738, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64453316734738 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 6830003 (mod 8388608): B = 64455996894994 (mod 79164837199872), clock 43, endpoint 229954080251 + 282429536481 z. -/
def route434 : Chain :=
  ⟨⟨64455996894994, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64455996894994 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 6830059 (mod 8388608): B = 64456525377298 (mod 79164837199872), clock 43, endpoint 25550662853 + 31381059609 z. -/
def route435 : Chain :=
  ⟨⟨64456525377298, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64456525377298 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 6830115 (mod 8388608): B = 64457053859602 (mod 79164837199872), clock 43, endpoint 2069620659827 + 2541865828329 z. -/
def route436 : Chain :=
  ⟨⟨64457053859602, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64457053859602 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 6830639 (mod 8388608): B = 64461998944018 (mod 79164837199872), clock 43, endpoint 76658497748 + 94143178827 z. -/
def route437 : Chain :=
  ⟨⟨64461998944018, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64461998944018 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 6830651 (mod 8388608): B = 64462112190226 (mod 79164837199872), clock 43, endpoint 25552877474 + 31381059609 z. -/
def route438 : Chain :=
  ⟨⟨64462112190226, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64462112190226 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 6830887 (mod 8388608): B = 64464339365650 (mod 79164837199872), clock 43, endpoint 229983842963 + 282429536481 z. -/
def route439 : Chain :=
  ⟨⟨64464339365650, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64464339365650 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 6831049 (mod 8388608): B = 64465868189458 (mod 79164837199872), clock 43, endpoint 76663099073 + 94143178827 z. -/
def route440 : Chain :=
  ⟨⟨64465868189458, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64465868189458 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 6832223 (mod 8388608): B = 64476947443474 (mod 79164837199872), clock 43, endpoint 25558758191 + 31381059609 z. -/
def route441 : Chain :=
  ⟨⟨64476947443474, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64476947443474 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 6832263 (mod 8388608): B = 64477324930834 (mod 79164837199872), clock 43, endpoint 76676723480 + 94143178827 z. -/
def route442 : Chain :=
  ⟨⟨64477324930834, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64477324930834 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 6832653 (mod 8388608): B = 64481005432594 (mod 79164837199872), clock 43, endpoint 76681100351 + 94143178827 z. -/
def route443 : Chain :=
  ⟨⟨64481005432594, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64481005432594 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 6833020 (mod 8388608): B = 64484468879122 (mod 79164837199872), clock 43, endpoint 230055657284 + 282429536481 z. -/
def route444 : Chain :=
  ⟨⟨64484468879122, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64484468879122 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 6833044 (mod 8388608): B = 64484695371538 (mod 79164837199872), clock 43, endpoint 230056465322 + 282429536481 z. -/
def route445 : Chain :=
  ⟨⟨64484695371538, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64484695371538 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 6833245 (mod 8388608): B = 64486592245522 (mod 79164837199872), clock 43, endpoint 76687744214 + 94143178827 z. -/
def route446 : Chain :=
  ⟨⟨64486592245522, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64486592245522 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 6833403 (mod 8388608): B = 64488083320594 (mod 79164837199872), clock 43, endpoint 230068552214 + 282429536481 z. -/
def route447 : Chain :=
  ⟨⟨64488083320594, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64488083320594 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 6833481 (mod 8388608): B = 64488819420946 (mod 79164837199872), clock 43, endpoint 76690392779 + 94143178827 z. -/
def route448 : Chain :=
  ⟨⟨64488819420946, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64488819420946 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 6833899 (mod 8388608): B = 64492764163858 (mod 79164837199872), clock 43, endpoint 76695083885 + 94143178827 z. -/
def route449 : Chain :=
  ⟨⟨64492764163858, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64492764163858 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 6833915 (mod 8388608): B = 64492915158802 (mod 79164837199872), clock 43, endpoint 690257371034 + 847288609443 z. -/
def route450 : Chain :=
  ⟨⟨64492915158802, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64492915158802 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 6834128 (mod 8388608): B = 64494925278994 (mod 79164837199872), clock 43, endpoint 690278885030 + 847288609443 z. -/
def route451 : Chain :=
  ⟨⟨64494925278994, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64494925278994 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 6834305 (mod 8388608): B = 64496595660562 (mod 79164837199872), clock 43, endpoint 25566546773 + 31381059609 z. -/
def route452 : Chain :=
  ⟨⟨64496595660562, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64496595660562 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 6834401 (mod 8388608): B = 64497501630226 (mod 79164837199872), clock 43, endpoint 2070919377920 + 2541865828329 z. -/
def route453 : Chain :=
  ⟨⟨64497501630226, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64497501630226 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 6834862 (mod 8388608): B = 64501852172050 (mod 79164837199872), clock 43, endpoint 25568630462 + 31381059609 z. -/
def route454 : Chain :=
  ⟨⟨64501852172050, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64501852172050 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 6834875 (mod 8388608): B = 64501974855442 (mod 79164837199872), clock 43, endpoint 76706037281 + 94143178827 z. -/
def route455 : Chain :=
  ⟨⟨64501974855442, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64501974855442 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 6835177 (mod 8388608): B = 64504824885010 (mod 79164837199872), clock 43, endpoint 25569808850 + 31381059609 z. -/
def route456 : Chain :=
  ⟨⟨64504824885010, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64504824885010 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 6835890 (mod 8388608): B = 64511553597202 (mod 79164837199872), clock 43, endpoint 76717428365 + 94143178827 z. -/
def route457 : Chain :=
  ⟨⟨64511553597202, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64511553597202 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 6835919 (mod 8388608): B = 64511827275538 (mod 79164837199872), clock 43, endpoint 76717753823 + 94143178827 z. -/
def route458 : Chain :=
  ⟨⟨64511827275538, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64511827275538 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 6836329 (mod 8388608): B = 64515696520978 (mod 79164837199872), clock 43, endpoint 25574118383 + 31381059609 z. -/
def route459 : Chain :=
  ⟨⟨64515696520978, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64515696520978 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 6836352 (mod 8388608): B = 64515913576210 (mod 79164837199872), clock 43, endpoint 230167839809 + 282429536481 z. -/
def route460 : Chain :=
  ⟨⟨64515913576210, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64515913576210 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 6836971 (mod 8388608): B = 64521755193106 (mod 79164837199872), clock 43, endpoint 690566041316 + 847288609443 z. -/
def route461 : Chain :=
  ⟨⟨64521755193106, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64521755193106 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 6836978 (mod 8388608): B = 64521821253394 (mod 79164837199872), clock 43, endpoint 230188916117 + 282429536481 z. -/
def route462 : Chain :=
  ⟨⟨64521821253394, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64521821253394 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 6837084 (mod 8388608): B = 64522821594898 (mod 79164837199872), clock 43, endpoint 230192484950 + 282429536481 z. -/
def route463 : Chain :=
  ⟨⟨64522821594898, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64522821594898 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 6837476 (mod 8388608): B = 64526520971026 (mod 79164837199872), clock 43, endpoint 230205682892 + 282429536481 z. -/
def route464 : Chain :=
  ⟨⟨64526520971026, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64526520971026 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 6838112 (mod 8388608): B = 64532523020050 (mod 79164837199872), clock 43, endpoint 76742365295 + 94143178827 z. -/
def route465 : Chain :=
  ⟨⟨64532523020050, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64532523020050 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 6838230 (mod 8388608): B = 64533636607762 (mod 79164837199872), clock 43, endpoint 2072079618599 + 2541865828329 z. -/
def route466 : Chain :=
  ⟨⟨64533636607762, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64533636607762 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 6838239 (mod 8388608): B = 64533721542418 (mod 79164837199872), clock 43, endpoint 25581263528 + 31381059609 z. -/
def route467 : Chain :=
  ⟨⟨64533721542418, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64533721542418 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 6838475 (mod 8388608): B = 64535948717842 (mod 79164837199872), clock 43, endpoint 230239317449 + 282429536481 z. -/
def route468 : Chain :=
  ⟨⟨64535948717842, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64535948717842 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 6838697 (mod 8388608): B = 64538043772690 (mod 79164837199872), clock 43, endpoint 25582976867 + 31381059609 z. -/
def route469 : Chain :=
  ⟨⟨64538043772690, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64538043772690 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 6839223 (mod 8388608): B = 64543007731474 (mod 79164837199872), clock 43, endpoint 690793503842 + 847288609443 z. -/
def route470 : Chain :=
  ⟨⟨64543007731474, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64543007731474 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 6840175 (mod 8388608): B = 64551991930642 (mod 79164837199872), clock 43, endpoint 8529501980 + 10460353203 z. -/
def route471 : Chain :=
  ⟨⟨64551991930642, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64551991930642 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 6840644 (mod 8388608): B = 64556417969938 (mod 79164837199872), clock 43, endpoint 230312343827 + 282429536481 z. -/
def route472 : Chain :=
  ⟨⟨64556417969938, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64556417969938 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 6841070 (mod 8388608): B = 64560438210322 (mod 79164837199872), clock 43, endpoint 76775562164 + 94143178827 z. -/
def route473 : Chain :=
  ⟨⟨64560438210322, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64560438210322 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 6841172 (mod 8388608): B = 64561400803090 (mod 79164837199872), clock 43, endpoint 2072971085840 + 2541865828329 z. -/
def route474 : Chain :=
  ⟨⟨64561400803090, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64561400803090 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 6841367 (mod 8388608): B = 64563241053970 (mod 79164837199872), clock 43, endpoint 230336685953 + 282429536481 z. -/
def route475 : Chain :=
  ⟨⟨64563241053970, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64563241053970 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 6841629 (mod 8388608): B = 64565713596178 (mod 79164837199872), clock 43, endpoint 76781835677 + 94143178827 z. -/
def route476 : Chain :=
  ⟨⟨64565713596178, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64565713596178 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 6841652 (mod 8388608): B = 64565930651410 (mod 79164837199872), clock 43, endpoint 691038844190 + 847288609443 z. -/
def route477 : Chain :=
  ⟨⟨64565930651410, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64565930651410 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 6841934 (mod 8388608): B = 64568591937298 (mod 79164837199872), clock 43, endpoint 25595086205 + 31381059609 z. -/
def route478 : Chain :=
  ⟨⟨64568591937298, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64568591937298 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 6841956 (mod 8388608): B = 64568799555346 (mod 79164837199872), clock 43, endpoint 230356516538 + 282429536481 z. -/
def route479 : Chain :=
  ⟨⟨64568799555346, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64568799555346 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 6842033 (mod 8388608): B = 64569526218514 (mod 79164837199872), clock 43, endpoint 25595456555 + 31381059609 z. -/
def route480 : Chain :=
  ⟨⟨64569526218514, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64569526218514 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 6842046 (mod 8388608): B = 64569648901906 (mod 79164837199872), clock 43, endpoint 76786515560 + 94143178827 z. -/
def route481 : Chain :=
  ⟨⟨64569648901906, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64569648901906 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 6842323 (mod 8388608): B = 64572263001874 (mod 79164837199872), clock 43, endpoint 76789624259 + 94143178827 z. -/
def route482 : Chain :=
  ⟨⟨64572263001874, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64572263001874 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 6842788 (mod 8388608): B = 64576651292434 (mod 79164837199872), clock 43, endpoint 691153585499 + 847288609443 z. -/
def route483 : Chain :=
  ⟨⟨64576651292434, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64576651292434 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 6842966 (mod 8388608): B = 64578331111186 (mod 79164837199872), clock 43, endpoint 230390521445 + 282429536481 z. -/
def route484 : Chain :=
  ⟨⟨64578331111186, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64578331111186 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 6842999 (mod 8388608): B = 64578642538258 (mod 79164837199872), clock 43, endpoint 2073524692457 + 2541865828329 z. -/
def route485 : Chain :=
  ⟨⟨64578642538258, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64578642538258 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 6843011 (mod 8388608): B = 64578755784466 (mod 79164837199872), clock 43, endpoint 230392036514 + 282429536481 z. -/
def route486 : Chain :=
  ⟨⟨64578755784466, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64578755784466 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 6843090 (mod 8388608): B = 64579501322002 (mod 79164837199872), clock 43, endpoint 76798232102 + 94143178827 z. -/
def route487 : Chain :=
  ⟨⟨64579501322002, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64579501322002 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 6843243 (mod 8388608): B = 64580945211154 (mod 79164837199872), clock 43, endpoint 2073598627880 + 2541865828329 z. -/
def route488 : Chain :=
  ⟨⟨64580945211154, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64580945211154 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 6843332 (mod 8388608): B = 64581785120530 (mod 79164837199872), clock 43, endpoint 76800948005 + 94143178827 z. -/
def route489 : Chain :=
  ⟨⟨64581785120530, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64581785120530 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 6843801 (mod 8388608): B = 64586211159826 (mod 79164837199872), clock 43, endpoint 230418634412 + 282429536481 z. -/
def route490 : Chain :=
  ⟨⟨64586211159826, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64586211159826 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 6844226 (mod 8388608): B = 64590221963026 (mod 79164837199872), clock 43, endpoint 25603660379 + 31381059609 z. -/
def route491 : Chain :=
  ⟨⟨64590221963026, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64590221963026 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 6844428 (mod 8388608): B = 64592128274194 (mod 79164837199872), clock 43, endpoint 691319233163 + 847288609443 z. -/
def route492 : Chain :=
  ⟨⟨64592128274194, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64592128274194 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 6844637 (mod 8388608): B = 64594100645650 (mod 79164837199872), clock 43, endpoint 2074021029434 + 2541865828329 z. -/
def route493 : Chain :=
  ⟨⟨64594100645650, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64594100645650 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 6844671 (mod 8388608): B = 64594421509906 (mod 79164837199872), clock 43, endpoint 230447925767 + 282429536481 z. -/
def route494 : Chain :=
  ⟨⟨64594421509906, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64594421509906 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 6844888 (mod 8388608): B = 64596469378834 (mod 79164837199872), clock 43, endpoint 25606136864 + 31381059609 z. -/
def route495 : Chain :=
  ⟨⟨64596469378834, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64596469378834 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 6844969 (mod 8388608): B = 64597233790738 (mod 79164837199872), clock 43, endpoint 76819319633 + 94143178827 z. -/
def route496 : Chain :=
  ⟨⟨64597233790738, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64597233790738 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 6845715 (mod 8388608): B = 64604273930002 (mod 79164837199872), clock 43, endpoint 230483075393 + 282429536481 z. -/
def route497 : Chain :=
  ⟨⟨64604273930002, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64604273930002 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 6845792 (mod 8388608): B = 64605000593170 (mod 79164837199872), clock 43, endpoint 25609518650 + 31381059609 z. -/
def route498 : Chain :=
  ⟨⟨64605000593170, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64605000593170 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 6846365 (mod 8388608): B = 64610408099602 (mod 79164837199872), clock 43, endpoint 76834986581 + 94143178827 z. -/
def route499 : Chain :=
  ⟨⟨64610408099602, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64610408099602 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 6846652 (mod 8388608): B = 64613116571410 (mod 79164837199872), clock 43, endpoint 691543867556 + 847288609443 z. -/
def route500 : Chain :=
  ⟨⟨64613116571410, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64613116571410 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 6846864 (mod 8388608): B = 64615117254418 (mod 79164837199872), clock 43, endpoint 230521760183 + 282429536481 z. -/
def route501 : Chain :=
  ⟨⟨64615117254418, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64615117254418 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 6847127 (mod 8388608): B = 64617599233810 (mod 79164837199872), clock 43, endpoint 76843538309 + 94143178827 z. -/
def route502 : Chain :=
  ⟨⟨64617599233810, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64617599233810 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 6847252 (mod 8388608): B = 64618778881810 (mod 79164837199872), clock 43, endpoint 2074813411079 + 2541865828329 z. -/
def route503 : Chain :=
  ⟨⟨64618778881810, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64618778881810 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 6847649 (mod 8388608): B = 64622525443858 (mod 79164837199872), clock 43, endpoint 76849396580 + 94143178827 z. -/
def route504 : Chain :=
  ⟨⟨64622525443858, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64622525443858 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 6847664 (mod 8388608): B = 64622667001618 (mod 79164837199872), clock 43, endpoint 2074938252860 + 2541865828329 z. -/
def route505 : Chain :=
  ⟨⟨64622667001618, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64622667001618 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 6847743 (mod 8388608): B = 64623412539154 (mod 79164837199872), clock 43, endpoint 25616817173 + 31381059609 z. -/
def route506 : Chain :=
  ⟨⟨64623412539154, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64623412539154 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 6848059 (mod 8388608): B = 64626394689298 (mod 79164837199872), clock 43, endpoint 230561993711 + 282429536481 z. -/
def route507 : Chain :=
  ⟨⟨64626394689298, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64626394689298 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 6848243 (mod 8388608): B = 64628131131154 (mod 79164837199872), clock 43, endpoint 76856062889 + 94143178827 z. -/
def route508 : Chain :=
  ⟨⟨64628131131154, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64628131131154 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 6848647 (mod 8388608): B = 64631943753490 (mod 79164837199872), clock 43, endpoint 25620198959 + 31381059609 z. -/
def route509 : Chain :=
  ⟨⟨64631943753490, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64631943753490 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 6848717 (mod 8388608): B = 64632604356370 (mod 79164837199872), clock 43, endpoint 25620460823 + 31381059609 z. -/
def route510 : Chain :=
  ⟨⟨64632604356370, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64632604356370 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 6848733 (mod 8388608): B = 64632755351314 (mod 79164837199872), clock 43, endpoint 76861562033 + 94143178827 z. -/
def route511 : Chain :=
  ⟨⟨64632755351314, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64632755351314 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 6848880 (mod 8388608): B = 64634142617362 (mod 79164837199872), clock 43, endpoint 691768905968 + 847288609443 z. -/
def route512 : Chain :=
  ⟨⟨64634142617362, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64634142617362 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 6849057 (mod 8388608): B = 64635812998930 (mod 79164837199872), clock 43, endpoint 230595594599 + 282429536481 z. -/
def route513 : Chain :=
  ⟨⟨64635812998930, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64635812998930 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 6849494 (mod 8388608): B = 64639937048338 (mod 79164837199872), clock 43, endpoint 76870102538 + 94143178827 z. -/
def route514 : Chain :=
  ⟨⟨64639937048338, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64639937048338 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 6849615 (mod 8388608): B = 64641078947602 (mod 79164837199872), clock 43, endpoint 230614381469 + 282429536481 z. -/
def route515 : Chain :=
  ⟨⟨64641078947602, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64641078947602 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 6849979 (mod 8388608): B = 64644514082578 (mod 79164837199872), clock 43, endpoint 691879910105 + 847288609443 z. -/
def route516 : Chain :=
  ⟨⟨64644514082578, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64644514082578 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 6850062 (mod 8388608): B = 64645297368850 (mod 79164837199872), clock 43, endpoint 2075664880475 + 2541865828329 z. -/
def route517 : Chain :=
  ⟨⟨64645297368850, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64645297368850 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 6850493 (mod 8388608): B = 64649364795154 (mod 79164837199872), clock 43, endpoint 25627104686 + 31381059609 z. -/
def route518 : Chain :=
  ⟨⟨64649364795154, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64649364795154 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 6850798 (mod 8388608): B = 64652243136274 (mod 79164837199872), clock 43, endpoint 230654210978 + 282429536481 z. -/
def route519 : Chain :=
  ⟨⟨64652243136274, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64652243136274 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 6850889 (mod 8388608): B = 64653101920018 (mod 79164837199872), clock 43, endpoint 691971824357 + 847288609443 z. -/
def route520 : Chain :=
  ⟨⟨64653101920018, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64653101920018 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 6851331 (mod 8388608): B = 64657273155346 (mod 79164837199872), clock 43, endpoint 230672156141 + 282429536481 z. -/
def route521 : Chain :=
  ⟨⟨64657273155346, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64657273155346 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 6851467 (mod 8388608): B = 64658556612370 (mod 79164837199872), clock 43, endpoint 25630748336 + 31381059609 z. -/
def route522 : Chain :=
  ⟨⟨64658556612370, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64658556612370 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 6851632 (mod 8388608): B = 64660113747730 (mod 79164837199872), clock 43, endpoint 2076140612486 + 2541865828329 z. -/
def route523 : Chain :=
  ⟨⟨64660113747730, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64660113747730 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 6851677 (mod 8388608): B = 64660538421010 (mod 79164837199872), clock 43, endpoint 25631533928 + 31381059609 z. -/
def route524 : Chain :=
  ⟨⟨64660538421010, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64660538421010 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 6852198 (mod 8388608): B = 64665455193874 (mod 79164837199872), clock 43, endpoint 8544494315 + 10460353203 z. -/
def route525 : Chain :=
  ⟨⟨64665455193874, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64665455193874 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 6852224 (mod 8388608): B = 64665700560658 (mod 79164837199872), clock 43, endpoint 2076319996787 + 2541865828329 z. -/
def route526 : Chain :=
  ⟨⟨64665700560658, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64665700560658 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 6852416 (mod 8388608): B = 64667512499986 (mod 79164837199872), clock 43, endpoint 692126058494 + 847288609443 z. -/
def route527 : Chain :=
  ⟨⟨64667512499986, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64667512499986 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 6852441 (mod 8388608): B = 64667748429586 (mod 79164837199872), clock 43, endpoint 25634391986 + 31381059609 z. -/
def route528 : Chain :=
  ⟨⟨64667748429586, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64667748429586 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 6852447 (mod 8388608): B = 64667805052690 (mod 79164837199872), clock 43, endpoint 25634414432 + 31381059609 z. -/
def route529 : Chain :=
  ⟨⟨64667805052690, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64667805052690 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 6852468 (mod 8388608): B = 64668003233554 (mod 79164837199872), clock 43, endpoint 230710436912 + 282429536481 z. -/
def route530 : Chain :=
  ⟨⟨64668003233554, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64668003233554 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 6852562 (mod 8388608): B = 64668890328850 (mod 79164837199872), clock 43, endpoint 76904533910 + 94143178827 z. -/
def route531 : Chain :=
  ⟨⟨64668890328850, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64668890328850 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 6852868 (mod 8388608): B = 64671778107154 (mod 79164837199872), clock 43, endpoint 6229545413447 + 7625597484987 z. -/
def route532 : Chain :=
  ⟨⟨64671778107154, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64671778107154 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 6852957 (mod 8388608): B = 64672618016530 (mod 79164837199872), clock 43, endpoint 230726900675 + 282429536481 z. -/
def route533 : Chain :=
  ⟨⟨64672618016530, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64672618016530 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 6853421 (mod 8388608): B = 64676996869906 (mod 79164837199872), clock 43, endpoint 25638058082 + 31381059609 z. -/
def route534 : Chain :=
  ⟨⟨64676996869906, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64676996869906 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 6853487 (mod 8388608): B = 64677619724050 (mod 79164837199872), clock 43, endpoint 8546101661 + 10460353203 z. -/
def route535 : Chain :=
  ⟨⟨64677619724050, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64677619724050 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 6853524 (mod 8388608): B = 64677968899858 (mod 79164837199872), clock 43, endpoint 230745990557 + 282429536481 z. -/
def route536 : Chain :=
  ⟨⟨64677968899858, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64677968899858 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 6853651 (mod 8388608): B = 64679167422226 (mod 79164837199872), clock 43, endpoint 18690771580121 + 22876792454961 z. -/
def route537 : Chain :=
  ⟨⟨64679167422226, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64679167422226 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 6854052 (mod 8388608): B = 64682951733010 (mod 79164837199872), clock 43, endpoint 692291302139 + 847288609443 z. -/
def route538 : Chain :=
  ⟨⟨64682951733010, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64682951733010 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 6854176 (mod 8388608): B = 64684121943826 (mod 79164837199872), clock 43, endpoint 230767942241 + 282429536481 z. -/
def route539 : Chain :=
  ⟨⟨64684121943826, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64684121943826 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 6854505 (mod 8388608): B = 64687226777362 (mod 79164837199872), clock 43, endpoint 2849123693 + 3486784401 z. -/
def route540 : Chain :=
  ⟨⟨64687226777362, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64687226777362 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 6854507 (mod 8388608): B = 64687245651730 (mod 79164837199872), clock 43, endpoint 76926362141 + 94143178827 z. -/
def route541 : Chain :=
  ⟨⟨64687245651730, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64687245651730 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 6854567 (mod 8388608): B = 64687811882770 (mod 79164837199872), clock 43, endpoint 25642345169 + 31381059609 z. -/
def route542 : Chain :=
  ⟨⟨64687811882770, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64687811882770 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 6854651 (mod 8388608): B = 64688604606226 (mod 79164837199872), clock 43, endpoint 692351803937 + 847288609443 z. -/
def route543 : Chain :=
  ⟨⟨64688604606226, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64688604606226 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 6854861 (mod 8388608): B = 64690586414866 (mod 79164837199872), clock 43, endpoint 8547815000 + 10460353203 z. -/
def route544 : Chain :=
  ⟨⟨64690586414866, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64690586414866 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 6854978 (mod 8388608): B = 64691690565394 (mod 79164837199872), clock 43, endpoint 230794944158 + 282429536481 z. -/
def route545 : Chain :=
  ⟨⟨64691690565394, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64691690565394 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 6855265 (mod 8388608): B = 64694399037202 (mod 79164837199872), clock 43, endpoint 230804606936 + 282429536481 z. -/
def route546 : Chain :=
  ⟨⟨64694399037202, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64694399037202 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 6856178 (mod 8388608): B = 64703015186194 (mod 79164837199872), clock 43, endpoint 76945115342 + 94143178827 z. -/
def route547 : Chain :=
  ⟨⟨64703015186194, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64703015186194 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 6856375 (mod 8388608): B = 64704874311442 (mod 79164837199872), clock 43, endpoint 25649108741 + 31381059609 z. -/
def route548 : Chain :=
  ⟨⟨64704874311442, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64704874311442 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 6856612 (mod 8388608): B = 64707110924050 (mod 79164837199872), clock 43, endpoint 692549874101 + 847288609443 z. -/
def route549 : Chain :=
  ⟨⟨64707110924050, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64707110924050 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 6856692 (mod 8388608): B = 64707865898770 (mod 79164837199872), clock 43, endpoint 230852651492 + 282429536481 z. -/
def route550 : Chain :=
  ⟨⟨64707865898770, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64707865898770 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 6857249 (mod 8388608): B = 64713122410258 (mod 79164837199872), clock 43, endpoint 230871404693 + 282429536481 z. -/
def route551 : Chain :=
  ⟨⟨64713122410258, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64713122410258 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 6857377 (mod 8388608): B = 64714330369810 (mod 79164837199872), clock 43, endpoint 230875714226 + 282429536481 z. -/
def route552 : Chain :=
  ⟨⟨64714330369810, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64714330369810 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 6857640 (mod 8388608): B = 64716812349202 (mod 79164837199872), clock 43, endpoint 76961522990 + 94143178827 z. -/
def route553 : Chain :=
  ⟨⟨64716812349202, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64716812349202 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 6857677 (mod 8388608): B = 64717161525010 (mod 79164837199872), clock 43, endpoint 76961938232 + 94143178827 z. -/
def route554 : Chain :=
  ⟨⟨64717161525010, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64717161525010 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 6857874 (mod 8388608): B = 64719020650258 (mod 79164837199872), clock 43, endpoint 25654716371 + 31381059609 z. -/
def route555 : Chain :=
  ⟨⟨64719020650258, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64719020650258 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 6858151 (mod 8388608): B = 64721634750226 (mod 79164837199872), clock 43, endpoint 25655752604 + 31381059609 z. -/
def route556 : Chain :=
  ⟨⟨64721634750226, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64721634750226 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 6858329 (mod 8388608): B = 64723314568978 (mod 79164837199872), clock 43, endpoint 25656418487 + 31381059609 z. -/
def route557 : Chain :=
  ⟨⟨64723314568978, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64723314568978 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 6858562 (mod 8388608): B = 64725513432850 (mod 79164837199872), clock 43, endpoint 230915611073 + 282429536481 z. -/
def route558 : Chain :=
  ⟨⟨64725513432850, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64725513432850 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 6858749 (mod 8388608): B = 64727278186258 (mod 79164837199872), clock 43, endpoint 25657989671 + 31381059609 z. -/
def route559 : Chain :=
  ⟨⟨64727278186258, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64727278186258 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 6859068 (mod 8388608): B = 64730288647954 (mod 79164837199872), clock 43, endpoint 692797941578 + 847288609443 z. -/
def route560 : Chain :=
  ⟨⟨64730288647954, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64730288647954 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 6859206 (mod 8388608): B = 64731590979346 (mod 79164837199872), clock 43, endpoint 76979097803 + 94143178827 z. -/
def route561 : Chain :=
  ⟨⟨64731590979346, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64731590979346 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 6859361 (mod 8388608): B = 64733053742866 (mod 79164837199872), clock 43, endpoint 2078482607849 + 2541865828329 z. -/
def route562 : Chain :=
  ⟨⟨64733053742866, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64733053742866 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 6859396 (mod 8388608): B = 64733384044306 (mod 79164837199872), clock 43, endpoint 230943690371 + 282429536481 z. -/
def route563 : Chain :=
  ⟨⟨64733384044306, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64733384044306 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 6859453 (mod 8388608): B = 64733921963794 (mod 79164837199872), clock 43, endpoint 76981869821 + 94143178827 z. -/
def route564 : Chain :=
  ⟨⟨64733921963794, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64733921963794 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 6859459 (mod 8388608): B = 64733978586898 (mod 79164837199872), clock 43, endpoint 692837434406 + 847288609443 z. -/
def route565 : Chain :=
  ⟨⟨64733978586898, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64733978586898 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 6859767 (mod 8388608): B = 64736885239570 (mod 79164837199872), clock 43, endpoint 230956181282 + 282429536481 z. -/
def route566 : Chain :=
  ⟨⟨64736885239570, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64736885239570 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 6859933 (mod 8388608): B = 64738451812114 (mod 79164837199872), clock 43, endpoint 25662418913 + 31381059609 z. -/
def route567 : Chain :=
  ⟨⟨64738451812114, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64738451812114 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 6860179 (mod 8388608): B = 64740773359378 (mod 79164837199872), clock 43, endpoint 692910157772 + 847288609443 z. -/
def route568 : Chain :=
  ⟨⟨64740773359378, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64740773359378 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 6860476 (mod 8388608): B = 64743576203026 (mod 79164837199872), clock 43, endpoint 692940156158 + 847288609443 z. -/
def route569 : Chain :=
  ⟨⟨64743576203026, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64743576203026 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 6860495 (mod 8388608): B = 64743755509522 (mod 79164837199872), clock 43, endpoint 76993563917 + 94143178827 z. -/
def route570 : Chain :=
  ⟨⟨64743755509522, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64743755509522 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 6861289 (mod 8388608): B = 64751248633618 (mod 79164837199872), clock 43, endpoint 25667491592 + 31381059609 z. -/
def route571 : Chain :=
  ⟨⟨64751248633618, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64751248633618 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 6861291 (mod 8388608): B = 64751267507986 (mod 79164837199872), clock 43, endpoint 231007491656 + 282429536481 z. -/
def route572 : Chain :=
  ⟨⟨64751267507986, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64751267507986 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 6861838 (mod 8388608): B = 64756429647634 (mod 79164837199872), clock 43, endpoint 693077724524 + 847288609443 z. -/
def route573 : Chain :=
  ⟨⟨64756429647634, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64756429647634 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 6861993 (mod 8388608): B = 64757892411154 (mod 79164837199872), clock 43, endpoint 77010375584 + 94143178827 z. -/
def route574 : Chain :=
  ⟨⟨64757892411154, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64757892411154 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 6862147 (mod 8388608): B = 64759345737490 (mod 79164837199872), clock 43, endpoint 693108934967 + 847288609443 z. -/
def route575 : Chain :=
  ⟨⟨64759345737490, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64759345737490 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 6862865 (mod 8388608): B = 64766121635602 (mod 79164837199872), clock 43, endpoint 77020161815 + 94143178827 z. -/
def route576 : Chain :=
  ⟨⟨64766121635602, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64766121635602 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 6862932 (mod 8388608): B = 64766753926930 (mod 79164837199872), clock 43, endpoint 693188223635 + 847288609443 z. -/
def route577 : Chain :=
  ⟨⟨64766753926930, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64766753926930 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 6862951 (mod 8388608): B = 64766933233426 (mod 79164837199872), clock 43, endpoint 231063380912 + 282429536481 z. -/
def route578 : Chain :=
  ⟨⟨64766933233426, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64766933233426 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 6863018 (mod 8388608): B = 64767565524754 (mod 79164837199872), clock 43, endpoint 231065636681 + 282429536481 z. -/
def route579 : Chain :=
  ⟨⟨64767565524754, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64767565524754 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 6863121 (mod 8388608): B = 64768537554706 (mod 79164837199872), clock 43, endpoint 231069104507 + 282429536481 z. -/
def route580 : Chain :=
  ⟨⟨64768537554706, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64768537554706 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 6863170 (mod 8388608): B = 64768999976722 (mod 79164837199872), clock 43, endpoint 25674528251 + 31381059609 z. -/
def route581 : Chain :=
  ⟨⟨64768999976722, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64768999976722 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 6863546 (mod 8388608): B = 64772548357906 (mod 79164837199872), clock 43, endpoint 25675934834 + 31381059609 z. -/
def route582 : Chain :=
  ⟨⟨64772548357906, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64772548357906 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 6863559 (mod 8388608): B = 64772671041298 (mod 79164837199872), clock 43, endpoint 77027950397 + 94143178827 z. -/
def route583 : Chain :=
  ⟨⟨64772671041298, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64772671041298 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 6863662 (mod 8388608): B = 64773643071250 (mod 79164837199872), clock 43, endpoint 77029106339 + 94143178827 z. -/
def route584 : Chain :=
  ⟨⟨64773643071250, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64773643071250 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 6863837 (mod 8388608): B = 64775294578450 (mod 79164837199872), clock 43, endpoint 77031070319 + 94143178827 z. -/
def route585 : Chain :=
  ⟨⟨64775294578450, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64775294578450 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 6864072 (mod 8388608): B = 64777512316690 (mod 79164837199872), clock 43, endpoint 231101122988 + 282429536481 z. -/
def route586 : Chain :=
  ⟨⟨64777512316690, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64777512316690 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 6864105 (mod 8388608): B = 64777823743762 (mod 79164837199872), clock 43, endpoint 8559342002 + 10460353203 z. -/
def route587 : Chain :=
  ⟨⟨64777823743762, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64777823743762 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 6864107 (mod 8388608): B = 64777842618130 (mod 79164837199872), clock 43, endpoint 231102301376 + 282429536481 z. -/
def route588 : Chain :=
  ⟨⟨64777842618130, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64777842618130 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 6864202 (mod 8388608): B = 64778739150610 (mod 79164837199872), clock 43, endpoint 231105499859 + 282429536481 z. -/
def route589 : Chain :=
  ⟨⟨64778739150610, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64778739150610 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 6864463 (mod 8388608): B = 64781202255634 (mod 79164837199872), clock 43, endpoint 77038095755 + 94143178827 z. -/
def route590 : Chain :=
  ⟨⟨64781202255634, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64781202255634 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 6864931 (mod 8388608): B = 64785618857746 (mod 79164837199872), clock 43, endpoint 231130043993 + 282429536481 z. -/
def route591 : Chain :=
  ⟨⟨64785618857746, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64785618857746 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 6865140 (mod 8388608): B = 64787591229202 (mod 79164837199872), clock 43, endpoint 231137080652 + 282429536481 z. -/
def route592 : Chain :=
  ⟨⟨64787591229202, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64787591229202 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 6865230 (mod 8388608): B = 64788440575762 (mod 79164837199872), clock 43, endpoint 77046703598 + 94143178827 z. -/
def route593 : Chain :=
  ⟨⟨64788440575762, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64788440575762 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 6865281 (mod 8388608): B = 64788921872146 (mod 79164837199872), clock 43, endpoint 231141827873 + 282429536481 z. -/
def route594 : Chain :=
  ⟨⟨64788921872146, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64788921872146 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 6865663 (mod 8388608): B = 64792526876434 (mod 79164837199872), clock 43, endpoint 231154689134 + 282429536481 z. -/
def route595 : Chain :=
  ⟨⟨64792526876434, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64792526876434 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 6865855 (mod 8388608): B = 64794338815762 (mod 79164837199872), clock 43, endpoint 77053717811 + 94143178827 z. -/
def route596 : Chain :=
  ⟨⟨64794338815762, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64794338815762 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 6865927 (mod 8388608): B = 64795018293010 (mod 79164837199872), clock 43, endpoint 77054525849 + 94143178827 z. -/
def route597 : Chain :=
  ⟨⟨64795018293010, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64795018293010 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 6866203 (mod 8388608): B = 64797622955794 (mod 79164837199872), clock 43, endpoint 77057623325 + 94143178827 z. -/
def route598 : Chain :=
  ⟨⟨64797622955794, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64797622955794 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 6866398 (mod 8388608): B = 64799463206674 (mod 79164837199872), clock 43, endpoint 693538305833 + 847288609443 z. -/
def route599 : Chain :=
  ⟨⟨64799463206674, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64799463206674 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 6866506 (mod 8388608): B = 64800482422546 (mod 79164837199872), clock 43, endpoint 25687007939 + 31381059609 z. -/
def route600 : Chain :=
  ⟨⟨64800482422546, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64800482422546 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 6866849 (mod 8388608): B = 64803719376658 (mod 79164837199872), clock 43, endpoint 231194619647 + 282429536481 z. -/
def route601 : Chain :=
  ⟨⟨64803719376658, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64803719376658 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 6867222 (mod 8388608): B = 64807239446290 (mod 79164837199872), clock 43, endpoint 693621533684 + 847288609443 z. -/
def route602 : Chain :=
  ⟨⟨64807239446290, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64807239446290 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 6867392 (mod 8388608): B = 64808843767570 (mod 79164837199872), clock 43, endpoint 693638704478 + 847288609443 z. -/
def route603 : Chain :=
  ⟨⟨64808843767570, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64808843767570 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 6867515 (mod 8388608): B = 64810004541202 (mod 79164837199872), clock 43, endpoint 25690782521 + 31381059609 z. -/
def route604 : Chain :=
  ⟨⟨64810004541202, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64810004541202 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 6867563 (mod 8388608): B = 64810457526034 (mod 79164837199872), clock 43, endpoint 77072886254 + 94143178827 z. -/
def route605 : Chain :=
  ⟨⟨64810457526034, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64810457526034 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 6867630 (mod 8388608): B = 64811089817362 (mod 79164837199872), clock 43, endpoint 693662743595 + 847288609443 z. -/
def route606 : Chain :=
  ⟨⟨64811089817362, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64811089817362 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 6867666 (mod 8388608): B = 64811429555986 (mod 79164837199872), clock 43, endpoint 77074042196 + 94143178827 z. -/
def route607 : Chain :=
  ⟨⟨64811429555986, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64811429555986 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 6867979 (mod 8388608): B = 64814383394578 (mod 79164837199872), clock 43, endpoint 77077554914 + 94143178827 z. -/
def route608 : Chain :=
  ⟨⟨64814383394578, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64814383394578 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 6868412 (mod 8388608): B = 64818469695250 (mod 79164837199872), clock 43, endpoint 231247243082 + 282429536481 z. -/
def route609 : Chain :=
  ⟨⟨64818469695250, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64818469695250 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 6868642 (mod 8388608): B = 64820640247570 (mod 79164837199872), clock 43, endpoint 77084995592 + 94143178827 z. -/
def route610 : Chain :=
  ⟨⟨64820640247570, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64820640247570 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 6868745 (mod 8388608): B = 64821612277522 (mod 79164837199872), clock 43, endpoint 77086151534 + 94143178827 z. -/
def route611 : Chain :=
  ⟨⟨64821612277522, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64821612277522 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 6869337 (mod 8388608): B = 64827199090450 (mod 79164837199872), clock 43, endpoint 77092795397 + 94143178827 z. -/
def route612 : Chain :=
  ⟨⟨64827199090450, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64827199090450 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 6869666 (mod 8388608): B = 64830303923986 (mod 79164837199872), clock 43, endpoint 231289463036 + 282429536481 z. -/
def route613 : Chain :=
  ⟨⟨64830303923986, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64830303923986 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 6869702 (mod 8388608): B = 64830643662610 (mod 79164837199872), clock 43, endpoint 231290675093 + 282429536481 z. -/
def route614 : Chain :=
  ⟨⟨64830643662610, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64830643662610 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 6870448 (mod 8388608): B = 64837683801874 (mod 79164837199872), clock 43, endpoint 693947374760 + 847288609443 z. -/
def route615 : Chain :=
  ⟨⟨64837683801874, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64837683801874 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 6870512 (mod 8388608): B = 64838287781650 (mod 79164837199872), clock 43, endpoint 231317946353 + 282429536481 z. -/
def route616 : Chain :=
  ⟨⟨64838287781650, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64838287781650 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 6870641 (mod 8388608): B = 64839505178386 (mod 79164837199872), clock 43, endpoint 231322289555 + 282429536481 z. -/
def route617 : Chain :=
  ⟨⟨64839505178386, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64839505178386 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 6871000 (mod 8388608): B = 64842893127442 (mod 79164837199872), clock 43, endpoint 25703819606 + 31381059609 z. -/
def route618 : Chain :=
  ⟨⟨64842893127442, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64842893127442 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 6871137 (mod 8388608): B = 64844186021650 (mod 79164837199872), clock 43, endpoint 25704332111 + 31381059609 z. -/
def route619 : Chain :=
  ⟨⟨64844186021650, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64844186021650 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 6871728 (mod 8388608): B = 64849763397394 (mod 79164837199872), clock 43, endpoint 694076660741 + 847288609443 z. -/
def route620 : Chain :=
  ⟨⟨64849763397394, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64849763397394 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 6872676 (mod 8388608): B = 64858709847826 (mod 79164837199872), clock 43, endpoint 694172413172 + 847288609443 z. -/
def route621 : Chain :=
  ⟨⟨64858709847826, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64858709847826 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 6872881 (mod 8388608): B = 64860644470546 (mod 79164837199872), clock 43, endpoint 25710856265 + 31381059609 z. -/
def route622 : Chain :=
  ⟨⟨64860644470546, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64860644470546 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 6873123 (mod 8388608): B = 64862928269074 (mod 79164837199872), clock 43, endpoint 231405854087 + 282429536481 z. -/
def route623 : Chain :=
  ⟨⟨64862928269074, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64862928269074 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 6873198 (mod 8388608): B = 64863636057874 (mod 79164837199872), clock 43, endpoint 694225137611 + 847288609443 z. -/
def route624 : Chain :=
  ⟨⟨64863636057874, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64863636057874 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 6873284 (mod 8388608): B = 64864447655698 (mod 79164837199872), clock 43, endpoint 694233824012 + 847288609443 z. -/
def route625 : Chain :=
  ⟨⟨64864447655698, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64864447655698 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 6873467 (mod 8388608): B = 64866174660370 (mod 79164837199872), clock 43, endpoint 25713048440 + 31381059609 z. -/
def route626 : Chain :=
  ⟨⟨64866174660370, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64866174660370 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 6874017 (mod 8388608): B = 64871365111570 (mod 79164837199872), clock 43, endpoint 231435953480 + 282429536481 z. -/
def route627 : Chain :=
  ⟨⟨64871365111570, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64871365111570 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 6874094 (mod 8388608): B = 64872091774738 (mod 79164837199872), clock 43, endpoint 25715393993 + 31381059609 z. -/
def route628 : Chain :=
  ⟨⟨64872091774738, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64872091774738 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 6874398 (mod 8388608): B = 64874960678674 (mod 79164837199872), clock 43, endpoint 694346343218 + 847288609443 z. -/
def route629 : Chain :=
  ⟨⟨64874960678674, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64874960678674 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 6874504 (mod 8388608): B = 64875961020178 (mod 79164837199872), clock 43, endpoint 231452349905 + 282429536481 z. -/
def route630 : Chain :=
  ⟨⟨64875961020178, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64875961020178 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 6874618 (mod 8388608): B = 64877036859154 (mod 79164837199872), clock 43, endpoint 8572451411 + 10460353203 z. -/
def route631 : Chain :=
  ⟨⟨64877036859154, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64877036859154 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 6874769 (mod 8388608): B = 64878461873938 (mod 79164837199872), clock 43, endpoint 77153757329 + 94143178827 z. -/
def route632 : Chain :=
  ⟨⟨64878461873938, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64878461873938 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 6875444 (mod 8388608): B = 64884831973138 (mod 79164837199872), clock 43, endpoint 231483998036 + 282429536481 z. -/
def route633 : Chain :=
  ⟨⟨64884831973138, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64884831973138 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 6875463 (mod 8388608): B = 64885011279634 (mod 79164837199872), clock 43, endpoint 77161545911 + 94143178827 z. -/
def route634 : Chain :=
  ⟨⟨64885011279634, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64885011279634 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 6875835 (mod 8388608): B = 64888521912082 (mod 79164837199872), clock 43, endpoint 25721906924 + 31381059609 z. -/
def route635 : Chain :=
  ⟨⟨64888521912082, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64888521912082 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 6876176 (mod 8388608): B = 64891739991826 (mod 79164837199872), clock 43, endpoint 231508643177 + 282429536481 z. -/
def route636 : Chain :=
  ⟨⟨64891739991826, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64891739991826 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 6876612 (mod 8388608): B = 64895854604050 (mod 79164837199872), clock 43, endpoint 77174440841 + 94143178827 z. -/
def route637 : Chain :=
  ⟨⟨64895854604050, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64895854604050 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 6877656 (mod 8388608): B = 64905707024146 (mod 79164837199872), clock 43, endpoint 694675416449 + 847288609443 z. -/
def route638 : Chain :=
  ⟨⟨64905707024146, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64905707024146 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 6877951 (mod 8388608): B = 64908490993426 (mod 79164837199872), clock 43, endpoint 231568404275 + 282429536481 z. -/
def route639 : Chain :=
  ⟨⟨64908490993426, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64908490993426 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 6878111 (mod 8388608): B = 64910000942866 (mod 79164837199872), clock 43, endpoint 77191263731 + 94143178827 z. -/
def route640 : Chain :=
  ⟨⟨64910000942866, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64910000942866 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 6878413 (mod 8388608): B = 64912850972434 (mod 79164837199872), clock 43, endpoint 25731551000 + 31381059609 z. -/
def route641 : Chain :=
  ⟨⟨64912850972434, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64912850972434 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 6878814 (mod 8388608): B = 64916635283218 (mod 79164837199872), clock 43, endpoint 694792379855 + 847288609443 z. -/
def route642 : Chain :=
  ⟨⟨64916635283218, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64916635283218 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 6878995 (mod 8388608): B = 64918343413522 (mod 79164837199872), clock 43, endpoint 231603553901 + 282429536481 z. -/
def route643 : Chain :=
  ⟨⟨64918343413522, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64918343413522 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 6879193 (mod 8388608): B = 64920211975954 (mod 79164837199872), clock 43, endpoint 694830660644 + 847288609443 z. -/
def route644 : Chain :=
  ⟨⟨64920211975954, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64920211975954 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 6879559 (mod 8388608): B = 64923665985298 (mod 79164837199872), clock 43, endpoint 25735838087 + 31381059609 z. -/
def route645 : Chain :=
  ⟨⟨64923665985298, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64923665985298 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 6879677 (mod 8388608): B = 64924779573010 (mod 79164837199872), clock 43, endpoint 77208838544 + 94143178827 z. -/
def route646 : Chain :=
  ⟨⟨64924779573010, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64924779573010 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 6879728 (mod 8388608): B = 64925260869394 (mod 79164837199872), clock 43, endpoint 231628232711 + 282429536481 z. -/
def route647 : Chain :=
  ⟨⟨64925260869394, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64925260869394 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 6879875 (mod 8388608): B = 64926648135442 (mod 79164837199872), clock 43, endpoint 694899545813 + 847288609443 z. -/
def route648 : Chain :=
  ⟨⟨64926648135442, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64926648135442 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 6879905 (mod 8388608): B = 64926931250962 (mod 79164837199872), clock 43, endpoint 694902575954 + 847288609443 z. -/
def route649 : Chain :=
  ⟨⟨64926931250962, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64926931250962 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 6880013 (mod 8388608): B = 64927950466834 (mod 79164837199872), clock 43, endpoint 8579178821 + 10460353203 z. -/
def route650 : Chain :=
  ⟨⟨64927950466834, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64927950466834 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 6880195 (mod 8388608): B = 64929668034322 (mod 79164837199872), clock 43, endpoint 694931867309 + 847288609443 z. -/
def route651 : Chain :=
  ⟨⟨64929668034322, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64929668034322 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 6880233 (mod 8388608): B = 64930026647314 (mod 79164837199872), clock 43, endpoint 25738359464 + 31381059609 z. -/
def route652 : Chain :=
  ⟨⟨64930026647314, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64930026647314 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 6880804 (mod 8388608): B = 64935415279378 (mod 79164837199872), clock 43, endpoint 2084980137464 + 2541865828329 z. -/
def route653 : Chain :=
  ⟨⟨64935415279378, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64935415279378 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 6881058 (mod 8388608): B = 64937812324114 (mod 79164837199872), clock 43, endpoint 25741445717 + 31381059609 z. -/
def route654 : Chain :=
  ⟨⟨64937812324114, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64937812324114 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 6881138 (mod 8388608): B = 64938567298834 (mod 79164837199872), clock 43, endpoint 77225234969 + 94143178827 z. -/
def route655 : Chain :=
  ⟨⟨64938567298834, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64938567298834 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 6881223 (mod 8388608): B = 64939369459474 (mod 79164837199872), clock 43, endpoint 231678566705 + 282429536481 z. -/
def route656 : Chain :=
  ⟨⟨64939369459474, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64939369459474 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 6881268 (mod 8388608): B = 64939794132754 (mod 79164837199872), clock 43, endpoint 2085120735968 + 2541865828329 z. -/
def route657 : Chain :=
  ⟨⟨64939794132754, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64939794132754 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 6881746 (mod 8388608): B = 64944305106706 (mod 79164837199872), clock 43, endpoint 231696175187 + 282429536481 z. -/
def route658 : Chain :=
  ⟨⟨64944305106706, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64944305106706 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 6881852 (mod 8388608): B = 64945305448210 (mod 79164837199872), clock 43, endpoint 2085297696155 + 2541865828329 z. -/
def route659 : Chain :=
  ⟨⟨64945305448210, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64945305448210 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 6882068 (mod 8388608): B = 64947343879954 (mod 79164837199872), clock 43, endpoint 695121049061 + 847288609443 z. -/
def route660 : Chain :=
  ⟨⟨64947343879954, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64947343879954 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 6882302 (mod 8388608): B = 64949552181010 (mod 79164837199872), clock 43, endpoint 231714894719 + 282429536481 z. -/
def route661 : Chain :=
  ⟨⟨64949552181010, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64949552181010 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 6882591 (mod 8388608): B = 64952279527186 (mod 79164837199872), clock 43, endpoint 8582393513 + 10460353203 z. -/
def route662 : Chain :=
  ⟨⟨64952279527186, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64952279527186 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 6882620 (mod 8388608): B = 64952553205522 (mod 79164837199872), clock 43, endpoint 695176803641 + 847288609443 z. -/
def route663 : Chain :=
  ⟨⟨64952553205522, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64952553205522 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 6883019 (mod 8388608): B = 64956318641938 (mod 79164837199872), clock 43, endpoint 77246344946 + 94143178827 z. -/
def route664 : Chain :=
  ⟨⟨64956318641938, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64956318641938 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 6883122 (mod 8388608): B = 64957290671890 (mod 79164837199872), clock 43, endpoint 77247500888 + 94143178827 z. -/
def route665 : Chain :=
  ⟨⟨64957290671890, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64957290671890 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 6883636 (mod 8388608): B = 64962141384466 (mod 79164837199872), clock 43, endpoint 231759808130 + 282429536481 z. -/
def route666 : Chain :=
  ⟨⟨64962141384466, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64962141384466 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 6883980 (mod 8388608): B = 64965387775762 (mod 79164837199872), clock 43, endpoint 25752376667 + 31381059609 z. -/
def route667 : Chain :=
  ⟨⟨64965387775762, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64965387775762 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 6883984 (mod 8388608): B = 64965425524498 (mod 79164837199872), clock 43, endpoint 231771524672 + 282429536481 z. -/
def route668 : Chain :=
  ⟨⟨64965425524498, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64965425524498 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 6884063 (mod 8388608): B = 64966171062034 (mod 79164837199872), clock 43, endpoint 77258061488 + 94143178827 z. -/
def route669 : Chain :=
  ⟨⟨64966171062034, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64966171062034 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 6884202 (mod 8388608): B = 64967482830610 (mod 79164837199872), clock 43, endpoint 77259621449 + 94143178827 z. -/
def route670 : Chain :=
  ⟨⟨64967482830610, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64967482830610 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 6884291 (mod 8388608): B = 64968322739986 (mod 79164837199872), clock 43, endpoint 695345582450 + 847288609443 z. -/
def route671 : Chain :=
  ⟨⟨64968322739986, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64968322739986 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 6884306 (mod 8388608): B = 64968464297746 (mod 79164837199872), clock 43, endpoint 77260788614 + 94143178827 z. -/
def route672 : Chain :=
  ⟨⟨64968464297746, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64968464297746 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 6884690 (mod 8388608): B = 64972088176402 (mod 79164837199872), clock 43, endpoint 77265098147 + 94143178827 z. -/
def route673 : Chain :=
  ⟨⟨64972088176402, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64972088176402 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 6884784 (mod 8388608): B = 64972975271698 (mod 79164837199872), clock 43, endpoint 2086186133261 + 2541865828329 z. -/
def route674 : Chain :=
  ⟨⟨64972975271698, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64972975271698 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 6884862 (mod 8388608): B = 64973711372050 (mod 79164837199872), clock 43, endpoint 77267028458 + 94143178827 z. -/
def route675 : Chain :=
  ⟨⟨64973711372050, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64973711372050 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 6884878 (mod 8388608): B = 64973862366994 (mod 79164837199872), clock 43, endpoint 231801624065 + 282429536481 z. -/
def route676 : Chain :=
  ⟨⟨64973862366994, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64973862366994 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 6884959 (mod 8388608): B = 64974626778898 (mod 79164837199872), clock 43, endpoint 8585346341 + 10460353203 z. -/
def route677 : Chain :=
  ⟨⟨64974626778898, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64974626778898 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 6884970 (mod 8388608): B = 64974730587922 (mod 79164837199872), clock 43, endpoint 77268240515 + 94143178827 z. -/
def route678 : Chain :=
  ⟨⟨64974730587922, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64974730587922 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 6885142 (mod 8388608): B = 64976353783570 (mod 79164837199872), clock 43, endpoint 77270170826 + 94143178827 z. -/
def route679 : Chain :=
  ⟨⟨64976353783570, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64976353783570 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 6885282 (mod 8388608): B = 64977674989330 (mod 79164837199872), clock 43, endpoint 77271742010 + 94143178827 z. -/
def route680 : Chain :=
  ⟨⟨64977674989330, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64977674989330 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 6885387 (mod 8388608): B = 64978665893650 (mod 79164837199872), clock 43, endpoint 77272920398 + 94143178827 z. -/
def route681 : Chain :=
  ⟨⟨64978665893650, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64978665893650 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 6885872 (mod 8388608): B = 64983242927890 (mod 79164837199872), clock 43, endpoint 77278363427 + 94143178827 z. -/
def route682 : Chain :=
  ⟨⟨64983242927890, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64983242927890 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 6885907 (mod 8388608): B = 64983573229330 (mod 79164837199872), clock 43, endpoint 2086526418005 + 2541865828329 z. -/
def route683 : Chain :=
  ⟨⟨64983573229330, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64983573229330 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 6886014 (mod 8388608): B = 64984583008018 (mod 79164837199872), clock 43, endpoint 2086558840505 + 2541865828329 z. -/
def route684 : Chain :=
  ⟨⟨64984583008018, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64984583008018 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 6886143 (mod 8388608): B = 64985800404754 (mod 79164837199872), clock 43, endpoint 231844214369 + 282429536481 z. -/
def route685 : Chain :=
  ⟨⟨64985800404754, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64985800404754 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 6886668 (mod 8388608): B = 64990754926354 (mod 79164837199872), clock 43, endpoint 2086757011673 + 2541865828329 z. -/
def route686 : Chain :=
  ⟨⟨64990754926354, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64990754926354 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 6886689 (mod 8388608): B = 64990953107218 (mod 79164837199872), clock 43, endpoint 231862597220 + 282429536481 z. -/
def route687 : Chain :=
  ⟨⟨64990953107218, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64990953107218 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 6886951 (mod 8388608): B = 64993425649426 (mod 79164837199872), clock 43, endpoint 77290472765 + 94143178827 z. -/
def route688 : Chain :=
  ⟨⟨64993425649426, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64993425649426 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 6887058 (mod 8388608): B = 64994435428114 (mod 79164837199872), clock 43, endpoint 77291673599 + 94143178827 z. -/
def route689 : Chain :=
  ⟨⟨64994435428114, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64994435428114 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 6887613 (mod 8388608): B = 64999673065234 (mod 79164837199872), clock 43, endpoint 77297902220 + 94143178827 z. -/
def route690 : Chain :=
  ⟨⟨64999673065234, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64999673065234 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 6887768 (mod 8388608): B = 65001135828754 (mod 79164837199872), clock 43, endpoint 231898925234 + 282429536481 z. -/
def route691 : Chain :=
  ⟨⟨65001135828754, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65001135828754 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 6887930 (mod 8388608): B = 65002664652562 (mod 79164837199872), clock 43, endpoint 77301459830 + 94143178827 z. -/
def route692 : Chain :=
  ⟨⟨65002664652562, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65002664652562 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 6888190 (mod 8388608): B = 65005118320402 (mod 79164837199872), clock 43, endpoint 695739399671 + 847288609443 z. -/
def route693 : Chain :=
  ⟨⟨65005118320402, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65005118320402 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 6888324 (mod 8388608): B = 65006382903058 (mod 79164837199872), clock 43, endpoint 231917644766 + 282429536481 z. -/
def route694 : Chain :=
  ⟨⟨65006382903058, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65006382903058 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 6888430 (mod 8388608): B = 65007383244562 (mod 79164837199872), clock 43, endpoint 231921213599 + 282429536481 z. -/
def route695 : Chain :=
  ⟨⟨65007383244562, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65007383244562 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 6888726 (mod 8388608): B = 65010176651026 (mod 79164837199872), clock 43, endpoint 77310393131 + 94143178827 z. -/
def route696 : Chain :=
  ⟨⟨65010176651026, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65010176651026 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 6888778 (mod 8388608): B = 65010667384594 (mod 79164837199872), clock 43, endpoint 231932930141 + 282429536481 z. -/
def route697 : Chain :=
  ⟨⟨65010667384594, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65010667384594 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 6889554 (mod 8388608): B = 65017990639378 (mod 79164837199872), clock 43, endpoint 231959056682 + 282429536481 z. -/
def route698 : Chain :=
  ⟨⟨65017990639378, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65017990639378 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 6889716 (mod 8388608): B = 65019519463186 (mod 79164837199872), clock 43, endpoint 2087680598408 + 2541865828329 z. -/
def route699 : Chain :=
  ⟨⟨65019519463186, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65019519463186 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 6889887 (mod 8388608): B = 65021133221650 (mod 79164837199872), clock 43, endpoint 77323422737 + 94143178827 z. -/
def route700 : Chain :=
  ⟨⟨65021133221650, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65021133221650 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 6890227 (mod 8388608): B = 65024341864210 (mod 79164837199872), clock 43, endpoint 231981715397 + 282429536481 z. -/
def route701 : Chain :=
  ⟨⟨65024341864210, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65024341864210 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 6890282 (mod 8388608): B = 65024860909330 (mod 79164837199872), clock 43, endpoint 25775951906 + 31381059609 z. -/
def route702 : Chain :=
  ⟨⟨65024860909330, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65024860909330 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 6890874 (mod 8388608): B = 65030447722258 (mod 79164837199872), clock 43, endpoint 25778166527 + 31381059609 z. -/
def route703 : Chain :=
  ⟨⟨65030447722258, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65030447722258 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 6890919 (mod 8388608): B = 65030872395538 (mod 79164837199872), clock 43, endpoint 696015041429 + 847288609443 z. -/
def route704 : Chain :=
  ⟨⟨65030872395538, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65030872395538 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 6891350 (mod 8388608): B = 65034939821842 (mod 79164837199872), clock 43, endpoint 696058574438 + 847288609443 z. -/
def route705 : Chain :=
  ⟨⟨65034939821842, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65034939821842 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 6891481 (mod 8388608): B = 65036176092946 (mod 79164837199872), clock 43, endpoint 25780437263 + 31381059609 z. -/
def route706 : Chain :=
  ⟨⟨65036176092946, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65036176092946 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 6891736 (mod 8388608): B = 65038582574866 (mod 79164837199872), clock 43, endpoint 232032520748 + 282429536481 z. -/
def route707 : Chain :=
  ⟨⟨65038582574866, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65038582574866 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 6892451 (mod 8388608): B = 65045330161426 (mod 79164837199872), clock 43, endpoint 77352197843 + 94143178827 z. -/
def route708 : Chain :=
  ⟨⟨65045330161426, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65045330161426 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 6892545 (mod 8388608): B = 65046217256722 (mod 79164837199872), clock 43, endpoint 25784417594 + 31381059609 z. -/
def route709 : Chain :=
  ⟨⟨65046217256722, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65046217256722 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 6892695 (mod 8388608): B = 65047632834322 (mod 79164837199872), clock 43, endpoint 77354936192 + 94143178827 z. -/
def route710 : Chain :=
  ⟨⟨65047632834322, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65047632834322 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 6892943 (mod 8388608): B = 65049973255954 (mod 79164837199872), clock 43, endpoint 77357719433 + 94143178827 z. -/
def route711 : Chain :=
  ⟨⟨65049973255954, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65049973255954 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 6892995 (mod 8388608): B = 65050463989522 (mod 79164837199872), clock 43, endpoint 696224727125 + 847288609443 z. -/
def route712 : Chain :=
  ⟨⟨65050463989522, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65050463989522 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 6893008 (mod 8388608): B = 65050586672914 (mod 79164837199872), clock 43, endpoint 77358448910 + 94143178827 z. -/
def route713 : Chain :=
  ⟨⟨65050586672914, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65050586672914 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 6893066 (mod 8388608): B = 65051134029586 (mod 79164837199872), clock 43, endpoint 8595455537 + 10460353203 z. -/
def route714 : Chain :=
  ⟨⟨65051134029586, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65051134029586 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 6893070 (mod 8388608): B = 65051171778322 (mod 79164837199872), clock 43, endpoint 232077434159 + 282429536481 z. -/
def route715 : Chain :=
  ⟨⟨65051171778322, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65051171778322 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 6893975 (mod 8388608): B = 65059712429842 (mod 79164837199872), clock 43, endpoint 232107903902 + 282429536481 z. -/
def route716 : Chain :=
  ⟨⟨65059712429842, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65059712429842 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 6894242 (mod 8388608): B = 65062232157970 (mod 79164837199872), clock 43, endpoint 2089052039864 + 2541865828329 z. -/
def route717 : Chain :=
  ⟨⟨65062232157970, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65062232157970 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 6894557 (mod 8388608): B = 65065204870930 (mod 79164837199872), clock 43, endpoint 232127498810 + 282429536481 z. -/
def route718 : Chain :=
  ⟨⟨65065204870930, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65065204870930 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 6894633 (mod 8388608): B = 65065922096914 (mod 79164837199872), clock 43, endpoint 25792228622 + 31381059609 z. -/
def route719 : Chain :=
  ⟨⟨65065922096914, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65065922096914 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 6895472 (mod 8388608): B = 65073839894290 (mod 79164837199872), clock 43, endpoint 232158305234 + 282429536481 z. -/
def route720 : Chain :=
  ⟨⟨65073839894290, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65073839894290 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 6895635 (mod 8388608): B = 65075378155282 (mod 79164837199872), clock 43, endpoint 232163793155 + 282429536481 z. -/
def route721 : Chain :=
  ⟨⟨65075378155282, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65075378155282 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 6895808 (mod 8388608): B = 65077010788114 (mod 79164837199872), clock 43, endpoint 2089526559815 + 2541865828329 z. -/
def route722 : Chain :=
  ⟨⟨65077010788114, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65077010788114 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 6895922 (mod 8388608): B = 65078086627090 (mod 79164837199872), clock 43, endpoint 696520367804 + 847288609443 z. -/
def route723 : Chain :=
  ⟨⟨65078086627090, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65078086627090 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 6895933 (mod 8388608): B = 65078190436114 (mod 79164837199872), clock 43, endpoint 77391275429 + 94143178827 z. -/
def route724 : Chain :=
  ⟨⟨65078190436114, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65078190436114 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 6896169 (mod 8388608): B = 65080417611538 (mod 79164837199872), clock 43, endpoint 232181771987 + 282429536481 z. -/
def route725 : Chain :=
  ⟨⟨65080417611538, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65080417611538 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 6896513 (mod 8388608): B = 65083664002834 (mod 79164837199872), clock 43, endpoint 8599753847 + 10460353203 z. -/
def route726 : Chain :=
  ⟨⟨65083664002834, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65083664002834 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 6896801 (mod 8388608): B = 65086381911826 (mod 79164837199872), clock 43, endpoint 696609150914 + 847288609443 z. -/
def route727 : Chain :=
  ⟨⟨65086381911826, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65086381911826 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 6897151 (mod 8388608): B = 65089684926226 (mod 79164837199872), clock 43, endpoint 77404944728 + 94143178827 z. -/
def route728 : Chain :=
  ⟨⟨65089684926226, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65089684926226 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 6897323 (mod 8388608): B = 65091308121874 (mod 79164837199872), clock 43, endpoint 696661875353 + 847288609443 z. -/
def route729 : Chain :=
  ⟨⟨65091308121874, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65091308121874 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 6897392 (mod 8388608): B = 65091959287570 (mod 79164837199872), clock 43, endpoint 696668844674 + 847288609443 z. -/
def route730 : Chain :=
  ⟨⟨65091959287570, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65091959287570 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 6897758 (mod 8388608): B = 65095413296914 (mod 79164837199872), clock 43, endpoint 232235270795 + 282429536481 z. -/
def route731 : Chain :=
  ⟨⟨65095413296914, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65095413296914 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 6897918 (mod 8388608): B = 65096923246354 (mod 79164837199872), clock 43, endpoint 77413552571 + 94143178827 z. -/
def route732 : Chain :=
  ⟨⟨65096923246354, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65096923246354 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 6898031 (mod 8388608): B = 65097989648146 (mod 79164837199872), clock 43, endpoint 25804940249 + 31381059609 z. -/
def route733 : Chain :=
  ⟨⟨65097989648146, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65097989648146 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 6898255 (mod 8388608): B = 65100103577362 (mod 79164837199872), clock 43, endpoint 25805778212 + 31381059609 z. -/
def route734 : Chain :=
  ⟨⟨65100103577362, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65100103577362 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 6898466 (mod 8388608): B = 65102094823186 (mod 79164837199872), clock 43, endpoint 232259107898 + 282429536481 z. -/
def route735 : Chain :=
  ⟨⟨65102094823186, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65102094823186 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 6898994 (mod 8388608): B = 65107077656338 (mod 79164837199872), clock 43, endpoint 696830654162 + 847288609443 z. -/
def route736 : Chain :=
  ⟨⟨65107077656338, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65107077656338 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 6899407 (mod 8388608): B = 65110975213330 (mod 79164837199872), clock 43, endpoint 25810087745 + 31381059609 z. -/
def route737 : Chain :=
  ⟨⟨65110975213330, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65110975213330 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 6900056 (mod 8388608): B = 65117099945746 (mod 79164837199872), clock 43, endpoint 232312640375 + 282429536481 z. -/
def route738 : Chain :=
  ⟨⟨65117099945746, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65117099945746 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 6900275 (mod 8388608): B = 65119166689042 (mod 79164837199872), clock 43, endpoint 8604444953 + 10460353203 z. -/
def route739 : Chain :=
  ⟨⟨65119166689042, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65119166689042 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 6900624 (mod 8388608): B = 65122460266258 (mod 79164837199872), clock 43, endpoint 232331763926 + 282429536481 z. -/
def route740 : Chain :=
  ⟨⟨65122460266258, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65122460266258 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 6900641 (mod 8388608): B = 65122620698386 (mod 79164837199872), clock 43, endpoint 696997008857 + 847288609443 z. -/
def route741 : Chain :=
  ⟨⟨65122620698386, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65122620698386 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 6900754 (mod 8388608): B = 65123687100178 (mod 79164837199872), clock 43, endpoint 232336140797 + 282429536481 z. -/
def route742 : Chain :=
  ⟨⟨65123687100178, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65123687100178 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 6900758 (mod 8388608): B = 65123724848914 (mod 79164837199872), clock 43, endpoint 697008826403 + 847288609443 z. -/
def route743 : Chain :=
  ⟨⟨65123724848914, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65123724848914 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 6900961 (mod 8388608): B = 65125640597266 (mod 79164837199872), clock 43, endpoint 232343110118 + 282429536481 z. -/
def route744 : Chain :=
  ⟨⟨65125640597266, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65125640597266 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 6901193 (mod 8388608): B = 65127830023954 (mod 79164837199872), clock 43, endpoint 77450307050 + 94143178827 z. -/
def route745 : Chain :=
  ⟨⟨65127830023954, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65127830023954 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 6901692 (mod 8388608): B = 65132539178770 (mod 79164837199872), clock 43, endpoint 232367721590 + 282429536481 z. -/
def route746 : Chain :=
  ⟨⟨65132539178770, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65132539178770 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 6901833 (mod 8388608): B = 65133869821714 (mod 79164837199872), clock 43, endpoint 232372468811 + 282429536481 z. -/
def route747 : Chain :=
  ⟨⟨65133869821714, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65133869821714 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 6901900 (mod 8388608): B = 65134502113042 (mod 79164837199872), clock 43, endpoint 2091372521222 + 2541865828329 z. -/
def route748 : Chain :=
  ⟨⟨65134502113042, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65134502113042 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 6902367 (mod 8388608): B = 65138909277970 (mod 79164837199872), clock 43, endpoint 25821160850 + 31381059609 z. -/
def route749 : Chain :=
  ⟨⟨65138909277970, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65138909277970 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 6902479 (mod 8388608): B = 65139966242578 (mod 79164837199872), clock 43, endpoint 77464739495 + 94143178827 z. -/
def route750 : Chain :=
  ⟨⟨65139966242578, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65139966242578 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 6902588 (mod 8388608): B = 65140994895634 (mod 79164837199872), clock 43, endpoint 2091580994864 + 2541865828329 z. -/
def route751 : Chain :=
  ⟨⟨65140994895634, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65140994895634 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 6902788 (mod 8388608): B = 65142882332434 (mod 79164837199872), clock 43, endpoint 697213865891 + 847288609443 z. -/
def route752 : Chain :=
  ⟨⟨65142882332434, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65142882332434 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 6902806 (mod 8388608): B = 65143052201746 (mod 79164837199872), clock 43, endpoint 232405227992 + 282429536481 z. -/
def route753 : Chain :=
  ⟨⟨65143052201746, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65143052201746 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 6903163 (mod 8388608): B = 65146421276434 (mod 79164837199872), clock 43, endpoint 25824138617 + 31381059609 z. -/
def route754 : Chain :=
  ⟨⟨65146421276434, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65146421276434 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 6903259 (mod 8388608): B = 65147327246098 (mod 79164837199872), clock 43, endpoint 232420479698 + 282429536481 z. -/
def route755 : Chain :=
  ⟨⟨65147327246098, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65147327246098 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 6903534 (mod 8388608): B = 65149922471698 (mod 79164837199872), clock 43, endpoint 697289215376 + 847288609443 z. -/
def route756 : Chain :=
  ⟨⟨65149922471698, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65149922471698 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 6903902 (mod 8388608): B = 65153395355410 (mod 79164837199872), clock 43, endpoint 697326385097 + 847288609443 z. -/
def route757 : Chain :=
  ⟨⟨65153395355410, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65153395355410 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 6904444 (mod 8388608): B = 65158510309138 (mod 79164837199872), clock 43, endpoint 697381129628 + 847288609443 z. -/
def route758 : Chain :=
  ⟨⟨65158510309138, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65158510309138 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 6904637 (mod 8388608): B = 65160331685650 (mod 79164837199872), clock 43, endpoint 77488958171 + 94143178827 z. -/
def route759 : Chain :=
  ⟨⟨65160331685650, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65160331685650 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 6904669 (mod 8388608): B = 65160633675538 (mod 79164837199872), clock 43, endpoint 697403855684 + 847288609443 z. -/
def route760 : Chain :=
  ⟨⟨65160633675538, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65160633675538 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 6904745 (mod 8388608): B = 65161350901522 (mod 79164837199872), clock 43, endpoint 77490170228 + 94143178827 z. -/
def route761 : Chain :=
  ⟨⟨65161350901522, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65161350901522 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 6905565 (mod 8388608): B = 65169089392402 (mod 79164837199872), clock 43, endpoint 8611041431 + 10460353203 z. -/
def route762 : Chain :=
  ⟨⟨65169089392402, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65169089392402 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 6905787 (mod 8388608): B = 65171184447250 (mod 79164837199872), clock 43, endpoint 2092550336714 + 2541865828329 z. -/
def route763 : Chain :=
  ⟨⟨65171184447250, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65171184447250 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 6905950 (mod 8388608): B = 65172722708242 (mod 79164837199872), clock 43, endpoint 232511080889 + 282429536481 z. -/
def route764 : Chain :=
  ⟨⟨65172722708242, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65172722708242 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 6906626 (mod 8388608): B = 65179102244626 (mod 79164837199872), clock 43, endpoint 77511280205 + 94143178827 z. -/
def route765 : Chain :=
  ⟨⟨65179102244626, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65179102244626 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 6906898 (mod 8388608): B = 65181669158674 (mod 79164837199872), clock 43, endpoint 77514332789 + 94143178827 z. -/
def route766 : Chain :=
  ⟨⟨65181669158674, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65181669158674 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 6907451 (mod 8388608): B = 65186887921426 (mod 79164837199872), clock 43, endpoint 232561616894 + 282429536481 z. -/
def route767 : Chain :=
  ⟨⟨65186887921426, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65186887921426 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 6907951 (mod 8388608): B = 65191606513426 (mod 79164837199872), clock 43, endpoint 8614016705 + 10460353203 z. -/
def route768 : Chain :=
  ⟨⟨65191606513426, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65191606513426 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 6908114 (mod 8388608): B = 65193144774418 (mod 79164837199872), clock 43, endpoint 697751816780 + 847288609443 z. -/
def route769 : Chain :=
  ⟨⟨65193144774418, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65193144774418 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 6908288 (mod 8388608): B = 65194786844434 (mod 79164837199872), clock 43, endpoint 6279924524339 + 7625597484987 z. -/
def route770 : Chain :=
  ⟨⟨65194786844434, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65194786844434 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 6908352 (mod 8388608): B = 65195390824210 (mod 79164837199872), clock 43, endpoint 232591951964 + 282429536481 z. -/
def route771 : Chain :=
  ⟨⟨65195390824210, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65195390824210 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 6908558 (mod 8388608): B = 65197334884114 (mod 79164837199872), clock 43, endpoint 25844320847 + 31381059609 z. -/
def route772 : Chain :=
  ⟨⟨65197334884114, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65197334884114 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 6908603 (mod 8388608): B = 65197759557394 (mod 79164837199872), clock 43, endpoint 697801208069 + 847288609443 z. -/
def route773 : Chain :=
  ⟨⟨65197759557394, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65197759557394 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 6908639 (mod 8388608): B = 65198099296018 (mod 79164837199872), clock 43, endpoint 77533871582 + 94143178827 z. -/
def route774 : Chain :=
  ⟨⟨65198099296018, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65198099296018 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 6908700 (mod 8388608): B = 65198674964242 (mod 79164837199872), clock 43, endpoint 232603668506 + 282429536481 z. -/
def route775 : Chain :=
  ⟨⟨65198674964242, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65198674964242 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 6909153 (mod 8388608): B = 65202950008594 (mod 79164837199872), clock 43, endpoint 232618920212 + 282429536481 z. -/
def route776 : Chain :=
  ⟨⟨65202950008594, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65202950008594 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 6909648 (mod 8388608): B = 65207621414674 (mod 79164837199872), clock 43, endpoint 77545195328 + 94143178827 z. -/
def route777 : Chain :=
  ⟨⟨65207621414674, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65207621414674 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 6909671 (mod 8388608): B = 65207838469906 (mod 79164837199872), clock 43, endpoint 8616161495 + 10460353203 z. -/
def route778 : Chain :=
  ⟨⟨65207838469906, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65207838469906 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 6909709 (mod 8388608): B = 65208197082898 (mod 79164837199872), clock 43, endpoint 8616208880 + 10460353203 z. -/
def route779 : Chain :=
  ⟨⟨65208197082898, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65208197082898 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 6909836 (mod 8388608): B = 65209395605266 (mod 79164837199872), clock 43, endpoint 697925746826 + 847288609443 z. -/
def route780 : Chain :=
  ⟨⟨65209395605266, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65209395605266 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 6910729 (mod 8388608): B = 65217823010578 (mod 79164837199872), clock 43, endpoint 77557327112 + 94143178827 z. -/
def route781 : Chain :=
  ⟨⟨65217823010578, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65217823010578 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 6911262 (mod 8388608): B = 65222853029650 (mod 79164837199872), clock 43, endpoint 698069779490 + 847288609443 z. -/
def route782 : Chain :=
  ⟨⟨65222853029650, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65222853029650 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 6911389 (mod 8388608): B = 65224051552018 (mod 79164837199872), clock 43, endpoint 77564734121 + 94143178827 z. -/
def route783 : Chain :=
  ⟨⟨65224051552018, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65224051552018 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 6911474 (mod 8388608): B = 65224853712658 (mod 79164837199872), clock 43, endpoint 232697064161 + 282429536481 z. -/
def route784 : Chain :=
  ⟨⟨65224853712658, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65224853712658 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 6911485 (mod 8388608): B = 65224957521682 (mod 79164837199872), clock 43, endpoint 8618423501 + 10460353203 z. -/
def route785 : Chain :=
  ⟨⟨65224957521682, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65224957521682 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 6912231 (mod 8388608): B = 65231997660946 (mod 79164837199872), clock 43, endpoint 77574183671 + 94143178827 z. -/
def route786 : Chain :=
  ⟨⟨65231997660946, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65231997660946 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 6912317 (mod 8388608): B = 65232809258770 (mod 79164837199872), clock 43, endpoint 25858382942 + 31381059609 z. -/
def route787 : Chain :=
  ⟨⟨65232809258770, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65232809258770 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 6912616 (mod 8388608): B = 65235630976786 (mod 79164837199872), clock 43, endpoint 698206539818 + 847288609443 z. -/
def route788 : Chain :=
  ⟨⟨65235630976786, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65235630976786 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 6912985 (mod 8388608): B = 65239113297682 (mod 79164837199872), clock 43, endpoint 25860881873 + 31381059609 z. -/
def route789 : Chain :=
  ⟨⟨65239113297682, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65239113297682 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 6913057 (mod 8388608): B = 65239792774930 (mod 79164837199872), clock 43, endpoint 698251082879 + 847288609443 z. -/
def route790 : Chain :=
  ⟨⟨65239792774930, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65239792774930 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 6913501 (mod 8388608): B = 65243982884626 (mod 79164837199872), clock 43, endpoint 25862812184 + 31381059609 z. -/
def route791 : Chain :=
  ⟨⟨65243982884626, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65243982884626 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 6913577 (mod 8388608): B = 65244700110610 (mod 79164837199872), clock 43, endpoint 25863096494 + 31381059609 z. -/
def route792 : Chain :=
  ⟨⟨65244700110610, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65244700110610 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 6913883 (mod 8388608): B = 65247587888914 (mod 79164837199872), clock 43, endpoint 25864241213 + 31381059609 z. -/
def route793 : Chain :=
  ⟨⟨65247587888914, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65247587888914 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 6914224 (mod 8388608): B = 65250805968658 (mod 79164837199872), clock 43, endpoint 232789651778 + 282429536481 z. -/
def route794 : Chain :=
  ⟨⟨65250805968658, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65250805968658 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 6914515 (mod 8388608): B = 65253552189202 (mod 79164837199872), clock 43, endpoint 698398347692 + 847288609443 z. -/
def route795 : Chain :=
  ⟨⟨65253552189202, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65253552189202 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 6914559 (mod 8388608): B = 65253967425298 (mod 79164837199872), clock 43, endpoint 698402791898 + 847288609443 z. -/
def route796 : Chain :=
  ⟨⟨65253967425298, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65253967425298 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 6915602 (mod 8388608): B = 65263810408210 (mod 79164837199872), clock 43, endpoint 77612015531 + 94143178827 z. -/
def route797 : Chain :=
  ⟨⟨65263810408210, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65263810408210 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 6915810 (mod 8388608): B = 65265773342482 (mod 79164837199872), clock 43, endpoint 77614349861 + 94143178827 z. -/
def route798 : Chain :=
  ⟨⟨65265773342482, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65265773342482 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 6915879 (mod 8388608): B = 65266424508178 (mod 79164837199872), clock 43, endpoint 77615124230 + 94143178827 z. -/
def route799 : Chain :=
  ⟨⟨65266424508178, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65266424508178 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 6916111 (mod 8388608): B = 65268613934866 (mod 79164837199872), clock 43, endpoint 25872575969 + 31381059609 z. -/
def route800 : Chain :=
  ⟨⟨65268613934866, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65268613934866 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 6916115 (mod 8388608): B = 65268651683602 (mod 79164837199872), clock 43, endpoint 232853318390 + 282429536481 z. -/
def route801 : Chain :=
  ⟨⟨65268651683602, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65268651683602 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 6916306 (mod 8388608): B = 65270454185746 (mod 79164837199872), clock 43, endpoint 698579247062 + 847288609443 z. -/
def route802 : Chain :=
  ⟨⟨65270454185746, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65270454185746 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 6916766 (mod 8388608): B = 65274795290386 (mod 79164837199872), clock 43, endpoint 698625709211 + 847288609443 z. -/
def route803 : Chain :=
  ⟨⟨65274795290386, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65274795290386 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 6916767 (mod 8388608): B = 65274804727570 (mod 79164837199872), clock 43, endpoint 232875270074 + 282429536481 z. -/
def route804 : Chain :=
  ⟨⟨65274804727570, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65274804727570 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 6916913 (mod 8388608): B = 65276182556434 (mod 79164837199872), clock 43, endpoint 25875576182 + 31381059609 z. -/
def route805 : Chain :=
  ⟨⟨65276182556434, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65276182556434 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 6917238 (mod 8388608): B = 65279249641234 (mod 79164837199872), clock 43, endpoint 77630375936 + 94143178827 z. -/
def route806 : Chain :=
  ⟨⟨65279249641234, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65279249641234 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 6917610 (mod 8388608): B = 65282760273682 (mod 79164837199872), clock 43, endpoint 25878183599 + 31381059609 z. -/
def route807 : Chain :=
  ⟨⟨65282760273682, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65282760273682 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 6917742 (mod 8388608): B = 65284005981970 (mod 79164837199872), clock 43, endpoint 698724289772 + 847288609443 z. -/
def route808 : Chain :=
  ⟨⟨65284005981970, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65284005981970 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 6917922 (mod 8388608): B = 65285704675090 (mod 79164837199872), clock 43, endpoint 25879350764 + 31381059609 z. -/
def route809 : Chain :=
  ⟨⟨65285704675090, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65285704675090 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 6918134 (mod 8388608): B = 65287705358098 (mod 79164837199872), clock 43, endpoint 232921294535 + 282429536481 z. -/
def route810 : Chain :=
  ⟨⟨65287705358098, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65287705358098 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 6918308 (mod 8388608): B = 65289347428114 (mod 79164837199872), clock 43, endpoint 232927152806 + 282429536481 z. -/
def route811 : Chain :=
  ⟨⟨65289347428114, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65289347428114 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 6918489 (mod 8388608): B = 65291055558418 (mod 79164837199872), clock 43, endpoint 698799740267 + 847288609443 z. -/
def route812 : Chain :=
  ⟨⟨65291055558418, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65291055558418 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 6918610 (mod 8388608): B = 65292197457682 (mod 79164837199872), clock 43, endpoint 2096435885492 + 2541865828329 z. -/
def route813 : Chain :=
  ⟨⟨65292197457682, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65292197457682 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 6918941 (mod 8388608): B = 65295321165586 (mod 79164837199872), clock 43, endpoint 698845394378 + 847288609443 z. -/
def route814 : Chain :=
  ⟨⟨65295321165586, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65295321165586 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 6919428 (mod 8388608): B = 65299917074194 (mod 79164837199872), clock 43, endpoint 698894583653 + 847288609443 z. -/
def route815 : Chain :=
  ⟨⟨65299917074194, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65299917074194 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 6919571 (mod 8388608): B = 65301266591506 (mod 79164837199872), clock 43, endpoint 77656558592 + 94143178827 z. -/
def route816 : Chain :=
  ⟨⟨65301266591506, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65301266591506 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 6919666 (mod 8388608): B = 65302163123986 (mod 79164837199872), clock 43, endpoint 232972874255 + 282429536481 z. -/
def route817 : Chain :=
  ⟨⟨65302163123986, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65302163123986 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 6919950 (mod 8388608): B = 65304843284242 (mod 79164837199872), clock 43, endpoint 698947308092 + 847288609443 z. -/
def route818 : Chain :=
  ⟨⟨65304843284242, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65304843284242 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 6920006 (mod 8388608): B = 65305371766546 (mod 79164837199872), clock 43, endpoint 232984321451 + 282429536481 z. -/
def route819 : Chain :=
  ⟨⟨65305371766546, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65305371766546 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 6920327 (mod 8388608): B = 65308401102610 (mod 79164837199872), clock 43, endpoint 8629449221 + 10460353203 z. -/
def route820 : Chain :=
  ⟨⟨65308401102610, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65308401102610 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 6920848 (mod 8388608): B = 65313317875474 (mod 79164837199872), clock 43, endpoint 699038010287 + 847288609443 z. -/
def route821 : Chain :=
  ⟨⟨65313317875474, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65313317875474 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 6920881 (mod 8388608): B = 65313629302546 (mod 79164837199872), clock 43, endpoint 8630140043 + 10460353203 z. -/
def route822 : Chain :=
  ⟨⟨65313629302546, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65313629302546 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 6920980 (mod 8388608): B = 65314563583762 (mod 79164837199872), clock 43, endpoint 2097154028711 + 2541865828329 z. -/
def route823 : Chain :=
  ⟨⟨65314563583762, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65314563583762 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 6921031 (mod 8388608): B = 65315044880146 (mod 79164837199872), clock 43, endpoint 77672943794 + 94143178827 z. -/
def route824 : Chain :=
  ⟨⟨65315044880146, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65315044880146 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 6921046 (mod 8388608): B = 65315186437906 (mod 79164837199872), clock 43, endpoint 2097174027638 + 2541865828329 z. -/
def route825 : Chain :=
  ⟨⟨65315186437906, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65315186437906 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 6921245 (mod 8388608): B = 65317064437522 (mod 79164837199872), clock 43, endpoint 77675345462 + 94143178827 z. -/
def route826 : Chain :=
  ⟨⟨65317064437522, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65317064437522 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 6921414 (mod 8388608): B = 65318659321618 (mod 79164837199872), clock 43, endpoint 77677242104 + 94143178827 z. -/
def route827 : Chain :=
  ⟨⟨65318659321618, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65318659321618 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 6922494 (mod 8388608): B = 65328851480338 (mod 79164837199872), clock 43, endpoint 77689362665 + 94143178827 z. -/
def route828 : Chain :=
  ⟨⟨65328851480338, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65328851480338 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 6922563 (mod 8388608): B = 65329502646034 (mod 79164837199872), clock 43, endpoint 77690137034 + 94143178827 z. -/
def route829 : Chain :=
  ⟨⟨65329502646034, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65329502646034 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 6923310 (mod 8388608): B = 65336552222482 (mod 79164837199872), clock 43, endpoint 233095561265 + 282429536481 z. -/
def route830 : Chain :=
  ⟨⟨65336552222482, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65336552222482 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 6924910 (mod 8388608): B = 65351651716882 (mod 79164837199872), clock 43, endpoint 2098344873809 + 2541865828329 z. -/
def route831 : Chain :=
  ⟨⟨65351651716882, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65351651716882 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 6924928 (mod 8388608): B = 65351821586194 (mod 79164837199872), clock 43, endpoint 699450109355 + 847288609443 z. -/
def route832 : Chain :=
  ⟨⟨65351821586194, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65351821586194 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 6924992 (mod 8388608): B = 65352425565970 (mod 79164837199872), clock 43, endpoint 233152191218 + 282429536481 z. -/
def route833 : Chain :=
  ⟨⟨65352425565970, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65352425565970 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 6925341 (mod 8388608): B = 65355719143186 (mod 79164837199872), clock 43, endpoint 25907104604 + 31381059609 z. -/
def route834 : Chain :=
  ⟨⟨65355719143186, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65355719143186 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 6925650 (mod 8388608): B = 65358635233042 (mod 79164837199872), clock 43, endpoint 25908260546 + 31381059609 z. -/
def route835 : Chain :=
  ⟨⟨65358635233042, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65358635233042 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 6925663 (mod 8388608): B = 65358757916434 (mod 79164837199872), clock 43, endpoint 77724927533 + 94143178827 z. -/
def route836 : Chain :=
  ⟨⟨65358757916434, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65358757916434 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 6925943 (mod 8388608): B = 65361400327954 (mod 79164837199872), clock 43, endpoint 77728069901 + 94143178827 z. -/
def route837 : Chain :=
  ⟨⟨65361400327954, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65361400327954 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 6926242 (mod 8388608): B = 65364222045970 (mod 79164837199872), clock 43, endpoint 25910475167 + 31381059609 z. -/
def route838 : Chain :=
  ⟨⟨65364222045970, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65364222045970 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 6926268 (mod 8388608): B = 65364467412754 (mod 79164837199872), clock 43, endpoint 2098756366850 + 2541865828329 z. -/
def route839 : Chain :=
  ⟨⟨65364467412754, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65364467412754 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 6926392 (mod 8388608): B = 65365637623570 (mod 79164837199872), clock 43, endpoint 77733108911 + 94143178827 z. -/
def route840 : Chain :=
  ⟨⟨65365637623570, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65365637623570 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 6926393 (mod 8388608): B = 65365647060754 (mod 79164837199872), clock 43, endpoint 77733120134 + 94143178827 z. -/
def route841 : Chain :=
  ⟨⟨65365647060754, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65365647060754 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 6926443 (mod 8388608): B = 65366118919954 (mod 79164837199872), clock 43, endpoint 233201043812 + 282429536481 z. -/
def route842 : Chain :=
  ⟨⟨65366118919954, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65366118919954 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 6926535 (mod 8388608): B = 65366987140882 (mod 79164837199872), clock 43, endpoint 77734713764 + 94143178827 z. -/
def route843 : Chain :=
  ⟨⟨65366987140882, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65366987140882 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 6926557 (mod 8388608): B = 65367194758930 (mod 79164837199872), clock 43, endpoint 25911653555 + 31381059609 z. -/
def route844 : Chain :=
  ⟨⟨65367194758930, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65367194758930 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 6926653 (mod 8388608): B = 65368100728594 (mod 79164837199872), clock 43, endpoint 233208114140 + 282429536481 z. -/
def route845 : Chain :=
  ⟨⟨65368100728594, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65368100728594 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 6926779 (mod 8388608): B = 65369289813778 (mod 79164837199872), clock 43, endpoint 233212356335 + 282429536481 z. -/
def route846 : Chain :=
  ⟨⟨65369289813778, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65369289813778 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 6926791 (mod 8388608): B = 65369403059986 (mod 79164837199872), clock 43, endpoint 233212760354 + 282429536481 z. -/
def route847 : Chain :=
  ⟨⟨65369403059986, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65369403059986 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 6927555 (mod 8388608): B = 65376613068562 (mod 79164837199872), clock 43, endpoint 699715448630 + 847288609443 z. -/
def route848 : Chain :=
  ⟨⟨65376613068562, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65376613068562 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 6927662 (mod 8388608): B = 65377622847250 (mod 79164837199872), clock 43, endpoint 233242085378 + 282429536481 z. -/
def route849 : Chain :=
  ⟨⟨65377622847250, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65377622847250 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 6928432 (mod 8388608): B = 65384889478930 (mod 79164837199872), clock 43, endpoint 699804029729 + 847288609443 z. -/
def route850 : Chain :=
  ⟨⟨65384889478930, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65384889478930 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 6928811 (mod 8388608): B = 65388466171666 (mod 79164837199872), clock 43, endpoint 233280770168 + 282429536481 z. -/
def route851 : Chain :=
  ⟨⟨65388466171666, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65388466171666 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 6928887 (mod 8388608): B = 65389183397650 (mod 79164837199872), clock 43, endpoint 25920369884 + 31381059609 z. -/
def route852 : Chain :=
  ⟨⟨65389183397650, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65389183397650 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 6928922 (mod 8388608): B = 65389513699090 (mod 79164837199872), clock 43, endpoint 25920500816 + 31381059609 z. -/
def route853 : Chain :=
  ⟨⟨65389513699090, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65389513699090 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 6928990 (mod 8388608): B = 65390155427602 (mod 79164837199872), clock 43, endpoint 699860390336 + 847288609443 z. -/
def route854 : Chain :=
  ⟨⟨65390155427602, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65390155427602 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 6929332 (mod 8388608): B = 65393382944530 (mod 79164837199872), clock 43, endpoint 233298311312 + 282429536481 z. -/
def route855 : Chain :=
  ⟨⟨65393382944530, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65393382944530 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 6929476 (mod 8388608): B = 65394741899026 (mod 79164837199872), clock 43, endpoint 699909478607 + 847288609443 z. -/
def route856 : Chain :=
  ⟨⟨65394741899026, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65394741899026 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 6929595 (mod 8388608): B = 65395864923922 (mod 79164837199872), clock 43, endpoint 77769055352 + 94143178827 z. -/
def route857 : Chain :=
  ⟨⟨65395864923922, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65395864923922 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 6929890 (mod 8388608): B = 65398648893202 (mod 79164837199872), clock 43, endpoint 233317098182 + 282429536481 z. -/
def route858 : Chain :=
  ⟨⟨65398648893202, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65398648893202 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 6930603 (mod 8388608): B = 65405377605394 (mod 79164837199872), clock 43, endpoint 700023310877 + 847288609443 z. -/
def route859 : Chain :=
  ⟨⟨65405377605394, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65405377605394 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 6930663 (mod 8388608): B = 65405943836434 (mod 79164837199872), clock 43, endpoint 25927013747 + 31381059609 z. -/
def route860 : Chain :=
  ⟨⟨65405943836434, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65405943836434 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 6930724 (mod 8388608): B = 65406519504658 (mod 79164837199872), clock 43, endpoint 233345177480 + 282429536481 z. -/
def route861 : Chain :=
  ⟨⟨65406519504658, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65406519504658 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 6931128 (mod 8388608): B = 65410332126994 (mod 79164837199872), clock 43, endpoint 77786259815 + 94143178827 z. -/
def route862 : Chain :=
  ⟨⟨65410332126994, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65410332126994 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 6931289 (mod 8388608): B = 65411851513618 (mod 79164837199872), clock 43, endpoint 8643118520 + 10460353203 z. -/
def route863 : Chain :=
  ⟨⟨65411851513618, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65411851513618 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 6931387 (mod 8388608): B = 65412776357650 (mod 79164837199872), clock 43, endpoint 700102498538 + 847288609443 z. -/
def route864 : Chain :=
  ⟨⟨65412776357650, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65412776357650 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 6931440 (mod 8388608): B = 65413276528402 (mod 79164837199872), clock 43, endpoint 77789761310 + 94143178827 z. -/
def route865 : Chain :=
  ⟨⟨65413276528402, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65413276528402 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 6932071 (mod 8388608): B = 65419231391506 (mod 79164837199872), clock 43, endpoint 8644093652 + 10460353203 z. -/
def route866 : Chain :=
  ⟨⟨65419231391506, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65419231391506 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 6932130 (mod 8388608): B = 65419788185362 (mod 79164837199872), clock 43, endpoint 25932501668 + 31381059609 z. -/
def route867 : Chain :=
  ⟨⟨65419788185362, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65419788185362 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 6932173 (mod 8388608): B = 65420193984274 (mod 79164837199872), clock 43, endpoint 77797987580 + 94143178827 z. -/
def route868 : Chain :=
  ⟨⟨65420193984274, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65420193984274 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 6932647 (mod 8388608): B = 65424667209490 (mod 79164837199872), clock 43, endpoint 25934435720 + 31381059609 z. -/
def route869 : Chain :=
  ⟨⟨65424667209490, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65424667209490 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 6933420 (mod 8388608): B = 65431962152722 (mod 79164837199872), clock 43, endpoint 233435947013 + 282429536481 z. -/
def route870 : Chain :=
  ⟨⟨65431962152722, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65431962152722 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 6933906 (mod 8388608): B = 65436548624146 (mod 79164837199872), clock 43, endpoint 25939145531 + 31381059609 z. -/
def route871 : Chain :=
  ⟨⟨65436548624146, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65436548624146 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 6934145 (mod 8388608): B = 65438804111122 (mod 79164837199872), clock 43, endpoint 25940039609 + 31381059609 z. -/
def route872 : Chain :=
  ⟨⟨65438804111122, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65438804111122 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 6934183 (mod 8388608): B = 65439162724114 (mod 79164837199872), clock 43, endpoint 25940181764 + 31381059609 z. -/
def route873 : Chain :=
  ⟨⟨65439162724114, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65439162724114 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 6934221 (mod 8388608): B = 65439521337106 (mod 79164837199872), clock 43, endpoint 25940323919 + 31381059609 z. -/
def route874 : Chain :=
  ⟨⟨65439521337106, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65439521337106 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 6934311 (mod 8388608): B = 65440370683666 (mod 79164837199872), clock 43, endpoint 233465945402 + 282429536481 z. -/
def route875 : Chain :=
  ⟨⟨65440370683666, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65440370683666 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 6934422 (mod 8388608): B = 65441418211090 (mod 79164837199872), clock 43, endpoint 25941075842 + 31381059609 z. -/
def route876 : Chain :=
  ⟨⟨65441418211090, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65441418211090 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 6934450 (mod 8388608): B = 65441682452242 (mod 79164837199872), clock 43, endpoint 233470625285 + 282429536481 z. -/
def route877 : Chain :=
  ⟨⟨65441682452242, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65441682452242 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 6934635 (mod 8388608): B = 65443428331282 (mod 79164837199872), clock 43, endpoint 233476853906 + 282429536481 z. -/
def route878 : Chain :=
  ⟨⟨65443428331282, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65443428331282 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 6935017 (mod 8388608): B = 65447033335570 (mod 79164837199872), clock 43, endpoint 25943301686 + 31381059609 z. -/
def route879 : Chain :=
  ⟨⟨65447033335570, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65447033335570 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 6935024 (mod 8388608): B = 65447099395858 (mod 79164837199872), clock 43, endpoint 700469852537 + 847288609443 z. -/
def route880 : Chain :=
  ⟨⟨65447099395858, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65447099395858 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 6935062 (mod 8388608): B = 65447458008850 (mod 79164837199872), clock 43, endpoint 77830410080 + 94143178827 z. -/
def route881 : Chain :=
  ⟨⟨65447458008850, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65447458008850 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 6935119 (mod 8388608): B = 65447995928338 (mod 79164837199872), clock 43, endpoint 25943683259 + 31381059609 z. -/
def route882 : Chain :=
  ⟨⟨65447995928338, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65447995928338 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 6935424 (mod 8388608): B = 65450874269458 (mod 79164837199872), clock 43, endpoint 233503418135 + 282429536481 z. -/
def route883 : Chain :=
  ⟨⟨65450874269458, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65450874269458 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 6935463 (mod 8388608): B = 65451242319634 (mod 79164837199872), clock 43, endpoint 233504731199 + 282429536481 z. -/
def route884 : Chain :=
  ⟨⟨65451242319634, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65451242319634 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 6935689 (mod 8388608): B = 65453375123218 (mod 79164837199872), clock 43, endpoint 77837446739 + 94143178827 z. -/
def route885 : Chain :=
  ⟨⟨65453375123218, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65453375123218 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 6936062 (mod 8388608): B = 65456895192850 (mod 79164837199872), clock 43, endpoint 233524898462 + 282429536481 z. -/
def route886 : Chain :=
  ⟨⟨65456895192850, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65456895192850 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 6936209 (mod 8388608): B = 65458282458898 (mod 79164837199872), clock 43, endpoint 77843282564 + 94143178827 z. -/
def route887 : Chain :=
  ⟨⟨65458282458898, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65458282458898 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 6936731 (mod 8388608): B = 65463208668946 (mod 79164837199872), clock 43, endpoint 77849140835 + 94143178827 z. -/
def route888 : Chain :=
  ⟨⟨65463208668946, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65463208668946 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 6936790 (mod 8388608): B = 65463765462802 (mod 79164837199872), clock 43, endpoint 25949934326 + 31381059609 z. -/
def route889 : Chain :=
  ⟨⟨65463765462802, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65463765462802 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 6937176 (mod 8388608): B = 65467408215826 (mod 79164837199872), clock 43, endpoint 233562404864 + 282429536481 z. -/
def route890 : Chain :=
  ⟨⟨65467408215826, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65467408215826 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 6937898 (mod 8388608): B = 65474221862674 (mod 79164837199872), clock 43, endpoint 233586713324 + 282429536481 z. -/
def route891 : Chain :=
  ⟨⟨65474221862674, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65474221862674 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 6937982 (mod 8388608): B = 65475014586130 (mod 79164837199872), clock 43, endpoint 700768624358 + 847288609443 z. -/
def route892 : Chain :=
  ⟨⟨65475014586130, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65475014586130 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 6938808 (mod 8388608): B = 65482809700114 (mod 79164837199872), clock 43, endpoint 25957483490 + 31381059609 z. -/
def route893 : Chain :=
  ⟨⟨65482809700114, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65482809700114 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 6938926 (mod 8388608): B = 65483923287826 (mod 79164837199872), clock 43, endpoint 77873774753 + 94143178827 z. -/
def route894 : Chain :=
  ⟨⟨65483923287826, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65483923287826 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 6939377 (mod 8388608): B = 65488179457810 (mod 79164837199872), clock 43, endpoint 77878836209 + 94143178827 z. -/
def route895 : Chain :=
  ⟨⟨65488179457810, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65488179457810 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 6940178 (mod 8388608): B = 65495738642194 (mod 79164837199872), clock 43, endpoint 77887825625 + 94143178827 z. -/
def route896 : Chain :=
  ⟨⟨65495738642194, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65495738642194 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 6940403 (mod 8388608): B = 65497862008594 (mod 79164837199872), clock 43, endpoint 233671052225 + 282429536481 z. -/
def route897 : Chain :=
  ⟨⟨65497862008594, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65497862008594 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 6940465 (mod 8388608): B = 65498447114002 (mod 79164837199872), clock 43, endpoint 25963682186 + 31381059609 z. -/
def route898 : Chain :=
  ⟨⟨65498447114002, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65498447114002 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 6940689 (mod 8388608): B = 65500561043218 (mod 79164837199872), clock 43, endpoint 25964520149 + 31381059609 z. -/
def route899 : Chain :=
  ⟨⟨65500561043218, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65500561043218 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 6940982 (mod 8388608): B = 65503326138130 (mod 79164837199872), clock 43, endpoint 77896848710 + 94143178827 z. -/
def route900 : Chain :=
  ⟨⟨65503326138130, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65503326138130 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 6941675 (mod 8388608): B = 65509866106642 (mod 79164837199872), clock 43, endpoint 77904626069 + 94143178827 z. -/
def route901 : Chain :=
  ⟨⟨65509866106642, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65509866106642 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 6941731 (mod 8388608): B = 65510394588946 (mod 79164837199872), clock 43, endpoint 701147290877 + 847288609443 z. -/
def route902 : Chain :=
  ⟨⟨65510394588946, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65510394588946 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 6941803 (mod 8388608): B = 65511074066194 (mod 79164837199872), clock 43, endpoint 25968687527 + 31381059609 z. -/
def route903 : Chain :=
  ⟨⟨65511074066194, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65511074066194 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 6941806 (mod 8388608): B = 65511102377746 (mod 79164837199872), clock 43, endpoint 233718288743 + 282429536481 z. -/
def route904 : Chain :=
  ⟨⟨65511102377746, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65511102377746 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 6941904 (mod 8388608): B = 65512027221778 (mod 79164837199872), clock 43, endpoint 701164764686 + 847288609443 z. -/
def route905 : Chain :=
  ⟨⟨65512027221778, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65512027221778 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 6942777 (mod 8388608): B = 65520265883410 (mod 79164837199872), clock 43, endpoint 25972331177 + 31381059609 z. -/
def route906 : Chain :=
  ⟨⟨65520265883410, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65520265883410 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 6942908 (mod 8388608): B = 65521502154514 (mod 79164837199872), clock 43, endpoint 233755391126 + 282429536481 z. -/
def route907 : Chain :=
  ⟨⟨65521502154514, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65521502154514 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 6942928 (mod 8388608): B = 65521690898194 (mod 79164837199872), clock 43, endpoint 77918688164 + 94143178827 z. -/
def route908 : Chain :=
  ⟨⟨65521690898194, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65521690898194 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 6943152 (mod 8388608): B = 65523804827410 (mod 79164837199872), clock 43, endpoint 233763606173 + 282429536481 z. -/
def route909 : Chain :=
  ⟨⟨65523804827410, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65523804827410 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 6943616 (mod 8388608): B = 65528183680786 (mod 79164837199872), clock 43, endpoint 233779228229 + 282429536481 z. -/
def route910 : Chain :=
  ⟨⟨65528183680786, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65528183680786 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 6943779 (mod 8388608): B = 65529721941778 (mod 79164837199872), clock 43, endpoint 233784716150 + 282429536481 z. -/
def route911 : Chain :=
  ⟨⟨65529721941778, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65529721941778 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 6943961 (mod 8388608): B = 65531439509266 (mod 79164837199872), clock 43, endpoint 25976760419 + 31381059609 z. -/
def route912 : Chain :=
  ⟨⟨65531439509266, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65531439509266 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 6943965 (mod 8388608): B = 65531477258002 (mod 79164837199872), clock 43, endpoint 233790978440 + 282429536481 z. -/
def route913 : Chain :=
  ⟨⟨65531477258002, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65531477258002 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 6944208 (mod 8388608): B = 65533770493714 (mod 79164837199872), clock 43, endpoint 233799159818 + 282429536481 z. -/
def route914 : Chain :=
  ⟨⟨65533770493714, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65533770493714 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 6944321 (mod 8388608): B = 65534836895506 (mod 79164837199872), clock 43, endpoint 77934321443 + 94143178827 z. -/
def route915 : Chain :=
  ⟨⟨65534836895506, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65534836895506 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 6944475 (mod 8388608): B = 65536290221842 (mod 79164837199872), clock 43, endpoint 233808149234 + 282429536481 z. -/
def route916 : Chain :=
  ⟨⟨65536290221842, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65536290221842 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 6944728 (mod 8388608): B = 65538677829394 (mod 79164837199872), clock 43, endpoint 25979629700 + 31381059609 z. -/
def route917 : Chain :=
  ⟨⟨65538677829394, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65538677829394 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 6944811 (mod 8388608): B = 65539461115666 (mod 79164837199872), clock 43, endpoint 77939820587 + 94143178827 z. -/
def route918 : Chain :=
  ⟨⟨65539461115666, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65539461115666 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 6944828 (mod 8388608): B = 65539621547794 (mod 79164837199872), clock 43, endpoint 701460102350 + 847288609443 z. -/
def route919 : Chain :=
  ⟨⟨65539621547794, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65539621547794 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 6945188 (mod 8388608): B = 65543018934034 (mod 79164837199872), clock 43, endpoint 701496464033 + 847288609443 z. -/
def route920 : Chain :=
  ⟨⟨65543018934034, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65543018934034 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 6945610 (mod 8388608): B = 65547001425682 (mod 79164837199872), clock 43, endpoint 77948787557 + 94143178827 z. -/
def route921 : Chain :=
  ⟨⟨65547001425682, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65547001425682 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 6945737 (mod 8388608): B = 65548199948050 (mod 79164837199872), clock 43, endpoint 25983404282 + 31381059609 z. -/
def route922 : Chain :=
  ⟨⟨65548199948050, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65548199948050 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 6945768 (mod 8388608): B = 65548492500754 (mod 79164837199872), clock 43, endpoint 701555046743 + 847288609443 z. -/
def route923 : Chain :=
  ⟨⟨65548492500754, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65548492500754 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 6945820 (mod 8388608): B = 65548983234322 (mod 79164837199872), clock 43, endpoint 2104680896957 + 2541865828329 z. -/
def route924 : Chain :=
  ⟨⟨65548983234322, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65548983234322 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 6946350 (mod 8388608): B = 65553984941842 (mod 79164837199872), clock 43, endpoint 2104841494388 + 2541865828329 z. -/
def route925 : Chain :=
  ⟨⟨65553984941842, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65553984941842 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 6946390 (mod 8388608): B = 65554362429202 (mod 79164837199872), clock 43, endpoint 233872623884 + 282429536481 z. -/
def route926 : Chain :=
  ⟨⟨65554362429202, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65554362429202 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 6946546 (mod 8388608): B = 65555834629906 (mod 79164837199872), clock 43, endpoint 701633628380 + 847288609443 z. -/
def route927 : Chain :=
  ⟨⟨65555834629906, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65555834629906 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 6946792 (mod 8388608): B = 65558156177170 (mod 79164837199872), clock 43, endpoint 77962052837 + 94143178827 z. -/
def route928 : Chain :=
  ⟨⟨65558156177170, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65558156177170 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 6946827 (mod 8388608): B = 65558486478610 (mod 79164837199872), clock 43, endpoint 77962445633 + 94143178827 z. -/
def route929 : Chain :=
  ⟨⟨65558486478610, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65558486478610 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 6947416 (mod 8388608): B = 65564044979986 (mod 79164837199872), clock 43, endpoint 701721502445 + 847288609443 z. -/
def route930 : Chain :=
  ⟨⟨65564044979986, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65564044979986 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 6947599 (mod 8388608): B = 65565771984658 (mod 79164837199872), clock 43, endpoint 77971109591 + 94143178827 z. -/
def route931 : Chain :=
  ⟨⟨65565771984658, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65565771984658 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 6947886 (mod 8388608): B = 65568480456466 (mod 79164837199872), clock 43, endpoint 2105306923925 + 2541865828329 z. -/
def route932 : Chain :=
  ⟨⟨65568480456466, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65568480456466 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 6948864 (mod 8388608): B = 65577710022418 (mod 79164837199872), clock 43, endpoint 2105603271632 + 2541865828329 z. -/
def route933 : Chain :=
  ⟨⟨65577710022418, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65577710022418 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 6948915 (mod 8388608): B = 65578191318802 (mod 79164837199872), clock 43, endpoint 77985878717 + 94143178827 z. -/
def route934 : Chain :=
  ⟨⟨65578191318802, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65578191318802 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 6949052 (mod 8388608): B = 65579484213010 (mod 79164837199872), clock 43, endpoint 701886746090 + 847288609443 z. -/
def route935 : Chain :=
  ⟨⟨65579484213010, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65579484213010 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 6949476 (mod 8388608): B = 65583485579026 (mod 79164837199872), clock 43, endpoint 233976524024 + 282429536481 z. -/
def route936 : Chain :=
  ⟨⟨65583485579026, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65583485579026 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 6949632 (mod 8388608): B = 65584957779730 (mod 79164837199872), clock 43, endpoint 701945328800 + 847288609443 z. -/
def route937 : Chain :=
  ⟨⟨65584957779730, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65584957779730 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 6949929 (mod 8388608): B = 65587760623378 (mod 79164837199872), clock 43, endpoint 77997258578 + 94143178827 z. -/
def route938 : Chain :=
  ⟨⟨65587760623378, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65587760623378 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 6950992 (mod 8388608): B = 65597792349970 (mod 79164837199872), clock 43, endpoint 26003062784 + 31381059609 z. -/
def route939 : Chain :=
  ⟨⟨65597792349970, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65597792349970 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 6951275 (mod 8388608): B = 65600463073042 (mod 79164837199872), clock 43, endpoint 234037093160 + 282429536481 z. -/
def route940 : Chain :=
  ⟨⟨65600463073042, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65600463073042 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 6951551 (mod 8388608): B = 65603067735826 (mod 79164837199872), clock 43, endpoint 8668384652 + 10460353203 z. -/
def route941 : Chain :=
  ⟨⟨65603067735826, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65603067735826 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 6952396 (mod 8388608): B = 65611042156306 (mod 79164837199872), clock 43, endpoint 78024945080 + 94143178827 z. -/
def route942 : Chain :=
  ⟨⟨65611042156306, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65611042156306 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 6952459 (mod 8388608): B = 65611636698898 (mod 79164837199872), clock 43, endpoint 26008550705 + 31381059609 z. -/
def route943 : Chain :=
  ⟨⟨65611636698898, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65611636698898 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 6952667 (mod 8388608): B = 65613599633170 (mod 79164837199872), clock 43, endpoint 234083959328 + 282429536481 z. -/
def route944 : Chain :=
  ⟨⟨65613599633170, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65613599633170 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 6953074 (mod 8388608): B = 65617440567058 (mod 79164837199872), clock 43, endpoint 234097662296 + 282429536481 z. -/
def route945 : Chain :=
  ⟨⟨65617440567058, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65617440567058 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 6953233 (mod 8388608): B = 65618941079314 (mod 79164837199872), clock 43, endpoint 78034338515 + 94143178827 z. -/
def route946 : Chain :=
  ⟨⟨65618941079314, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65618941079314 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 6953293 (mod 8388608): B = 65619507310354 (mod 79164837199872), clock 43, endpoint 26011670627 + 31381059609 z. -/
def route947 : Chain :=
  ⟨⟨65619507310354, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65619507310354 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 6953441 (mod 8388608): B = 65620904013586 (mod 79164837199872), clock 43, endpoint 78036672845 + 94143178827 z. -/
def route948 : Chain :=
  ⟨⟨65620904013586, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65620904013586 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 6953643 (mod 8388608): B = 65622810324754 (mod 79164837199872), clock 43, endpoint 26012979947 + 31381059609 z. -/
def route949 : Chain :=
  ⟨⟨65622810324754, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65622810324754 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 6953955 (mod 8388608): B = 65625754726162 (mod 79164837199872), clock 43, endpoint 234127324001 + 282429536481 z. -/
def route950 : Chain :=
  ⟨⟨65625754726162, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65625754726162 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 6954130 (mod 8388608): B = 65627406233362 (mod 79164837199872), clock 43, endpoint 26014801772 + 31381059609 z. -/
def route951 : Chain :=
  ⟨⟨65627406233362, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65627406233362 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 6954173 (mod 8388608): B = 65627812032274 (mod 79164837199872), clock 43, endpoint 78044887892 + 94143178827 z. -/
def route952 : Chain :=
  ⟨⟨65627812032274, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65627812032274 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 6954436 (mod 8388608): B = 65630294011666 (mod 79164837199872), clock 43, endpoint 702430555250 + 847288609443 z. -/
def route953 : Chain :=
  ⟨⟨65630294011666, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65630294011666 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 6954512 (mod 8388608): B = 65631011237650 (mod 79164837199872), clock 43, endpoint 234146077202 + 282429536481 z. -/
def route954 : Chain :=
  ⟨⟨65631011237650, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65631011237650 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 6954622 (mod 8388608): B = 65632049327890 (mod 79164837199872), clock 43, endpoint 702449342120 + 847288609443 z. -/
def route955 : Chain :=
  ⟨⟨65632049327890, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65632049327890 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 6954640 (mod 8388608): B = 65632219197202 (mod 79164837199872), clock 43, endpoint 234150386735 + 282429536481 z. -/
def route956 : Chain :=
  ⟨⟨65632219197202, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65632219197202 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 6954826 (mod 8388608): B = 65633974513426 (mod 79164837199872), clock 43, endpoint 8672468483 + 10460353203 z. -/
def route957 : Chain :=
  ⟨⟨65633974513426, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65633974513426 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 6954836 (mod 8388608): B = 65634068885266 (mod 79164837199872), clock 43, endpoint 2107412871356 + 2541865828329 z. -/
def route958 : Chain :=
  ⟨⟨65634068885266, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65634068885266 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 6954930 (mod 8388608): B = 65634955980562 (mod 79164837199872), clock 43, endpoint 234160150520 + 282429536481 z. -/
def route959 : Chain :=
  ⟨⟨65634955980562, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65634955980562 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 6954938 (mod 8388608): B = 65635031478034 (mod 79164837199872), clock 43, endpoint 78053473289 + 94143178827 z. -/
def route960 : Chain :=
  ⟨⟨65635031478034, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65635031478034 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 6954990 (mod 8388608): B = 65635522211602 (mod 79164837199872), clock 43, endpoint 234162170615 + 282429536481 z. -/
def route961 : Chain :=
  ⟨⟨65635522211602, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65635522211602 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 6955065 (mod 8388608): B = 65636230000402 (mod 79164837199872), clock 43, endpoint 8672766509 + 10460353203 z. -/
def route962 : Chain :=
  ⟨⟨65636230000402, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65636230000402 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 6955704 (mod 8388608): B = 65642260360978 (mod 79164837199872), clock 43, endpoint 78062069909 + 94143178827 z. -/
def route963 : Chain :=
  ⟨⟨65642260360978, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65642260360978 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 6955974 (mod 8388608): B = 65644808400658 (mod 79164837199872), clock 43, endpoint 234195300146 + 282429536481 z. -/
def route964 : Chain :=
  ⟨⟨65644808400658, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65644808400658 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 6956011 (mod 8388608): B = 65645157576466 (mod 79164837199872), clock 43, endpoint 26021838431 + 31381059609 z. -/
def route965 : Chain :=
  ⟨⟨65645157576466, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65645157576466 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 6956215 (mod 8388608): B = 65647082762002 (mod 79164837199872), clock 43, endpoint 26022601577 + 31381059609 z. -/
def route966 : Chain :=
  ⟨⟨65647082762002, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65647082762002 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 6956403 (mod 8388608): B = 65648856952594 (mod 79164837199872), clock 43, endpoint 78069914606 + 94143178827 z. -/
def route967 : Chain :=
  ⟨⟨65648856952594, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65648856952594 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 6956715 (mod 8388608): B = 65651801354002 (mod 79164837199872), clock 43, endpoint 78073416101 + 94143178827 z. -/
def route968 : Chain :=
  ⟨⟨65651801354002, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65651801354002 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 6956842 (mod 8388608): B = 65652999876370 (mod 79164837199872), clock 43, endpoint 26024947130 + 31381059609 z. -/
def route969 : Chain :=
  ⟨⟨65652999876370, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65652999876370 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 6956946 (mod 8388608): B = 65653981343506 (mod 79164837199872), clock 43, endpoint 8675112062 + 10460353203 z. -/
def route970 : Chain :=
  ⟨⟨65653981343506, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65653981343506 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 6957124 (mod 8388608): B = 65655661162258 (mod 79164837199872), clock 43, endpoint 702702055811 + 847288609443 z. -/
def route971 : Chain :=
  ⟨⟨65655661162258, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65655661162258 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 6957471 (mod 8388608): B = 65658935865106 (mod 79164837199872), clock 43, endpoint 8675766722 + 10460353203 z. -/
def route972 : Chain :=
  ⟨⟨65658935865106, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65658935865106 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 6957476 (mod 8388608): B = 65658983051026 (mod 79164837199872), clock 43, endpoint 6324638485106 + 7625597484987 z. -/
def route973 : Chain :=
  ⟨⟨65658983051026, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65658983051026 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 6957507 (mod 8388608): B = 65659275603730 (mod 79164837199872), clock 43, endpoint 702740740601 + 847288609443 z. -/
def route974 : Chain :=
  ⟨⟨65659275603730, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65659275603730 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 6957676 (mod 8388608): B = 65660870487826 (mod 79164837199872), clock 43, endpoint 26028067052 + 31381059609 z. -/
def route975 : Chain :=
  ⟨⟨65660870487826, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65660870487826 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 6957739 (mod 8388608): B = 65661465030418 (mod 79164837199872), clock 43, endpoint 234254724563 + 282429536481 z. -/
def route976 : Chain :=
  ⟨⟨65661465030418, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65661465030418 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 6957794 (mod 8388608): B = 65661984075538 (mod 79164837199872), clock 43, endpoint 78085525439 + 94143178827 z. -/
def route977 : Chain :=
  ⟨⟨65661984075538, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65661984075538 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 6957858 (mod 8388608): B = 65662588055314 (mod 79164837199872), clock 43, endpoint 234258731081 + 282429536481 z. -/
def route978 : Chain :=
  ⟨⟨65662588055314, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65662588055314 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 6957952 (mod 8388608): B = 65663475150610 (mod 79164837199872), clock 43, endpoint 702785687681 + 847288609443 z. -/
def route979 : Chain :=
  ⟨⟨65663475150610, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65663475150610 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 6958238 (mod 8388608): B = 65666174185234 (mod 79164837199872), clock 43, endpoint 702814575017 + 847288609443 z. -/
def route980 : Chain :=
  ⟨⟨65666174185234, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65666174185234 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 6958303 (mod 8388608): B = 65666787602194 (mod 79164837199872), clock 43, endpoint 26030412605 + 31381059609 z. -/
def route981 : Chain :=
  ⟨⟨65666787602194, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65666787602194 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 6958450 (mod 8388608): B = 65668174868242 (mod 79164837199872), clock 43, endpoint 234278662670 + 282429536481 z. -/
def route982 : Chain :=
  ⟨⟨65668174868242, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65668174868242 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 6958504 (mod 8388608): B = 65668684476178 (mod 79164837199872), clock 43, endpoint 234280480754 + 282429536481 z. -/
def route983 : Chain :=
  ⟨⟨65668684476178, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65668684476178 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 6958718 (mod 8388608): B = 65670704033554 (mod 79164837199872), clock 43, endpoint 702863057261 + 847288609443 z. -/
def route984 : Chain :=
  ⟨⟨65670704033554, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65670704033554 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 6959010 (mod 8388608): B = 65673459691282 (mod 79164837199872), clock 43, endpoint 702892550630 + 847288609443 z. -/
def route985 : Chain :=
  ⟨⟨65673459691282, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65673459691282 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 6959568 (mod 8388608): B = 65678725639954 (mod 79164837199872), clock 43, endpoint 78105434582 + 94143178827 z. -/
def route986 : Chain :=
  ⟨⟨65678725639954, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65678725639954 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 6959827 (mod 8388608): B = 65681169870610 (mod 79164837199872), clock 43, endpoint 234325023815 + 282429536481 z. -/
def route987 : Chain :=
  ⟨⟨65681169870610, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65681169870610 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 6959839 (mod 8388608): B = 65681283116818 (mod 79164837199872), clock 43, endpoint 234325427834 + 282429536481 z. -/
def route988 : Chain :=
  ⟨⟨65681283116818, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65681283116818 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 6960183 (mod 8388608): B = 65684529508114 (mod 79164837199872), clock 43, endpoint 8679148508 + 10460353203 z. -/
def route989 : Chain :=
  ⟨⟨65684529508114, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65684529508114 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 6960585 (mod 8388608): B = 65688323256082 (mod 79164837199872), clock 43, endpoint 78116848112 + 94143178827 z. -/
def route990 : Chain :=
  ⟨⟨65688323256082, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65688323256082 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 6960923 (mod 8388608): B = 65691513024274 (mod 79164837199872), clock 43, endpoint 703085772566 + 847288609443 z. -/
def route991 : Chain :=
  ⟨⟨65691513024274, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65691513024274 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 6960993 (mod 8388608): B = 65692173627154 (mod 79164837199872), clock 43, endpoint 703092842894 + 847288609443 z. -/
def route992 : Chain :=
  ⟨⟨65692173627154, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65692173627154 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 6961134 (mod 8388608): B = 65693504270098 (mod 79164837199872), clock 43, endpoint 78123009395 + 94143178827 z. -/
def route993 : Chain :=
  ⟨⟨65693504270098, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65693504270098 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 6961854 (mod 8388608): B = 65700299042578 (mod 79164837199872), clock 43, endpoint 8681232197 + 10460353203 z. -/
def route994 : Chain :=
  ⟨⟨65700299042578, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65700299042578 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 6962136 (mod 8388608): B = 65702960328466 (mod 79164837199872), clock 43, endpoint 234402763745 + 282429536481 z. -/
def route995 : Chain :=
  ⟨⟨65702960328466, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65702960328466 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 6962689 (mod 8388608): B = 65708179091218 (mod 79164837199872), clock 43, endpoint 26046820253 + 31381059609 z. -/
def route996 : Chain :=
  ⟨⟨65708179091218, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65708179091218 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 6962799 (mod 8388608): B = 65709217181458 (mod 79164837199872), clock 43, endpoint 8682410585 + 10460353203 z. -/
def route997 : Chain :=
  ⟨⟨65709217181458, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65709217181458 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 6962832 (mod 8388608): B = 65709528608530 (mod 79164837199872), clock 43, endpoint 234426196829 + 282429536481 z. -/
def route998 : Chain :=
  ⟨⟨65709528608530, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65709528608530 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 6963421 (mod 8388608): B = 65715087109906 (mod 79164837199872), clock 43, endpoint 26049558602 + 31381059609 z. -/
def route999 : Chain :=
  ⟨⟨65715087109906, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65715087109906 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 6963431 (mod 8388608): B = 65715181481746 (mod 79164837199872), clock 43, endpoint 703339092290 + 847288609443 z. -/
def route1000 : Chain :=
  ⟨⟨65715181481746, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65715181481746 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 6963887 (mod 8388608): B = 65719484837650 (mod 79164837199872), clock 43, endpoint 8683767290 + 10460353203 z. -/
def route1001 : Chain :=
  ⟨⟨65719484837650, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65719484837650 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 6963945 (mod 8388608): B = 65720032194322 (mod 79164837199872), clock 43, endpoint 8683839614 + 10460353203 z. -/
def route1002 : Chain :=
  ⟨⟨65720032194322, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65720032194322 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 6964058 (mod 8388608): B = 65721098596114 (mod 79164837199872), clock 43, endpoint 78155824691 + 94143178827 z. -/
def route1003 : Chain :=
  ⟨⟨65721098596114, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65721098596114 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 6964771 (mod 8388608): B = 65727827308306 (mod 79164837199872), clock 43, endpoint 703474438547 + 847288609443 z. -/
def route1004 : Chain :=
  ⟨⟨65727827308306, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65727827308306 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 6964863 (mod 8388608): B = 65728695529234 (mod 79164837199872), clock 43, endpoint 78164858999 + 94143178827 z. -/
def route1005 : Chain :=
  ⟨⟨65728695529234, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65728695529234 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 6965455 (mod 8388608): B = 65734282342162 (mod 79164837199872), clock 43, endpoint 78171502862 + 94143178827 z. -/
def route1006 : Chain :=
  ⟨⟨65734282342162, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65734282342162 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 6965503 (mod 8388608): B = 65734735326994 (mod 79164837199872), clock 43, endpoint 234516124658 + 282429536481 z. -/
def route1007 : Chain :=
  ⟨⟨65734735326994, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65734735326994 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 6965715 (mod 8388608): B = 65736736010002 (mod 79164837199872), clock 43, endpoint 703569786959 + 847288609443 z. -/
def route1008 : Chain :=
  ⟨⟨65736736010002, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65736736010002 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 6966081 (mod 8388608): B = 65740190019346 (mod 79164837199872), clock 43, endpoint 234535584890 + 282429536481 z. -/
def route1009 : Chain :=
  ⟨⟨65740190019346, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65740190019346 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 6966095 (mod 8388608): B = 65740322139922 (mod 79164837199872), clock 43, endpoint 234536056247 + 282429536481 z. -/
def route1010 : Chain :=
  ⟨⟨65740322139922, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65740322139922 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 6966143 (mod 8388608): B = 65740775124754 (mod 79164837199872), clock 43, endpoint 234537672320 + 282429536481 z. -/
def route1011 : Chain :=
  ⟨⟨65740775124754, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65740775124754 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 6966255 (mod 8388608): B = 65741832089362 (mod 79164837199872), clock 43, endpoint 8686720118 + 10460353203 z. -/
def route1012 : Chain :=
  ⟨⟨65741832089362, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65741832089362 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 6966843 (mod 8388608): B = 65747381153554 (mod 79164837199872), clock 43, endpoint 78187080026 + 94143178827 z. -/
def route1013 : Chain :=
  ⟨⟨65747381153554, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65747381153554 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 6967393 (mod 8388608): B = 65752571604754 (mod 79164837199872), clock 43, endpoint 26064417512 + 31381059609 z. -/
def route1014 : Chain :=
  ⟨⟨65752571604754, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65752571604754 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 6967680 (mod 8388608): B = 65755280076562 (mod 79164837199872), clock 43, endpoint 78196473461 + 94143178827 z. -/
def route1015 : Chain :=
  ⟨⟨65755280076562, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65755280076562 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 6967763 (mod 8388608): B = 65756063362834 (mod 79164837199872), clock 43, endpoint 2111329933589 + 2541865828329 z. -/
def route1016 : Chain :=
  ⟨⟨65756063362834, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65756063362834 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 6967868 (mod 8388608): B = 65757054267154 (mod 79164837199872), clock 43, endpoint 234595750007 + 282429536481 z. -/
def route1017 : Chain :=
  ⟨⟨65757054267154, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65757054267154 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 6967993 (mod 8388608): B = 65758233915154 (mod 79164837199872), clock 43, endpoint 8688887354 + 10460353203 z. -/
def route1018 : Chain :=
  ⟨⟨65758233915154, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65758233915154 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 6968399 (mod 8388608): B = 65762065411858 (mod 79164837199872), clock 43, endpoint 26068180871 + 31381059609 z. -/
def route1019 : Chain :=
  ⟨⟨65762065411858, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65762065411858 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 6968415 (mod 8388608): B = 65762216406802 (mod 79164837199872), clock 43, endpoint 78204722177 + 94143178827 z. -/
def route1020 : Chain :=
  ⟨⟨65762216406802, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65762216406802 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 6968897 (mod 8388608): B = 65766765129490 (mod 79164837199872), clock 43, endpoint 78210131537 + 94143178827 z. -/
def route1021 : Chain :=
  ⟨⟨65766765129490, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65766765129490 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 6969243 (mod 8388608): B = 65770030395154 (mod 79164837199872), clock 43, endpoint 703926131447 + 847288609443 z. -/
def route1022 : Chain :=
  ⟨⟨65770030395154, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65770030395154 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 6969245 (mod 8388608): B = 65770049269522 (mod 79164837199872), clock 43, endpoint 26071345685 + 31381059609 z. -/
def route1023 : Chain :=
  ⟨⟨65770049269522, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65770049269522 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 6969296 (mod 8388608): B = 65770530565906 (mod 79164837199872), clock 43, endpoint 234643828232 + 282429536481 z. -/
def route1024 : Chain :=
  ⟨⟨65770530565906, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65770530565906 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 6969454 (mod 8388608): B = 65772021640978 (mod 79164837199872), clock 43, endpoint 78216382604 + 94143178827 z. -/
def route1025 : Chain :=
  ⟨⟨65772021640978, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65772021640978 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 6969583 (mod 8388608): B = 65773239037714 (mod 79164837199872), clock 43, endpoint 26072610113 + 31381059609 z. -/
def route1026 : Chain :=
  ⟨⟨65773239037714, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65773239037714 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 6969873 (mod 8388608): B = 65775975821074 (mod 79164837199872), clock 43, endpoint 78221084933 + 94143178827 z. -/
def route1027 : Chain :=
  ⟨⟨65775975821074, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65775975821074 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 6969904 (mod 8388608): B = 65776268373778 (mod 79164837199872), clock 43, endpoint 703992895535 + 847288609443 z. -/
def route1028 : Chain :=
  ⟨⟨65776268373778, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65776268373778 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 6970568 (mod 8388608): B = 65782534663954 (mod 79164837199872), clock 43, endpoint 78228884738 + 94143178827 z. -/
def route1029 : Chain :=
  ⟨⟨65782534663954, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65782534663954 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 6970734 (mod 8388608): B = 65784101236498 (mod 79164837199872), clock 43, endpoint 234692243138 + 282429536481 z. -/
def route1030 : Chain :=
  ⟨⟨65784101236498, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65784101236498 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 6970862 (mod 8388608): B = 65785309196050 (mod 79164837199872), clock 43, endpoint 234696552671 + 282429536481 z. -/
def route1031 : Chain :=
  ⟨⟨65785309196050, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65785309196050 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 6971242 (mod 8388608): B = 65788895325970 (mod 79164837199872), clock 43, endpoint 78236448866 + 94143178827 z. -/
def route1032 : Chain :=
  ⟨⟨65788895325970, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65788895325970 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 6971264 (mod 8388608): B = 65789102944018 (mod 79164837199872), clock 43, endpoint 78236695766 + 94143178827 z. -/
def route1033 : Chain :=
  ⟨⟨65789102944018, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65789102944018 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 6971566 (mod 8388608): B = 65791952973586 (mod 79164837199872), clock 43, endpoint 26080028345 + 31381059609 z. -/
def route1034 : Chain :=
  ⟨⟨65791952973586, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65791952973586 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 6971859 (mod 8388608): B = 65794718068498 (mod 79164837199872), clock 43, endpoint 2112571079012 + 2541865828329 z. -/
def route1035 : Chain :=
  ⟨⟨65794718068498, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65794718068498 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 6972614 (mod 8388608): B = 65801843142418 (mod 79164837199872), clock 43, endpoint 234755539400 + 282429536481 z. -/
def route1036 : Chain :=
  ⟨⟨65801843142418, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65801843142418 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 6973246 (mod 8388608): B = 65807807442706 (mod 79164837199872), clock 43, endpoint 704330453153 + 847288609443 z. -/
def route1037 : Chain :=
  ⟨⟨65807807442706, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65807807442706 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 6973438 (mod 8388608): B = 65809619382034 (mod 79164837199872), clock 43, endpoint 2113049538155 + 2541865828329 z. -/
def route1038 : Chain :=
  ⟨⟨65809619382034, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65809619382034 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 6973705 (mod 8388608): B = 65812139110162 (mod 79164837199872), clock 43, endpoint 78264090479 + 94143178827 z. -/
def route1039 : Chain :=
  ⟨⟨65812139110162, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65812139110162 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 6974450 (mod 8388608): B = 65819169812242 (mod 79164837199872), clock 43, endpoint 234817354262 + 282429536481 z. -/
def route1040 : Chain :=
  ⟨⟨65819169812242, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65819169812242 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 6974879 (mod 8388608): B = 65823218364178 (mod 79164837199872), clock 43, endpoint 26092421993 + 31381059609 z. -/
def route1041 : Chain :=
  ⟨⟨65823218364178, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65823218364178 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 6975083 (mod 8388608): B = 65825143549714 (mod 79164837199872), clock 43, endpoint 26093185139 + 31381059609 z. -/
def route1042 : Chain :=
  ⟨⟨65825143549714, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65825143549714 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 6975108 (mod 8388608): B = 65825379479314 (mod 79164837199872), clock 43, endpoint 2113555571561 + 2541865828329 z. -/
def route1043 : Chain :=
  ⟨⟨65825379479314, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65825379479314 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 6975360 (mod 8388608): B = 65827757649682 (mod 79164837199872), clock 43, endpoint 26094221372 + 31381059609 z. -/
def route1044 : Chain :=
  ⟨⟨65827757649682, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65827757649682 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 6975471 (mod 8388608): B = 65828805177106 (mod 79164837199872), clock 43, endpoint 26094636614 + 31381059609 z. -/
def route1045 : Chain :=
  ⟨⟨65828805177106, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65828805177106 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 6976068 (mod 8388608): B = 65834439175954 (mod 79164837199872), clock 43, endpoint 78290609816 + 94143178827 z. -/
def route1046 : Chain :=
  ⟨⟨65834439175954, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65834439175954 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 6976301 (mod 8388608): B = 65836638039826 (mod 79164837199872), clock 43, endpoint 8699247191 + 10460353203 z. -/
def route1047 : Chain :=
  ⟨⟨65836638039826, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65836638039826 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 6976640 (mod 8388608): B = 65839837245202 (mod 79164837199872), clock 43, endpoint 2114019789041 + 2541865828329 z. -/
def route1048 : Chain :=
  ⟨⟨65839837245202, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65839837245202 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 6976652 (mod 8388608): B = 65839950491410 (mod 79164837199872), clock 43, endpoint 234891491690 + 282429536481 z. -/
def route1049 : Chain :=
  ⟨⟨65839950491410, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65839950491410 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 6976955 (mod 8388608): B = 65842809958162 (mod 79164837199872), clock 43, endpoint 234901693163 + 282429536481 z. -/
def route1050 : Chain :=
  ⟨⟨65842809958162, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65842809958162 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 6977006 (mod 8388608): B = 65843291254546 (mod 79164837199872), clock 43, endpoint 704710230725 + 847288609443 z. -/
def route1051 : Chain :=
  ⟨⟨65843291254546, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65843291254546 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 6977217 (mod 8388608): B = 65845282500370 (mod 79164837199872), clock 43, endpoint 78303504746 + 94143178827 z. -/
def route1052 : Chain :=
  ⟨⟨65845282500370, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65845282500370 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 6977247 (mod 8388608): B = 65845565615890 (mod 79164837199872), clock 43, endpoint 26101280477 + 31381059609 z. -/
def route1053 : Chain :=
  ⟨⟨65845565615890, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65845565615890 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 6977762 (mod 8388608): B = 65850425765650 (mod 79164837199872), clock 43, endpoint 8701069016 + 10460353203 z. -/
def route1054 : Chain :=
  ⟨⟨65850425765650, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65850425765650 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 6977809 (mod 8388608): B = 65850869313298 (mod 79164837199872), clock 43, endpoint 78310148609 + 94143178827 z. -/
def route1055 : Chain :=
  ⟨⟨65850869313298, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65850869313298 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 6977833 (mod 8388608): B = 65851095805714 (mod 79164837199872), clock 43, endpoint 26103472652 + 31381059609 z. -/
def route1056 : Chain :=
  ⟨⟨65851095805714, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65851095805714 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 6978126 (mod 8388608): B = 65853860900626 (mod 79164837199872), clock 43, endpoint 78313706219 + 94143178827 z. -/
def route1057 : Chain :=
  ⟨⟨65853860900626, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65853860900626 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 6978276 (mod 8388608): B = 65855276478226 (mod 79164837199872), clock 43, endpoint 2114515519976 + 2541865828329 z. -/
def route1058 : Chain :=
  ⟨⟨65855276478226, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65855276478226 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 6978279 (mod 8388608): B = 65855304789778 (mod 79164837199872), clock 43, endpoint 234946269893 + 282429536481 z. -/
def route1059 : Chain :=
  ⟨⟨65855304789778, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65855304789778 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 6978393 (mod 8388608): B = 65856380628754 (mod 79164837199872), clock 43, endpoint 26105567564 + 31381059609 z. -/
def route1060 : Chain :=
  ⟨⟨65856380628754, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65856380628754 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 6978990 (mod 8388608): B = 65862014627602 (mod 79164837199872), clock 43, endpoint 704910623996 + 847288609443 z. -/
def route1061 : Chain :=
  ⟨⟨65862014627602, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65862014627602 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 6979017 (mod 8388608): B = 65862269431570 (mod 79164837199872), clock 43, endpoint 26107901894 + 31381059609 z. -/
def route1062 : Chain :=
  ⟨⟨65862269431570, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65862269431570 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 6979054 (mod 8388608): B = 65862618607378 (mod 79164837199872), clock 43, endpoint 234972362765 + 282429536481 z. -/
def route1063 : Chain :=
  ⟨⟨65862618607378, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65862618607378 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 6979217 (mod 8388608): B = 65864156868370 (mod 79164837199872), clock 43, endpoint 234977850686 + 282429536481 z. -/
def route1064 : Chain :=
  ⟨⟨65864156868370, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65864156868370 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 6979272 (mod 8388608): B = 65864675913490 (mod 79164837199872), clock 43, endpoint 78326567480 + 94143178827 z. -/
def route1065 : Chain :=
  ⟨⟨65864675913490, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65864675913490 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 6979307 (mod 8388608): B = 65865006214930 (mod 79164837199872), clock 43, endpoint 78326960276 + 94143178827 z. -/
def route1066 : Chain :=
  ⟨⟨65865006214930, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65865006214930 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 6979410 (mod 8388608): B = 65865978244882 (mod 79164837199872), clock 43, endpoint 78328116218 + 94143178827 z. -/
def route1067 : Chain :=
  ⟨⟨65865978244882, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65865978244882 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 6979480 (mod 8388608): B = 65866638847762 (mod 79164837199872), clock 43, endpoint 78328901810 + 94143178827 z. -/
def route1068 : Chain :=
  ⟨⟨65866638847762, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65866638847762 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 6979826 (mod 8388608): B = 65869904113426 (mod 79164837199872), clock 43, endpoint 704995063904 + 847288609443 z. -/
def route1069 : Chain :=
  ⟨⟨65869904113426, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65869904113426 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 6979886 (mod 8388608): B = 65870470344466 (mod 79164837199872), clock 43, endpoint 26111152748 + 31381059609 z. -/
def route1070 : Chain :=
  ⟨⟨65870470344466, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65870470344466 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 6979976 (mod 8388608): B = 65871319691026 (mod 79164837199872), clock 43, endpoint 705010214603 + 847288609443 z. -/
def route1071 : Chain :=
  ⟨⟨65871319691026, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65871319691026 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 6980002 (mod 8388608): B = 65871565057810 (mod 79164837199872), clock 43, endpoint 78334760081 + 94143178827 z. -/
def route1072 : Chain :=
  ⟨⟨65871565057810, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65871565057810 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 6980297 (mod 8388608): B = 65874349027090 (mod 79164837199872), clock 43, endpoint 235014212369 + 282429536481 z. -/
def route1073 : Chain :=
  ⟨⟨65874349027090, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65874349027090 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 6980491 (mod 8388608): B = 65876179840786 (mod 79164837199872), clock 43, endpoint 78340248002 + 94143178827 z. -/
def route1074 : Chain :=
  ⟨⟨65876179840786, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65876179840786 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 6980583 (mod 8388608): B = 65877048061714 (mod 79164837199872), clock 43, endpoint 26113760165 + 31381059609 z. -/
def route1075 : Chain :=
  ⟨⟨65877048061714, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65877048061714 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 6980795 (mod 8388608): B = 65879048744722 (mod 79164837199872), clock 43, endpoint 235030979144 + 282429536481 z. -/
def route1076 : Chain :=
  ⟨⟨65879048744722, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65879048744722 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 6981070 (mod 8388608): B = 65881643970322 (mod 79164837199872), clock 43, endpoint 26115581990 + 31381059609 z. -/
def route1077 : Chain :=
  ⟨⟨65881643970322, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65881643970322 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 6981363 (mod 8388608): B = 65884409065234 (mod 79164837199872), clock 43, endpoint 78350034233 + 94143178827 z. -/
def route1078 : Chain :=
  ⟨⟨65884409065234, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65884409065234 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 6981380 (mod 8388608): B = 65884569497362 (mod 79164837199872), clock 43, endpoint 705152025164 + 847288609443 z. -/
def route1079 : Chain :=
  ⟨⟨65884569497362, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65884569497362 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 6981592 (mod 8388608): B = 65886570180370 (mod 79164837199872), clock 43, endpoint 26117534747 + 31381059609 z. -/
def route1080 : Chain :=
  ⟨⟨65886570180370, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65886570180370 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 6981602 (mod 8388608): B = 65886664552210 (mod 79164837199872), clock 43, endpoint 705174448205 + 847288609443 z. -/
def route1081 : Chain :=
  ⟨⟨65886664552210, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65886664552210 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 6981619 (mod 8388608): B = 65886824984338 (mod 79164837199872), clock 43, endpoint 235058721761 + 282429536481 z. -/
def route1082 : Chain :=
  ⟨⟨65886824984338, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65886824984338 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 6981874 (mod 8388608): B = 65889231466258 (mod 79164837199872), clock 43, endpoint 235067307158 + 282429536481 z. -/
def route1083 : Chain :=
  ⟨⟨65889231466258, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65889231466258 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 6982372 (mod 8388608): B = 65893931183890 (mod 79164837199872), clock 43, endpoint 2115756665399 + 2541865828329 z. -/
def route1084 : Chain :=
  ⟨⟨65893931183890, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65893931183890 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 6982569 (mod 8388608): B = 65895790309138 (mod 79164837199872), clock 43, endpoint 26121189620 + 31381059609 z. -/
def route1085 : Chain :=
  ⟨⟨65895790309138, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65895790309138 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 6982900 (mod 8388608): B = 65898914017042 (mod 79164837199872), clock 43, endpoint 705305552267 + 847288609443 z. -/
def route1086 : Chain :=
  ⟨⟨65898914017042, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65898914017042 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 6983092 (mod 8388608): B = 65900725956370 (mod 79164837199872), clock 43, endpoint 235108315055 + 282429536481 z. -/
def route1087 : Chain :=
  ⟨⟨65900725956370, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65900725956370 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 6983638 (mod 8388608): B = 65905878658834 (mod 79164837199872), clock 43, endpoint 235126697906 + 282429536481 z. -/
def route1088 : Chain :=
  ⟨⟨65905878658834, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65905878658834 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 6983831 (mod 8388608): B = 65907700035346 (mod 79164837199872), clock 43, endpoint 78377731958 + 94143178827 z. -/
def route1089 : Chain :=
  ⟨⟨65907700035346, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65907700035346 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 6983833 (mod 8388608): B = 65907718909714 (mod 79164837199872), clock 43, endpoint 78377754404 + 94143178827 z. -/
def route1090 : Chain :=
  ⟨⟨65907718909714, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65907718909714 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 6984210 (mod 8388608): B = 65911276728082 (mod 79164837199872), clock 43, endpoint 235145956130 + 282429536481 z. -/
def route1091 : Chain :=
  ⟨⟨65911276728082, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65911276728082 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 6984320 (mod 8388608): B = 65912314818322 (mod 79164837199872), clock 43, endpoint 78383219879 + 94143178827 z. -/
def route1092 : Chain :=
  ⟨⟨65912314818322, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65912314818322 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 6984734 (mod 8388608): B = 65916221812498 (mod 79164837199872), clock 43, endpoint 705490794839 + 847288609443 z. -/
def route1093 : Chain :=
  ⟨⟨65916221812498, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65916221812498 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 6984829 (mod 8388608): B = 65917118344978 (mod 79164837199872), clock 43, endpoint 26129644085 + 31381059609 z. -/
def route1094 : Chain :=
  ⟨⟨65917118344978, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65917118344978 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 6984945 (mod 8388608): B = 65918213058322 (mod 79164837199872), clock 43, endpoint 78390234092 + 94143178827 z. -/
def route1095 : Chain :=
  ⟨⟨65918213058322, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65918213058322 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 6985319 (mod 8388608): B = 65921742565138 (mod 79164837199872), clock 43, endpoint 26131477133 + 31381059609 z. -/
def route1096 : Chain :=
  ⟨⟨65921742565138, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65921742565138 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 6986013 (mod 8388608): B = 65928291970834 (mod 79164837199872), clock 43, endpoint 26134073327 + 31381059609 z. -/
def route1097 : Chain :=
  ⟨⟨65928291970834, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65928291970834 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 6986718 (mod 8388608): B = 65934945185554 (mod 79164837199872), clock 43, endpoint 705691188110 + 847288609443 z. -/
def route1098 : Chain :=
  ⟨⟨65934945185554, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65934945185554 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 6986721 (mod 8388608): B = 65934973497106 (mod 79164837199872), clock 43, endpoint 2117074473371 + 2541865828329 z. -/
def route1099 : Chain :=
  ⟨⟨65934973497106, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65934973497106 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 6987697 (mod 8388608): B = 65944184188690 (mod 79164837199872), clock 43, endpoint 78421119077 + 94143178827 z. -/
def route1100 : Chain :=
  ⟨⟨65944184188690, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65944184188690 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 6987990 (mod 8388608): B = 65946949283602 (mod 79164837199872), clock 43, endpoint 235273222019 + 282429536481 z. -/
def route1101 : Chain :=
  ⟨⟨65946949283602, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65946949283602 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 6988094 (mod 8388608): B = 65947930750738 (mod 79164837199872), clock 43, endpoint 235276723514 + 282429536481 z. -/
def route1102 : Chain :=
  ⟨⟨65947930750738, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65947930750738 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 6988322 (mod 8388608): B = 65950082428690 (mod 79164837199872), clock 43, endpoint 78428133290 + 94143178827 z. -/
def route1103 : Chain :=
  ⟨⟨65950082428690, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65950082428690 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 6988662 (mod 8388608): B = 65953291071250 (mod 79164837199872), clock 43, endpoint 235295847065 + 282429536481 z. -/
def route1104 : Chain :=
  ⟨⟨65953291071250, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65953291071250 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 6989366 (mod 8388608): B = 65959934848786 (mod 79164837199872), clock 43, endpoint 78439849832 + 94143178827 z. -/
def route1105 : Chain :=
  ⟨⟨65959934848786, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65959934848786 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 6989763 (mod 8388608): B = 65963681410834 (mod 79164837199872), clock 43, endpoint 705998747339 + 847288609443 z. -/
def route1106 : Chain :=
  ⟨⟨65963681410834, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65963681410834 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 6990063 (mod 8388608): B = 65966512566034 (mod 79164837199872), clock 43, endpoint 78447672083 + 94143178827 z. -/
def route1107 : Chain :=
  ⟨⟨65966512566034, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65966512566034 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 6990113 (mod 8388608): B = 65966984425234 (mod 79164837199872), clock 43, endpoint 235344699659 + 282429536481 z. -/
def route1108 : Chain :=
  ⟨⟨65966984425234, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65966984425234 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 6990122 (mod 8388608): B = 65967069359890 (mod 79164837199872), clock 43, endpoint 26149444742 + 31381059609 z. -/
def route1109 : Chain :=
  ⟨⟨65967069359890, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65967069359890 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 6990810 (mod 8388608): B = 65973562142482 (mod 79164837199872), clock 43, endpoint 235368166412 + 282429536481 z. -/
def route1110 : Chain :=
  ⟨⟨65973562142482, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65973562142482 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 6990825 (mod 8388608): B = 65973703700242 (mod 79164837199872), clock 43, endpoint 26152074605 + 31381059609 z. -/
def route1111 : Chain :=
  ⟨⟨65973703700242, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65973703700242 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 6990950 (mod 8388608): B = 65974883348242 (mod 79164837199872), clock 43, endpoint 235372879964 + 282429536481 z. -/
def route1112 : Chain :=
  ⟨⟨65974883348242, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65974883348242 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 6991026 (mod 8388608): B = 65975600574226 (mod 79164837199872), clock 43, endpoint 26152826528 + 31381059609 z. -/
def route1113 : Chain :=
  ⟨⟨65975600574226, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65975600574226 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 6991274 (mod 8388608): B = 65977940995858 (mod 79164837199872), clock 43, endpoint 26153754275 + 31381059609 z. -/
def route1114 : Chain :=
  ⟨⟨65977940995858, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65977940995858 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 6991406 (mod 8388608): B = 65979186704146 (mod 79164837199872), clock 43, endpoint 706164698018 + 847288609443 z. -/
def route1115 : Chain :=
  ⟨⟨65979186704146, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65979186704146 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 6992201 (mod 8388608): B = 65986689265426 (mod 79164837199872), clock 43, endpoint 2118734990201 + 2541865828329 z. -/
def route1116 : Chain :=
  ⟨⟨65986689265426, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65986689265426 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 6992592 (mod 8388608): B = 65990379204370 (mod 79164837199872), clock 43, endpoint 26158684799 + 31381059609 z. -/
def route1117 : Chain :=
  ⟨⟨65990379204370, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65990379204370 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 6992955 (mod 8388608): B = 65993804902162 (mod 79164837199872), clock 43, endpoint 78480128252 + 94143178827 z. -/
def route1118 : Chain :=
  ⟨⟨65993804902162, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65993804902162 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 6993003 (mod 8388608): B = 65994257886994 (mod 79164837199872), clock 43, endpoint 235442000828 + 282429536481 z. -/
def route1119 : Chain :=
  ⟨⟨65994257886994, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65994257886994 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 6993036 (mod 8388608): B = 65994569314066 (mod 79164837199872), clock 43, endpoint 2118988006904 + 2541865828329 z. -/
def route1120 : Chain :=
  ⟨⟨65994569314066, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65994569314066 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 6993072 (mod 8388608): B = 65994909052690 (mod 79164837199872), clock 43, endpoint 235444323935 + 282429536481 z. -/
def route1121 : Chain :=
  ⟨⟨65994909052690, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65994909052690 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 6993264 (mod 8388608): B = 65996720992018 (mod 79164837199872), clock 43, endpoint 2119057094099 + 2541865828329 z. -/
def route1122 : Chain :=
  ⟨⟨65996720992018, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65996720992018 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 6993265 (mod 8388608): B = 65996730429202 (mod 79164837199872), clock 43, endpoint 78483607301 + 94143178827 z. -/
def route1123 : Chain :=
  ⟨⟨65996730429202, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65996730429202 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 6993267 (mod 8388608): B = 65996749303570 (mod 79164837199872), clock 43, endpoint 78483629747 + 94143178827 z. -/
def route1124 : Chain :=
  ⟨⟨65996749303570, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65996749303570 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 6993280 (mod 8388608): B = 65996871986962 (mod 79164837199872), clock 43, endpoint 2119061942327 + 2541865828329 z. -/
def route1125 : Chain :=
  ⟨⟨65996871986962, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65996871986962 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 6993444 (mod 8388608): B = 65998419685138 (mod 79164837199872), clock 43, endpoint 706370545541 + 847288609443 z. -/
def route1126 : Chain :=
  ⟨⟨65998419685138, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65998419685138 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 6993596 (mod 8388608): B = 65999854137106 (mod 79164837199872), clock 43, endpoint 706385898251 + 847288609443 z. -/
def route1127 : Chain :=
  ⟨⟨65999854137106, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65999854137106 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 6993640 (mod 8388608): B = 66000269373202 (mod 79164837199872), clock 43, endpoint 235463447486 + 282429536481 z. -/
def route1128 : Chain :=
  ⟨⟨66000269373202, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66000269373202 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 6994273 (mod 8388608): B = 66006243110674 (mod 79164837199872), clock 43, endpoint 706454278418 + 847288609443 z. -/
def route1129 : Chain :=
  ⟨⟨66006243110674, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66006243110674 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 6994795 (mod 8388608): B = 66011169320722 (mod 79164837199872), clock 43, endpoint 706507002857 + 847288609443 z. -/
def route1130 : Chain :=
  ⟨⟨66011169320722, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66011169320722 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 6994963 (mod 8388608): B = 66012754767634 (mod 79164837199872), clock 43, endpoint 235507990547 + 282429536481 z. -/
def route1131 : Chain :=
  ⟨⟨66012754767634, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66012754767634 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 6994971 (mod 8388608): B = 66012830265106 (mod 79164837199872), clock 43, endpoint 78502753298 + 94143178827 z. -/
def route1132 : Chain :=
  ⟨⟨66012830265106, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66012830265106 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 6995858 (mod 8388608): B = 66021201047314 (mod 79164837199872), clock 43, endpoint 2119843112483 + 2541865828329 z. -/
def route1133 : Chain :=
  ⟨⟨66021201047314, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66021201047314 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 6995980 (mod 8388608): B = 66022352383762 (mod 79164837199872), clock 43, endpoint 78514077044 + 94143178827 z. -/
def route1134 : Chain :=
  ⟨⟨66022352383762, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66022352383762 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 6996379 (mod 8388608): B = 66026117820178 (mod 79164837199872), clock 43, endpoint 235555664753 + 282429536481 z. -/
def route1135 : Chain :=
  ⟨⟨66026117820178, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66026117820178 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 6996417 (mod 8388608): B = 66026476433170 (mod 79164837199872), clock 43, endpoint 235556944145 + 282429536481 z. -/
def route1136 : Chain :=
  ⟨⟨66026476433170, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66026476433170 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 6996472 (mod 8388608): B = 66026995478290 (mod 79164837199872), clock 43, endpoint 235558795898 + 282429536481 z. -/
def route1137 : Chain :=
  ⟨⟨66026995478290, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66026995478290 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 6997006 (mod 8388608): B = 66032034934546 (mod 79164837199872), clock 43, endpoint 235576774730 + 282429536481 z. -/
def route1138 : Chain :=
  ⟨⟨66032034934546, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66032034934546 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 6997223 (mod 8388608): B = 66034082803474 (mod 79164837199872), clock 43, endpoint 26176008971 + 31381059609 z. -/
def route1139 : Chain :=
  ⟨⟨66034082803474, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66034082803474 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 6997327 (mod 8388608): B = 66035064270610 (mod 79164837199872), clock 43, endpoint 8725466009 + 10460353203 z. -/
def route1140 : Chain :=
  ⟨⟨66035064270610, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66035064270610 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 6997788 (mod 8388608): B = 66039414812434 (mod 79164837199872), clock 43, endpoint 706809309842 + 847288609443 z. -/
def route1141 : Chain :=
  ⟨⟨66039414812434, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66039414812434 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 6997815 (mod 8388608): B = 66039669616402 (mod 79164837199872), clock 43, endpoint 26178223592 + 31381059609 z. -/
def route1142 : Chain :=
  ⟨⟨66039669616402, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66039669616402 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 6997853 (mod 8388608): B = 66040028229394 (mod 79164837199872), clock 43, endpoint 235605291716 + 282429536481 z. -/
def route1143 : Chain :=
  ⟨⟨66040028229394, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66040028229394 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 6998305 (mod 8388608): B = 66044293836562 (mod 79164837199872), clock 43, endpoint 235620509753 + 282429536481 z. -/
def route1144 : Chain :=
  ⟨⟨66044293836562, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66044293836562 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 6998627 (mod 8388608): B = 66047332609810 (mod 79164837199872), clock 43, endpoint 78543783641 + 94143178827 z. -/
def route1145 : Chain :=
  ⟨⟨66047332609810, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66047332609810 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 6998754 (mod 8388608): B = 66048531132178 (mod 79164837199872), clock 43, endpoint 26181736310 + 31381059609 z. -/
def route1146 : Chain :=
  ⟨⟨66048531132178, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66048531132178 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 6999133 (mod 8388608): B = 66052107824914 (mod 79164837199872), clock 43, endpoint 235648387046 + 282429536481 z. -/
def route1147 : Chain :=
  ⟨⟨66052107824914, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66052107824914 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 6999291 (mod 8388608): B = 66053598899986 (mod 79164837199872), clock 43, endpoint 235653706622 + 282429536481 z. -/
def route1148 : Chain :=
  ⟨⟨66053598899986, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66053598899986 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 6999318 (mod 8388608): B = 66053853703954 (mod 79164837199872), clock 43, endpoint 235654615664 + 282429536481 z. -/
def route1149 : Chain :=
  ⟨⟨66053853703954, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66053853703954 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 6999652 (mod 8388608): B = 66057005723410 (mod 79164837199872), clock 43, endpoint 235665860852 + 282429536481 z. -/
def route1150 : Chain :=
  ⟨⟨66057005723410, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66057005723410 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 6999703 (mod 8388608): B = 66057487019794 (mod 79164837199872), clock 43, endpoint 707002733792 + 847288609443 z. -/
def route1151 : Chain :=
  ⟨⟨66057487019794, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66057487019794 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 6999790 (mod 8388608): B = 66058308054802 (mod 79164837199872), clock 43, endpoint 235670507066 + 282429536481 z. -/
def route1152 : Chain :=
  ⟨⟨66058308054802, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66058308054802 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 6999954 (mod 8388608): B = 66059855752978 (mod 79164837199872), clock 43, endpoint 78558676220 + 94143178827 z. -/
def route1153 : Chain :=
  ⟨⟨66059855752978, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66059855752978 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 7000150 (mod 8388608): B = 66061705441042 (mod 79164837199872), clock 43, endpoint 235682627627 + 282429536481 z. -/
def route1154 : Chain :=
  ⟨⟨66061705441042, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66061705441042 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 7000221 (mod 8388608): B = 66062375481106 (mod 79164837199872), clock 43, endpoint 26187224231 + 31381059609 z. -/
def route1155 : Chain :=
  ⟨⟨66062375481106, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66062375481106 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 7000278 (mod 8388608): B = 66062913400594 (mod 79164837199872), clock 43, endpoint 235686937160 + 282429536481 z. -/
def route1156 : Chain :=
  ⟨⟨66062913400594, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66062913400594 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 7000459 (mod 8388608): B = 66064621530898 (mod 79164837199872), clock 43, endpoint 8729371523 + 10460353203 z. -/
def route1157 : Chain :=
  ⟨⟨66064621530898, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66064621530898 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 7000800 (mod 8388608): B = 66067839610642 (mod 79164837199872), clock 43, endpoint 235704511973 + 282429536481 z. -/
def route1158 : Chain :=
  ⟨⟨66067839610642, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66067839610642 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 7001020 (mod 8388608): B = 66069915791122 (mod 79164837199872), clock 43, endpoint 235711918982 + 282429536481 z. -/
def route1159 : Chain :=
  ⟨⟨66069915791122, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66069915791122 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 7001089 (mod 8388608): B = 66070566956818 (mod 79164837199872), clock 43, endpoint 8730157115 + 10460353203 z. -/
def route1160 : Chain :=
  ⟨⟨66070566956818, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66070566956818 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 7001949 (mod 8388608): B = 66078682935058 (mod 79164837199872), clock 43, endpoint 235743196763 + 282429536481 z. -/
def route1161 : Chain :=
  ⟨⟨66078682935058, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66078682935058 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 7003019 (mod 8388608): B = 66088780721938 (mod 79164837199872), clock 43, endpoint 78593073923 + 94143178827 z. -/
def route1162 : Chain :=
  ⟨⟨66088780721938, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66088780721938 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 7003570 (mod 8388608): B = 66093980610322 (mod 79164837199872), clock 43, endpoint 78599257652 + 94143178827 z. -/
def route1163 : Chain :=
  ⟨⟨66093980610322, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66093980610322 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 7003707 (mod 8388608): B = 66095273504530 (mod 79164837199872), clock 43, endpoint 707407156505 + 847288609443 z. -/
def route1164 : Chain :=
  ⟨⟨66095273504530, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66095273504530 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 7003880 (mod 8388608): B = 66096906137362 (mod 79164837199872), clock 43, endpoint 707424630311 + 847288609443 z. -/
def route1165 : Chain :=
  ⟨⟨66096906137362, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66096906137362 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 7003952 (mod 8388608): B = 66097585614610 (mod 79164837199872), clock 43, endpoint 78603544739 + 94143178827 z. -/
def route1166 : Chain :=
  ⟨⟨66097585614610, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66097585614610 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 7004359 (mod 8388608): B = 66101426548498 (mod 79164837199872), clock 43, endpoint 26202704132 + 31381059609 z. -/
def route1167 : Chain :=
  ⟨⟨66101426548498, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66101426548498 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 7005291 (mod 8388608): B = 66110222003986 (mod 79164837199872), clock 43, endpoint 235855715969 + 282429536481 z. -/
def route1168 : Chain :=
  ⟨⟨66110222003986, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66110222003986 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 7005346 (mod 8388608): B = 66110741049106 (mod 79164837199872), clock 43, endpoint 707572703162 + 847288609443 z. -/
def route1169 : Chain :=
  ⟨⟨66110741049106, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66110741049106 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 7005428 (mod 8388608): B = 66111514898194 (mod 79164837199872), clock 43, endpoint 707580985544 + 847288609443 z. -/
def route1170 : Chain :=
  ⟨⟨66111514898194, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66111514898194 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 7005473 (mod 8388608): B = 66111939571474 (mod 79164837199872), clock 43, endpoint 26206871510 + 31381059609 z. -/
def route1171 : Chain :=
  ⟨⟨66111939571474, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66111939571474 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 7005623 (mod 8388608): B = 66113355149074 (mod 79164837199872), clock 43, endpoint 78622297940 + 94143178827 z. -/
def route1172 : Chain :=
  ⟨⟨66113355149074, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66113355149074 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 7006259 (mod 8388608): B = 66119357198098 (mod 79164837199872), clock 43, endpoint 707664920429 + 847288609443 z. -/
def route1173 : Chain :=
  ⟨⟨66119357198098, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66119357198098 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 7006336 (mod 8388608): B = 66120083861266 (mod 79164837199872), clock 43, endpoint 235890899264 + 282429536481 z. -/
def route1174 : Chain :=
  ⟨⟨66120083861266, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66120083861266 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 7006528 (mod 8388608): B = 66121895800594 (mod 79164837199872), clock 43, endpoint 78632454521 + 94143178827 z. -/
def route1175 : Chain :=
  ⟨⟨66121895800594, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66121895800594 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 7006928 (mod 8388608): B = 66125670674194 (mod 79164837199872), clock 43, endpoint 235910830853 + 282429536481 z. -/
def route1176 : Chain :=
  ⟨⟨66125670674194, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66125670674194 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 7007120 (mod 8388608): B = 66127482613522 (mod 79164837199872), clock 43, endpoint 78639098384 + 94143178827 z. -/
def route1177 : Chain :=
  ⟨⟨66127482613522, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66127482613522 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 7007122 (mod 8388608): B = 66127501487890 (mod 79164837199872), clock 43, endpoint 78639120830 + 94143178827 z. -/
def route1178 : Chain :=
  ⟨⟨66127501487890, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66127501487890 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 7007190 (mod 8388608): B = 66128143216402 (mod 79164837199872), clock 43, endpoint 78639883976 + 94143178827 z. -/
def route1179 : Chain :=
  ⟨⟨66128143216402, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66128143216402 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 7007631 (mod 8388608): B = 66132305014546 (mod 79164837199872), clock 43, endpoint 26214944402 + 31381059609 z. -/
def route1180 : Chain :=
  ⟨⟨66132305014546, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66132305014546 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 7008164 (mod 8388608): B = 66137335033618 (mod 79164837199872), clock 43, endpoint 78650814926 + 94143178827 z. -/
def route1181 : Chain :=
  ⟨⟨66137335033618, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66137335033618 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 7008324 (mod 8388608): B = 66138844983058 (mod 79164837199872), clock 43, endpoint 707873495078 + 847288609443 z. -/
def route1182 : Chain :=
  ⟨⟨66138844983058, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66138844983058 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 7008385 (mod 8388608): B = 66139420651282 (mod 79164837199872), clock 43, endpoint 78653295155 + 94143178827 z. -/
def route1183 : Chain :=
  ⟨⟨66139420651282, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66139420651282 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 7008958 (mod 8388608): B = 66144828157714 (mod 79164837199872), clock 43, endpoint 26219908595 + 31381059609 z. -/
def route1184 : Chain :=
  ⟨⟨66144828157714, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66144828157714 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 7009264 (mod 8388608): B = 66147715936018 (mod 79164837199872), clock 43, endpoint 707968439471 + 847288609443 z. -/
def route1185 : Chain :=
  ⟨⟨66147715936018, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66147715936018 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 7009438 (mod 8388608): B = 66149358006034 (mod 79164837199872), clock 43, endpoint 707986014284 + 847288609443 z. -/
def route1186 : Chain :=
  ⟨⟨66149358006034, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66149358006034 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 7009799 (mod 8388608): B = 66152764829458 (mod 79164837199872), clock 43, endpoint 708022476974 + 847288609443 z. -/
def route1187 : Chain :=
  ⟨⟨66152764829458, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66152764829458 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 7009970 (mod 8388608): B = 66154378587922 (mod 79164837199872), clock 43, endpoint 26223694400 + 31381059609 z. -/
def route1188 : Chain :=
  ⟨⟨66154378587922, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66154378587922 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 7010010 (mod 8388608): B = 66154756075282 (mod 79164837199872), clock 43, endpoint 78671532107 + 94143178827 z. -/
def route1189 : Chain :=
  ⟨⟨66154756075282, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66154756075282 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 7011054 (mod 8388608): B = 66164608495378 (mod 79164837199872), clock 43, endpoint 78683248649 + 94143178827 z. -/
def route1190 : Chain :=
  ⟨⟨66164608495378, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66164608495378 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 7011355 (mod 8388608): B = 66167449087762 (mod 79164837199872), clock 43, endpoint 26228875565 + 31381059609 z. -/
def route1191 : Chain :=
  ⟨⟨66167449087762, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66167449087762 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 7011556 (mod 8388608): B = 66169345961746 (mod 79164837199872), clock 43, endpoint 2124599826548 + 2541865828329 z. -/
def route1192 : Chain :=
  ⟨⟨66169345961746, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66169345961746 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 7012030 (mod 8388608): B = 66173819186962 (mod 79164837199872), clock 43, endpoint 78694202045 + 94143178827 z. -/
def route1193 : Chain :=
  ⟨⟨66173819186962, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66173819186962 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 7012307 (mod 8388608): B = 66176433286930 (mod 79164837199872), clock 43, endpoint 78697310744 + 94143178827 z. -/
def route1194 : Chain :=
  ⟨⟨66176433286930, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66176433286930 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 7012504 (mod 8388608): B = 66178292412178 (mod 79164837199872), clock 43, endpoint 26233173875 + 31381059609 z. -/
def route1195 : Chain :=
  ⟨⟨66178292412178, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66178292412178 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 7013180 (mod 8388608): B = 66184671948562 (mod 79164837199872), clock 43, endpoint 2125091921312 + 2541865828329 z. -/
def route1196 : Chain :=
  ⟨⟨66184671948562, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66184671948562 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 7013316 (mod 8388608): B = 66185955405586 (mod 79164837199872), clock 43, endpoint 78708634490 + 94143178827 z. -/
def route1197 : Chain :=
  ⟨⟨66185955405586, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66185955405586 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 7013436 (mod 8388608): B = 66187087867666 (mod 79164837199872), clock 43, endpoint 236129943656 + 282429536481 z. -/
def route1198 : Chain :=
  ⟨⟨66187087867666, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66187087867666 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 7013507 (mod 8388608): B = 66187757907730 (mod 79164837199872), clock 43, endpoint 236132334101 + 282429536481 z. -/
def route1199 : Chain :=
  ⟨⟨66187757907730, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66187757907730 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 7013599 (mod 8388608): B = 66188626128658 (mod 79164837199872), clock 43, endpoint 78711810527 + 94143178827 z. -/
def route1200 : Chain :=
  ⟨⟨66188626128658, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66188626128658 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 7014562 (mod 8388608): B = 66197714136850 (mod 79164837199872), clock 43, endpoint 236167854077 + 282429536481 z. -/
def route1201 : Chain :=
  ⟨⟨66197714136850, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66197714136850 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 7014684 (mod 8388608): B = 66198865473298 (mod 79164837199872), clock 43, endpoint 708515884799 + 847288609443 z. -/
def route1202 : Chain :=
  ⟨⟨66198865473298, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66198865473298 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 7014851 (mod 8388608): B = 66200441483026 (mod 79164837199872), clock 43, endpoint 2125598257739 + 2541865828329 z. -/
def route1203 : Chain :=
  ⟨⟨66200441483026, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66200441483026 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 7014945 (mod 8388608): B = 66201328578322 (mod 79164837199872), clock 43, endpoint 236180749007 + 282429536481 z. -/
def route1204 : Chain :=
  ⟨⟨66201328578322, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66201328578322 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 7014953 (mod 8388608): B = 66201404075794 (mod 79164837199872), clock 43, endpoint 78727006118 + 94143178827 z. -/
def route1205 : Chain :=
  ⟨⟨66201404075794, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66201404075794 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 7015036 (mod 8388608): B = 66202187362066 (mod 79164837199872), clock 43, endpoint 708551438444 + 847288609443 z. -/
def route1206 : Chain :=
  ⟨⟨66202187362066, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66202187362066 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 7015582 (mod 8388608): B = 66207340064530 (mod 79164837199872), clock 43, endpoint 2125819760987 + 2541865828329 z. -/
def route1207 : Chain :=
  ⟨⟨66207340064530, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66207340064530 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 7015699 (mod 8388608): B = 66208444215058 (mod 79164837199872), clock 43, endpoint 236206134848 + 282429536481 z. -/
def route1208 : Chain :=
  ⟨⟨66208444215058, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66208444215058 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 7016015 (mod 8388608): B = 66211426365202 (mod 79164837199872), clock 43, endpoint 236216774009 + 282429536481 z. -/
def route1209 : Chain :=
  ⟨⟨66211426365202, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66211426365202 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 7016064 (mod 8388608): B = 66211888787218 (mod 79164837199872), clock 43, endpoint 708655271249 + 847288609443 z. -/
def route1210 : Chain :=
  ⟨⟨66211888787218, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66211888787218 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 7016161 (mod 8388608): B = 66212804194066 (mod 79164837199872), clock 43, endpoint 26246854397 + 31381059609 z. -/
def route1211 : Chain :=
  ⟨⟨66212804194066, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66212804194066 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 7016257 (mod 8388608): B = 66213710163730 (mod 79164837199872), clock 43, endpoint 236224921718 + 282429536481 z. -/
def route1212 : Chain :=
  ⟨⟨66213710163730, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66213710163730 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 7016362 (mod 8388608): B = 66214701068050 (mod 79164837199872), clock 43, endpoint 236228456882 + 282429536481 z. -/
def route1213 : Chain :=
  ⟨⟨66214701068050, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66214701068050 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 7016534 (mod 8388608): B = 66216324263698 (mod 79164837199872), clock 43, endpoint 2126108230337 + 2541865828329 z. -/
def route1214 : Chain :=
  ⟨⟨66216324263698, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66216324263698 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 7016682 (mod 8388608): B = 66217720966930 (mod 79164837199872), clock 43, endpoint 8749601138 + 10460353203 z. -/
def route1215 : Chain :=
  ⟨⟨66217720966930, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66217720966930 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 7016848 (mod 8388608): B = 66219287539474 (mod 79164837199872), clock 43, endpoint 236244819638 + 282429536481 z. -/
def route1216 : Chain :=
  ⟨⟨66219287539474, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66219287539474 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 7016883 (mod 8388608): B = 66219617840914 (mod 79164837199872), clock 43, endpoint 236245998026 + 282429536481 z. -/
def route1217 : Chain :=
  ⟨⟨66219617840914, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66219617840914 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 7017007 (mod 8388608): B = 66220788051730 (mod 79164837199872), clock 43, endpoint 26250019211 + 31381059609 z. -/
def route1218 : Chain :=
  ⟨⟨66220788051730, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66220788051730 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 7017250 (mod 8388608): B = 66223081287442 (mod 79164837199872), clock 43, endpoint 78752784755 + 94143178827 z. -/
def route1219 : Chain :=
  ⟨⟨66223081287442, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66223081287442 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 7017648 (mod 8388608): B = 66226837286674 (mod 79164837199872), clock 43, endpoint 2126445787955 + 2541865828329 z. -/
def route1220 : Chain :=
  ⟨⟨66226837286674, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66226837286674 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 7017758 (mod 8388608): B = 66227875376914 (mod 79164837199872), clock 43, endpoint 708826373165 + 847288609443 z. -/
def route1221 : Chain :=
  ⟨⟨66227875376914, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66227875376914 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 7018806 (mod 8388608): B = 66237765545746 (mod 79164837199872), clock 43, endpoint 26256749114 + 31381059609 z. -/
def route1222 : Chain :=
  ⟨⟨66237765545746, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66237765545746 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 7019041 (mod 8388608): B = 66239983283986 (mod 79164837199872), clock 43, endpoint 236318654054 + 282429536481 z. -/
def route1223 : Chain :=
  ⟨⟨66239983283986, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66239983283986 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 7019599 (mod 8388608): B = 66245249232658 (mod 79164837199872), clock 43, endpoint 236337440924 + 282429536481 z. -/
def route1224 : Chain :=
  ⟨⟨66245249232658, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66245249232658 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 7019760 (mod 8388608): B = 66246768619282 (mod 79164837199872), clock 43, endpoint 236342861507 + 282429536481 z. -/
def route1225 : Chain :=
  ⟨⟨66246768619282, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66246768619282 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 7019793 (mod 8388608): B = 66247080046354 (mod 79164837199872), clock 43, endpoint 78781324187 + 94143178827 z. -/
def route1226 : Chain :=
  ⟨⟨66247080046354, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66247080046354 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 7019956 (mod 8388608): B = 66248618307346 (mod 79164837199872), clock 43, endpoint 709048381436 + 847288609443 z. -/
def route1227 : Chain :=
  ⟨⟨66248618307346, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66248618307346 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 7019963 (mod 8388608): B = 66248684367634 (mod 79164837199872), clock 43, endpoint 709049088470 + 847288609443 z. -/
def route1228 : Chain :=
  ⟨⟨66248684367634, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66248684367634 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 7020027 (mod 8388608): B = 66249288347410 (mod 79164837199872), clock 43, endpoint 236351850923 + 282429536481 z. -/
def route1229 : Chain :=
  ⟨⟨66249288347410, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66249288347410 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 7020172 (mod 8388608): B = 66250656739090 (mod 79164837199872), clock 43, endpoint 709070198447 + 847288609443 z. -/
def route1230 : Chain :=
  ⟨⟨66250656739090, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66250656739090 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 7020242 (mod 8388608): B = 66251317341970 (mod 79164837199872), clock 43, endpoint 709077268775 + 847288609443 z. -/
def route1231 : Chain :=
  ⟨⟨66251317341970, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66251317341970 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 7020385 (mod 8388608): B = 66252666859282 (mod 79164837199872), clock 43, endpoint 78787968050 + 94143178827 z. -/
def route1232 : Chain :=
  ⟨⟨66252666859282, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66252666859282 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 7020465 (mod 8388608): B = 66253421834002 (mod 79164837199872), clock 43, endpoint 78788865869 + 94143178827 z. -/
def route1233 : Chain :=
  ⟨⟨66253421834002, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66253421834002 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 7020703 (mod 8388608): B = 66255667883794 (mod 79164837199872), clock 43, endpoint 78791536883 + 94143178827 z. -/
def route1234 : Chain :=
  ⟨⟨66255667883794, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66255667883794 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 7021315 (mod 8388608): B = 66261443440402 (mod 79164837199872), clock 43, endpoint 236395215596 + 282429536481 z. -/
def route1235 : Chain :=
  ⟨⟨66261443440402, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66261443440402 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 7021464 (mod 8388608): B = 66262849580818 (mod 79164837199872), clock 43, endpoint 78800077388 + 94143178827 z. -/
def route1236 : Chain :=
  ⟨⟨66262849580818, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66262849580818 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 7021528 (mod 8388608): B = 66263453560594 (mod 79164837199872), clock 43, endpoint 236402386928 + 282429536481 z. -/
def route1237 : Chain :=
  ⟨⟨66263453560594, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66263453560594 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 7022032 (mod 8388608): B = 66268209901330 (mod 79164837199872), clock 43, endpoint 709258067138 + 847288609443 z. -/
def route1238 : Chain :=
  ⟨⟨66268209901330, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66268209901330 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 7022087 (mod 8388608): B = 66268728946450 (mod 79164837199872), clock 43, endpoint 709263622397 + 847288609443 z. -/
def route1239 : Chain :=
  ⟨⟨66268728946450, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66268728946450 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 7022193 (mod 8388608): B = 66269729287954 (mod 79164837199872), clock 43, endpoint 78808258766 + 94143178827 z. -/
def route1240 : Chain :=
  ⟨⟨66269729287954, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66269729287954 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 7022206 (mod 8388608): B = 66269851971346 (mod 79164837199872), clock 43, endpoint 709275641951 + 847288609443 z. -/
def route1241 : Chain :=
  ⟨⟨66269851971346, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66269851971346 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 7022287 (mod 8388608): B = 66270616383250 (mod 79164837199872), clock 43, endpoint 8756590412 + 10460353203 z. -/
def route1242 : Chain :=
  ⟨⟨66270616383250, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66270616383250 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 7022418 (mod 8388608): B = 66271852654354 (mod 79164837199872), clock 43, endpoint 236432351648 + 282429536481 z. -/
def route1243 : Chain :=
  ⟨⟨66271852654354, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66271852654354 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 7022518 (mod 8388608): B = 66272796372754 (mod 79164837199872), clock 43, endpoint 78811906157 + 94143178827 z. -/
def route1244 : Chain :=
  ⟨⟨66272796372754, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66272796372754 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 7022635 (mod 8388608): B = 66273900523282 (mod 79164837199872), clock 43, endpoint 26271073073 + 31381059609 z. -/
def route1245 : Chain :=
  ⟨⟨66273900523282, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66273900523282 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 7022941 (mod 8388608): B = 66276788301586 (mod 79164837199872), clock 43, endpoint 236449960130 + 282429536481 z. -/
def route1246 : Chain :=
  ⟨⟨66276788301586, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66276788301586 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 7023273 (mod 8388608): B = 66279921446674 (mod 79164837199872), clock 43, endpoint 78820379327 + 94143178827 z. -/
def route1247 : Chain :=
  ⟨⟨66279921446674, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66279921446674 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 7023342 (mod 8388608): B = 66280572612370 (mod 79164837199872), clock 43, endpoint 78821153696 + 94143178827 z. -/
def route1248 : Chain :=
  ⟨⟨66280572612370, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66280572612370 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 7023663 (mod 8388608): B = 66283601948434 (mod 79164837199872), clock 43, endpoint 78824756198 + 94143178827 z. -/
def route1249 : Chain :=
  ⟨⟨66283601948434, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66283601948434 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 7023984 (mod 8388608): B = 66286631284498 (mod 79164837199872), clock 43, endpoint 236485076087 + 282429536481 z. -/
def route1250 : Chain :=
  ⟨⟨66286631284498, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66286631284498 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 7024384 (mod 8388608): B = 66290406158098 (mod 79164837199872), clock 43, endpoint 709495630130 + 847288609443 z. -/
def route1251 : Chain :=
  ⟨⟨66290406158098, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66290406158098 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 7024611 (mod 8388608): B = 66292548398866 (mod 79164837199872), clock 43, endpoint 236506186064 + 282429536481 z. -/
def route1252 : Chain :=
  ⟨⟨66292548398866, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66292548398866 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 7024681 (mod 8388608): B = 66293209001746 (mod 79164837199872), clock 43, endpoint 236508542840 + 282429536481 z. -/
def route1253 : Chain :=
  ⟨⟨66293209001746, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66293209001746 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 7025490 (mod 8388608): B = 66300843683602 (mod 79164837199872), clock 43, endpoint 26281753382 + 31381059609 z. -/
def route1254 : Chain :=
  ⟨⟨66300843683602, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66300843683602 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 7025501 (mod 8388608): B = 66300947492626 (mod 79164837199872), clock 43, endpoint 78845383595 + 94143178827 z. -/
def route1255 : Chain :=
  ⟨⟨66300947492626, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66300947492626 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 7026025 (mod 8388608): B = 66305892577042 (mod 79164837199872), clock 43, endpoint 78851264312 + 94143178827 z. -/
def route1256 : Chain :=
  ⟨⟨66305892577042, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66305892577042 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 7026126 (mod 8388608): B = 66306845732626 (mod 79164837199872), clock 43, endpoint 26284132604 + 31381059609 z. -/
def route1257 : Chain :=
  ⟨⟨66306845732626, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66306845732626 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 7026359 (mod 8388608): B = 66309044596498 (mod 79164837199872), clock 43, endpoint 26285004236 + 31381059609 z. -/
def route1258 : Chain :=
  ⟨⟨66309044596498, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66309044596498 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 7026394 (mod 8388608): B = 66309374897938 (mod 79164837199872), clock 43, endpoint 26285135168 + 31381059609 z. -/
def route1259 : Chain :=
  ⟨⟨66309374897938, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66309374897938 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 7026929 (mod 8388608): B = 66314423791378 (mod 79164837199872), clock 43, endpoint 78861409670 + 94143178827 z. -/
def route1260 : Chain :=
  ⟨⟨66314423791378, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66314423791378 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 7027361 (mod 8388608): B = 66318500654866 (mod 79164837199872), clock 43, endpoint 236598773681 + 282429536481 z. -/
def route1261 : Chain :=
  ⟨⟨66318500654866, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66318500654866 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 7027726 (mod 8388608): B = 66321945227026 (mod 79164837199872), clock 43, endpoint 709833187748 + 847288609443 z. -/
def route1262 : Chain :=
  ⟨⟨66321945227026, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66321945227026 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 7027772 (mod 8388608): B = 66322379337490 (mod 79164837199872), clock 43, endpoint 709837833962 + 847288609443 z. -/
def route1263 : Chain :=
  ⟨⟨66322379337490, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66322379337490 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 7027858 (mod 8388608): B = 66323190935314 (mod 79164837199872), clock 43, endpoint 26290611866 + 31381059609 z. -/
def route1264 : Chain :=
  ⟨⟨66323190935314, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66323190935314 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 7028042 (mod 8388608): B = 66324927377170 (mod 79164837199872), clock 43, endpoint 78873900581 + 94143178827 z. -/
def route1265 : Chain :=
  ⟨⟨66324927377170, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66324927377170 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 7029078 (mod 8388608): B = 66334704299794 (mod 79164837199872), clock 43, endpoint 236656582022 + 282429536481 z. -/
def route1266 : Chain :=
  ⟨⟨66334704299794, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66334704299794 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 7029122 (mod 8388608): B = 66335119535890 (mod 79164837199872), clock 43, endpoint 78886021142 + 94143178827 z. -/
def route1267 : Chain :=
  ⟨⟨66335119535890, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66335119535890 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 7029714 (mod 8388608): B = 66340706348818 (mod 79164837199872), clock 43, endpoint 78892665005 + 94143178827 z. -/
def route1268 : Chain :=
  ⟨⟨66340706348818, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66340706348818 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 7029751 (mod 8388608): B = 66341055524626 (mod 79164837199872), clock 43, endpoint 236679240737 + 282429536481 z. -/
def route1269 : Chain :=
  ⟨⟨66341055524626, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66341055524626 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 7029760 (mod 8388608): B = 66341140459282 (mod 79164837199872), clock 43, endpoint 710038631252 + 847288609443 z. -/
def route1270 : Chain :=
  ⟨⟨66341140459282, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66341140459282 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 7030163 (mod 8388608): B = 66344943644434 (mod 79164837199872), clock 43, endpoint 710079336137 + 847288609443 z. -/
def route1271 : Chain :=
  ⟨⟨66344943644434, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66344943644434 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 7030366 (mod 8388608): B = 66346859392786 (mod 79164837199872), clock 43, endpoint 236699946695 + 282429536481 z. -/
def route1272 : Chain :=
  ⟨⟨66346859392786, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66346859392786 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 7030494 (mod 8388608): B = 66348067352338 (mod 79164837199872), clock 43, endpoint 236704256228 + 282429536481 z. -/
def route1273 : Chain :=
  ⟨⟨66348067352338, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66348067352338 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 7030896 (mod 8388608): B = 66351861100306 (mod 79164837199872), clock 43, endpoint 78905930285 + 94143178827 z. -/
def route1274 : Chain :=
  ⟨⟨66351861100306, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66351861100306 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 7031106 (mod 8388608): B = 66353842908946 (mod 79164837199872), clock 43, endpoint 78908287061 + 94143178827 z. -/
def route1275 : Chain :=
  ⟨⟨66353842908946, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66353842908946 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 7031202 (mod 8388608): B = 66354748878610 (mod 79164837199872), clock 43, endpoint 236728093331 + 282429536481 z. -/
def route1276 : Chain :=
  ⟨⟨66354748878610, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66354748878610 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 7031488 (mod 8388608): B = 66357447913234 (mod 79164837199872), clock 43, endpoint 78912574148 + 94143178827 z. -/
def route1277 : Chain :=
  ⟨⟨66357447913234, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66357447913234 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 7031522 (mod 8388608): B = 66357768777490 (mod 79164837199872), clock 43, endpoint 710216601491 + 847288609443 z. -/
def route1278 : Chain :=
  ⟨⟨66357768777490, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66357768777490 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 7031887 (mod 8388608): B = 66361213349650 (mod 79164837199872), clock 43, endpoint 236751156065 + 282429536481 z. -/
def route1279 : Chain :=
  ⟨⟨66361213349650, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66361213349650 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 7031977 (mod 8388608): B = 66362062696210 (mod 79164837199872), clock 43, endpoint 78918062069 + 94143178827 z. -/
def route1280 : Chain :=
  ⟨⟨66362062696210, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66362062696210 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 7032009 (mod 8388608): B = 66362364686098 (mod 79164837199872), clock 43, endpoint 710265790766 + 847288609443 z. -/
def route1281 : Chain :=
  ⟨⟨66362364686098, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66362364686098 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 7032211 (mod 8388608): B = 66364270997266 (mod 79164837199872), clock 43, endpoint 236762064569 + 282429536481 z. -/
def route1282 : Chain :=
  ⟨⟨66364270997266, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66364270997266 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 7032304 (mod 8388608): B = 66365148655378 (mod 79164837199872), clock 43, endpoint 236765195714 + 282429536481 z. -/
def route1283 : Chain :=
  ⟨⟨66365148655378, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66365148655378 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 7032362 (mod 8388608): B = 66365696012050 (mod 79164837199872), clock 43, endpoint 78922382825 + 94143178827 z. -/
def route1284 : Chain :=
  ⟨⟨66365696012050, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66365696012050 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 7032692 (mod 8388608): B = 66368810282770 (mod 79164837199872), clock 43, endpoint 710334776954 + 847288609443 z. -/
def route1285 : Chain :=
  ⟨⟨66368810282770, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66368810282770 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 7032733 (mod 8388608): B = 66369197207314 (mod 79164837199872), clock 43, endpoint 8769616274 + 10460353203 z. -/
def route1286 : Chain :=
  ⟨⟨66369197207314, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66369197207314 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 7033505 (mod 8388608): B = 66376482713362 (mod 79164837199872), clock 43, endpoint 710416893755 + 847288609443 z. -/
def route1287 : Chain :=
  ⟨⟨66376482713362, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66376482713362 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 7033620 (mod 8388608): B = 66377567989522 (mod 79164837199872), clock 43, endpoint 6393856583612 + 7625597484987 z. -/
def route1288 : Chain :=
  ⟨⟨66377567989522, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66377567989522 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 7034281 (mod 8388608): B = 66383805968146 (mod 79164837199872), clock 43, endpoint 78943919267 + 94143178827 z. -/
def route1289 : Chain :=
  ⟨⟨66383805968146, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66383805968146 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 7034471 (mod 8388608): B = 66385599033106 (mod 79164837199872), clock 43, endpoint 8771783510 + 10460353203 z. -/
def route1290 : Chain :=
  ⟨⟨66385599033106, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66385599033106 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 7034729 (mod 8388608): B = 66388033826578 (mod 79164837199872), clock 43, endpoint 26316315686 + 31381059609 z. -/
def route1291 : Chain :=
  ⟨⟨66388033826578, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66388033826578 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 7034880 (mod 8388608): B = 66389458841362 (mod 79164837199872), clock 43, endpoint 236851925060 + 282429536481 z. -/
def route1292 : Chain :=
  ⟨⟨66389458841362, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66389458841362 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 7035204 (mod 8388608): B = 66392516488978 (mod 79164837199872), clock 43, endpoint 2131765502078 + 2541865828329 z. -/
def route1293 : Chain :=
  ⟨⟨66392516488978, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66392516488978 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 7035319 (mod 8388608): B = 66393601765138 (mod 79164837199872), clock 43, endpoint 78955568471 + 94143178827 z. -/
def route1294 : Chain :=
  ⟨⟨66393601765138, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66393601765138 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 7035383 (mod 8388608): B = 66394205744914 (mod 79164837199872), clock 43, endpoint 236868860177 + 282429536481 z. -/
def route1295 : Chain :=
  ⟨⟨66394205744914, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66394205744914 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 7035423 (mod 8388608): B = 66394583232274 (mod 79164837199872), clock 43, endpoint 78956735636 + 94143178827 z. -/
def route1296 : Chain :=
  ⟨⟨66394583232274, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66394583232274 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 7035597 (mod 8388608): B = 66396225302290 (mod 79164837199872), clock 43, endpoint 78958688393 + 94143178827 z. -/
def route1297 : Chain :=
  ⟨⟨66396225302290, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66396225302290 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 7035898 (mod 8388608): B = 66399065894674 (mod 79164837199872), clock 43, endpoint 26320688813 + 31381059609 z. -/
def route1298 : Chain :=
  ⟨⟨66399065894674, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66399065894674 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 7036238 (mod 8388608): B = 66402274537234 (mod 79164837199872), clock 43, endpoint 236897646509 + 282429536481 z. -/
def route1299 : Chain :=
  ⟨⟨66402274537234, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66402274537234 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 7036726 (mod 8388608): B = 66406879883026 (mod 79164837199872), clock 43, endpoint 236914076603 + 282429536481 z. -/
def route1300 : Chain :=
  ⟨⟨66406879883026, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66406879883026 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 7037363 (mod 8388608): B = 66412891369234 (mod 79164837199872), clock 43, endpoint 236935523261 + 282429536481 z. -/
def route1301 : Chain :=
  ⟨⟨66412891369234, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66412891369234 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 7037518 (mod 8388608): B = 66414354132754 (mod 79164837199872), clock 43, endpoint 78980247281 + 94143178827 z. -/
def route1302 : Chain :=
  ⟨⟨66414354132754, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66414354132754 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 7037572 (mod 8388608): B = 66414863740690 (mod 79164837199872), clock 43, endpoint 236942559920 + 282429536481 z. -/
def route1303 : Chain :=
  ⟨⟨66414863740690, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66414863740690 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 7037789 (mod 8388608): B = 66416911609618 (mod 79164837199872), clock 43, endpoint 78983288642 + 94143178827 z. -/
def route1304 : Chain :=
  ⟨⟨66416911609618, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66416911609618 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 7038204 (mod 8388608): B = 66420828040978 (mod 79164837199872), clock 43, endpoint 710891514713 + 847288609443 z. -/
def route1305 : Chain :=
  ⟨⟨66420828040978, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66420828040978 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 7038587 (mod 8388608): B = 66424442482450 (mod 79164837199872), clock 43, endpoint 710930199503 + 847288609443 z. -/
def route1306 : Chain :=
  ⟨⟨66424442482450, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66424442482450 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 7038686 (mod 8388608): B = 66425376763666 (mod 79164837199872), clock 43, endpoint 236980066322 + 282429536481 z. -/
def route1307 : Chain :=
  ⟨⟨66425376763666, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66425376763666 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 7038729 (mod 8388608): B = 66425782562578 (mod 79164837199872), clock 43, endpoint 78993838019 + 94143178827 z. -/
def route1308 : Chain :=
  ⟨⟨66425782562578, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66425782562578 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 7039030 (mod 8388608): B = 66428623154962 (mod 79164837199872), clock 43, endpoint 26332405355 + 31381059609 z. -/
def route1309 : Chain :=
  ⟨⟨66428623154962, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66428623154962 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 7039657 (mod 8388608): B = 66434540269330 (mod 79164837199872), clock 43, endpoint 26334750908 + 31381059609 z. -/
def route1310 : Chain :=
  ⟨⟨66434540269330, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66434540269330 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 7039727 (mod 8388608): B = 66435200872210 (mod 79164837199872), clock 43, endpoint 26335012772 + 31381059609 z. -/
def route1311 : Chain :=
  ⟨⟨66435200872210, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66435200872210 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 7040264 (mod 8388608): B = 66440268640018 (mod 79164837199872), clock 43, endpoint 237033194780 + 282429536481 z. -/
def route1312 : Chain :=
  ⟨⟨66440268640018, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66440268640018 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 7040451 (mod 8388608): B = 66442033393426 (mod 79164837199872), clock 43, endpoint 711118472213 + 847288609443 z. -/
def route1313 : Chain :=
  ⟨⟨66442033393426, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66442033393426 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 7041065 (mod 8388608): B = 66447827824402 (mod 79164837199872), clock 43, endpoint 237060163028 + 282429536481 z. -/
def route1314 : Chain :=
  ⟨⟨66447827824402, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66447827824402 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 7041121 (mod 8388608): B = 66448356306706 (mod 79164837199872), clock 43, endpoint 26340227606 + 31381059609 z. -/
def route1315 : Chain :=
  ⟨⟨66448356306706, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66448356306706 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 7041194 (mod 8388608): B = 66449045221138 (mod 79164837199872), clock 43, endpoint 26340500693 + 31381059609 z. -/
def route1316 : Chain :=
  ⟨⟨66449045221138, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66449045221138 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 7041309 (mod 8388608): B = 66450130497298 (mod 79164837199872), clock 43, endpoint 79022792693 + 94143178827 z. -/
def route1317 : Chain :=
  ⟨⟨66450130497298, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66450130497298 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 7041407 (mod 8388608): B = 66451055341330 (mod 79164837199872), clock 43, endpoint 711215032682 + 847288609443 z. -/
def route1318 : Chain :=
  ⟨⟨66451055341330, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66451055341330 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 7041432 (mod 8388608): B = 66451291270930 (mod 79164837199872), clock 43, endpoint 8780463677 + 10460353203 z. -/
def route1319 : Chain :=
  ⟨⟨66451291270930, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66451291270930 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 7041503 (mod 8388608): B = 66451961310994 (mod 79164837199872), clock 43, endpoint 26341656635 + 31381059609 z. -/
def route1320 : Chain :=
  ⟨⟨66451961310994, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66451961310994 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 7042063 (mod 8388608): B = 66457246134034 (mod 79164837199872), clock 43, endpoint 26343751547 + 31381059609 z. -/
def route1321 : Chain :=
  ⟨⟨66457246134034, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66457246134034 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 7042095 (mod 8388608): B = 66457548123922 (mod 79164837199872), clock 43, endpoint 26343871256 + 31381059609 z. -/
def route1322 : Chain :=
  ⟨⟨66457548123922, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66457548123922 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 7042660 (mod 8388608): B = 66462880132882 (mod 79164837199872), clock 43, endpoint 711341591537 + 847288609443 z. -/
def route1323 : Chain :=
  ⟨⟨66462880132882, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66462880132882 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 7042888 (mod 8388608): B = 66465031810834 (mod 79164837199872), clock 43, endpoint 237121540202 + 282429536481 z. -/
def route1324 : Chain :=
  ⟨⟨66465031810834, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66465031810834 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 7042929 (mod 8388608): B = 66465418735378 (mod 79164837199872), clock 43, endpoint 26346991178 + 31381059609 z. -/
def route1325 : Chain :=
  ⟨⟨66465418735378, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66465418735378 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 7043113 (mod 8388608): B = 66467155177234 (mod 79164837199872), clock 43, endpoint 711387346655 + 847288609443 z. -/
def route1326 : Chain :=
  ⟨⟨66467155177234, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66467155177234 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 7043150 (mod 8388608): B = 66467504353042 (mod 79164837199872), clock 43, endpoint 79043453759 + 94143178827 z. -/
def route1327 : Chain :=
  ⟨⟨66467504353042, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66467504353042 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 7043279 (mod 8388608): B = 66468721749778 (mod 79164837199872), clock 43, endpoint 26348300498 + 31381059609 z. -/
def route1328 : Chain :=
  ⟨⟨66468721749778, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66468721749778 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 7043562 (mod 8388608): B = 66471392472850 (mod 79164837199872), clock 43, endpoint 26349359177 + 31381059609 z. -/
def route1329 : Chain :=
  ⟨⟨66471392472850, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66471392472850 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 7043672 (mod 8388608): B = 66472430563090 (mod 79164837199872), clock 43, endpoint 79049312030 + 94143178827 z. -/
def route1330 : Chain :=
  ⟨⟨66472430563090, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66472430563090 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 7043838 (mod 8388608): B = 66473997135634 (mod 79164837199872), clock 43, endpoint 237153525014 + 282429536481 z. -/
def route1331 : Chain :=
  ⟨⟨66473997135634, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66473997135634 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 7043954 (mod 8388608): B = 66475091848978 (mod 79164837199872), clock 43, endpoint 79052476844 + 94143178827 z. -/
def route1332 : Chain :=
  ⟨⟨66475091848978, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66475091848978 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 7043967 (mod 8388608): B = 66475214532370 (mod 79164837199872), clock 43, endpoint 237157868216 + 282429536481 z. -/
def route1333 : Chain :=
  ⟨⟨66475214532370, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66475214532370 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 7044078 (mod 8388608): B = 66476262059794 (mod 79164837199872), clock 43, endpoint 26351289488 + 31381059609 z. -/
def route1334 : Chain :=
  ⟨⟨66476262059794, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66476262059794 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 7044161 (mod 8388608): B = 66477045346066 (mod 79164837199872), clock 43, endpoint 79054799951 + 94143178827 z. -/
def route1335 : Chain :=
  ⟨⟨66477045346066, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66477045346066 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 7044253 (mod 8388608): B = 66477913566994 (mod 79164837199872), clock 43, endpoint 26351944148 + 31381059609 z. -/
def route1336 : Chain :=
  ⟨⟨66477913566994, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66477913566994 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 7044431 (mod 8388608): B = 66479593385746 (mod 79164837199872), clock 43, endpoint 26352610031 + 31381059609 z. -/
def route1337 : Chain :=
  ⟨⟨66479593385746, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66479593385746 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 7044635 (mod 8388608): B = 66481518571282 (mod 79164837199872), clock 43, endpoint 26353373177 + 31381059609 z. -/
def route1338 : Chain :=
  ⟨⟨66481518571282, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66481518571282 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 7045290 (mod 8388608): B = 66487699926802 (mod 79164837199872), clock 43, endpoint 237202411277 + 282429536481 z. -/
def route1339 : Chain :=
  ⟨⟨66487699926802, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66487699926802 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 7045345 (mod 8388608): B = 66488218971922 (mod 79164837199872), clock 43, endpoint 79068087677 + 94143178827 z. -/
def route1340 : Chain :=
  ⟨⟨66488218971922, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66488218971922 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 7045464 (mod 8388608): B = 66489341996818 (mod 79164837199872), clock 43, endpoint 711624808640 + 847288609443 z. -/
def route1341 : Chain :=
  ⟨⟨66489341996818, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66489341996818 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 7045830 (mod 8388608): B = 66492796006162 (mod 79164837199872), clock 43, endpoint 79073530706 + 94143178827 z. -/
def route1342 : Chain :=
  ⟨⟨66492796006162, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66492796006162 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 7046217 (mod 8388608): B = 66496448196370 (mod 79164837199872), clock 43, endpoint 79077873908 + 94143178827 z. -/
def route1343 : Chain :=
  ⟨⟨66496448196370, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66496448196370 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 7046239 (mod 8388608): B = 66496655814418 (mod 79164837199872), clock 43, endpoint 26359373603 + 31381059609 z. -/
def route1344 : Chain :=
  ⟨⟨66496655814418, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66496655814418 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 7046281 (mod 8388608): B = 66497052176146 (mod 79164837199872), clock 43, endpoint 711707329460 + 847288609443 z. -/
def route1345 : Chain :=
  ⟨⟨66497052176146, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66497052176146 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 7046422 (mod 8388608): B = 66498382819090 (mod 79164837199872), clock 43, endpoint 79080174569 + 94143178827 z. -/
def route1346 : Chain :=
  ⟨⟨66498382819090, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66498382819090 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 7046446 (mod 8388608): B = 66498609311506 (mod 79164837199872), clock 43, endpoint 26360147972 + 31381059609 z. -/
def route1347 : Chain :=
  ⟨⟨66498609311506, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66498609311506 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 7046806 (mod 8388608): B = 66502006697746 (mod 79164837199872), clock 43, endpoint 79084484102 + 94143178827 z. -/
def route1348 : Chain :=
  ⟨⟨66502006697746, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66502006697746 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 7046900 (mod 8388608): B = 66502893793042 (mod 79164837199872), clock 43, endpoint 711769851350 + 847288609443 z. -/
def route1349 : Chain :=
  ⟨⟨66502893793042, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66502893793042 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 7046962 (mod 8388608): B = 66503478898450 (mod 79164837199872), clock 43, endpoint 237258704549 + 282429536481 z. -/
def route1350 : Chain :=
  ⟨⟨66503478898450, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66503478898450 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 7047017 (mod 8388608): B = 66503997943570 (mod 79164837199872), clock 43, endpoint 8787428012 + 10460353203 z. -/
def route1351 : Chain :=
  ⟨⟨66503997943570, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66503997943570 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 7047308 (mod 8388608): B = 66506744164114 (mod 79164837199872), clock 43, endpoint 237270353753 + 282429536481 z. -/
def route1352 : Chain :=
  ⟨⟨66506744164114, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66506744164114 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 7047571 (mod 8388608): B = 66509226143506 (mod 79164837199872), clock 43, endpoint 79093069499 + 94143178827 z. -/
def route1353 : Chain :=
  ⟨⟨66509226143506, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66509226143506 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 7047595 (mod 8388608): B = 66509452635922 (mod 79164837199872), clock 43, endpoint 26364446282 + 31381059609 z. -/
def route1354 : Chain :=
  ⟨⟨66509452635922, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66509452635922 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 7047715 (mod 8388608): B = 66510585098002 (mod 79164837199872), clock 43, endpoint 711852170159 + 847288609443 z. -/
def route1355 : Chain :=
  ⟨⟨66510585098002, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66510585098002 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 7048214 (mod 8388608): B = 66515294252818 (mod 79164837199872), clock 43, endpoint 711902571491 + 847288609443 z. -/
def route1356 : Chain :=
  ⟨⟨66515294252818, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66515294252818 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 7048631 (mod 8388608): B = 66519229558546 (mod 79164837199872), clock 43, endpoint 237314896814 + 282429536481 z. -/
def route1357 : Chain :=
  ⟨⟨66519229558546, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66519229558546 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 7049854 (mod 8388608): B = 66530771234578 (mod 79164837199872), clock 43, endpoint 712068219155 + 847288609443 z. -/
def route1358 : Chain :=
  ⟨⟨66530771234578, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66530771234578 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 7049855 (mod 8388608): B = 66530780671762 (mod 79164837199872), clock 43, endpoint 237356106725 + 282429536481 z. -/
def route1359 : Chain :=
  ⟨⟨66530780671762, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66530780671762 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 7049988 (mod 8388608): B = 66532035817234 (mod 79164837199872), clock 43, endpoint 237360584594 + 282429536481 z. -/
def route1360 : Chain :=
  ⟨⟨66532035817234, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66532035817234 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 7050139 (mod 8388608): B = 66533460832018 (mod 79164837199872), clock 43, endpoint 237365668496 + 282429536481 z. -/
def route1361 : Chain :=
  ⟨⟨66533460832018, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66533460832018 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 7050461 (mod 8388608): B = 66536499605266 (mod 79164837199872), clock 43, endpoint 79125503222 + 94143178827 z. -/
def route1362 : Chain :=
  ⟨⟨66536499605266, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66536499605266 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 7050727 (mod 8388608): B = 66539009896210 (mod 79164837199872), clock 43, endpoint 26376162824 + 31381059609 z. -/
def route1363 : Chain :=
  ⟨⟨66539009896210, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66539009896210 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 7050809 (mod 8388608): B = 66539783745298 (mod 79164837199872), clock 43, endpoint 79129408736 + 94143178827 z. -/
def route1364 : Chain :=
  ⟨⟨66539783745298, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66539783745298 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 7051400 (mod 8388608): B = 66545361121042 (mod 79164837199872), clock 43, endpoint 79136041376 + 94143178827 z. -/
def route1365 : Chain :=
  ⟨⟨66545361121042, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66545361121042 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 7051502 (mod 8388608): B = 66546323713810 (mod 79164837199872), clock 43, endpoint 712234674857 + 847288609443 z. -/
def route1366 : Chain :=
  ⟨⟨66546323713810, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66546323713810 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 7051505 (mod 8388608): B = 66546352025362 (mod 79164837199872), clock 43, endpoint 79137219764 + 94143178827 z. -/
def route1367 : Chain :=
  ⟨⟨66546352025362, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66546352025362 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 7051992 (mod 8388608): B = 66550947933970 (mod 79164837199872), clock 43, endpoint 79142685239 + 94143178827 z. -/
def route1368 : Chain :=
  ⟨⟨66550947933970, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66550947933970 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 7052411 (mod 8388608): B = 66554902114066 (mod 79164837199872), clock 43, endpoint 79147387568 + 94143178827 z. -/
def route1369 : Chain :=
  ⟨⟨66554902114066, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66554902114066 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 7052551 (mod 8388608): B = 66556223319826 (mod 79164837199872), clock 43, endpoint 79148958752 + 94143178827 z. -/
def route1370 : Chain :=
  ⟨⟨66556223319826, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66556223319826 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 7053003 (mod 8388608): B = 66560488926994 (mod 79164837199872), clock 43, endpoint 79154031431 + 94143178827 z. -/
def route1371 : Chain :=
  ⟨⟨66560488926994, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66560488926994 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 7053054 (mod 8388608): B = 66560970223378 (mod 79164837199872), clock 43, endpoint 237463811372 + 282429536481 z. -/
def route1372 : Chain :=
  ⟨⟨66560970223378, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66560970223378 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 7053106 (mod 8388608): B = 66561460956946 (mod 79164837199872), clock 43, endpoint 79155187373 + 94143178827 z. -/
def route1373 : Chain :=
  ⟨⟨66561460956946, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66561460956946 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 7053435 (mod 8388608): B = 66564565790482 (mod 79164837199872), clock 43, endpoint 237476638964 + 282429536481 z. -/
def route1374 : Chain :=
  ⟨⟨66564565790482, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66564565790482 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 7054114 (mod 8388608): B = 66570973638418 (mod 79164837199872), clock 43, endpoint 712498499066 + 847288609443 z. -/
def route1375 : Chain :=
  ⟨⟨66570973638418, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66570973638418 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 7055010 (mod 8388608): B = 66579429355282 (mod 79164837199872), clock 43, endpoint 8797395053 + 10460353203 z. -/
def route1376 : Chain :=
  ⟨⟨66579429355282, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66579429355282 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 7055244 (mod 8388608): B = 66581637656338 (mod 79164837199872), clock 43, endpoint 2137837903031 + 2541865828329 z. -/
def route1377 : Chain :=
  ⟨⟨66581637656338, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66581637656338 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 7055371 (mod 8388608): B = 66582836178706 (mod 79164837199872), clock 43, endpoint 79180606883 + 94143178827 z. -/
def route1378 : Chain :=
  ⟨⟨66582836178706, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66582836178706 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 7055598 (mod 8388608): B = 66584978419474 (mod 79164837199872), clock 43, endpoint 712648389998 + 847288609443 z. -/
def route1379 : Chain :=
  ⟨⟨66584978419474, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66584978419474 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 7055871 (mod 8388608): B = 66587554770706 (mod 79164837199872), clock 43, endpoint 2138027892824 + 2541865828329 z. -/
def route1380 : Chain :=
  ⟨⟨66587554770706, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66587554770706 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 7055950 (mod 8388608): B = 66588300308242 (mod 79164837199872), clock 43, endpoint 26395701617 + 31381059609 z. -/
def route1381 : Chain :=
  ⟨⟨66588300308242, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66588300308242 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 7056151 (mod 8388608): B = 66590197182226 (mod 79164837199872), clock 43, endpoint 237568081862 + 282429536481 z. -/
def route1382 : Chain :=
  ⟨⟨66590197182226, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66590197182226 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 7056156 (mod 8388608): B = 66590244368146 (mod 79164837199872), clock 43, endpoint 712704750605 + 847288609443 z. -/
def route1383 : Chain :=
  ⟨⟨66590244368146, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66590244368146 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 7056272 (mod 8388608): B = 66591339081490 (mod 79164837199872), clock 43, endpoint 712716467150 + 847288609443 z. -/
def route1384 : Chain :=
  ⟨⟨66591339081490, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66591339081490 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 7056291 (mod 8388608): B = 66591518387986 (mod 79164837199872), clock 43, endpoint 237572795414 + 282429536481 z. -/
def route1385 : Chain :=
  ⟨⟨66591518387986, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66591518387986 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 7056673 (mod 8388608): B = 66595123392274 (mod 79164837199872), clock 43, endpoint 237585656675 + 282429536481 z. -/
def route1386 : Chain :=
  ⟨⟨66595123392274, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66595123392274 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 7056786 (mod 8388608): B = 66596189794066 (mod 79164837199872), clock 43, endpoint 8799609674 + 10460353203 z. -/
def route1387 : Chain :=
  ⟨⟨66596189794066, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66596189794066 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 7057335 (mod 8388608): B = 66601370808082 (mod 79164837199872), clock 43, endpoint 237607945040 + 282429536481 z. -/
def route1388 : Chain :=
  ⟨⟨66601370808082, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66601370808082 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 7057597 (mod 8388608): B = 66603843350290 (mod 79164837199872), clock 43, endpoint 79205588705 + 94143178827 z. -/
def route1389 : Chain :=
  ⟨⟨66603843350290, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66603843350290 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 7058793 (mod 8388608): B = 66615130222354 (mod 79164837199872), clock 43, endpoint 79219011104 + 94143178827 z. -/
def route1390 : Chain :=
  ⟨⟨66615130222354, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66615130222354 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 7059198 (mod 8388608): B = 66618952281874 (mod 79164837199872), clock 43, endpoint 79223556314 + 94143178827 z. -/
def route1391 : Chain :=
  ⟨⟨66618952281874, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66618952281874 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 7059340 (mod 8388608): B = 66620292362002 (mod 79164837199872), clock 43, endpoint 2139079048454 + 2541865828329 z. -/
def route1392 : Chain :=
  ⟨⟨66620292362002, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66620292362002 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 7059348 (mod 8388608): B = 66620367859474 (mod 79164837199872), clock 43, endpoint 2139081472565 + 2541865828329 z. -/
def route1393 : Chain :=
  ⟨⟨66620367859474, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66620367859474 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 7059538 (mod 8388608): B = 66622160924434 (mod 79164837199872), clock 43, endpoint 237682116137 + 282429536481 z. -/
def route1394 : Chain :=
  ⟨⟨66622160924434, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66622160924434 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 7059751 (mod 8388608): B = 66624171044626 (mod 79164837199872), clock 43, endpoint 237689287469 + 282429536481 z. -/
def route1395 : Chain :=
  ⟨⟨66624171044626, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66624171044626 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 7060061 (mod 8388608): B = 66627096571666 (mod 79164837199872), clock 43, endpoint 8803693505 + 10460353203 z. -/
def route1396 : Chain :=
  ⟨⟨66627096571666, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66627096571666 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 7060893 (mod 8388608): B = 66634948308754 (mod 79164837199872), clock 43, endpoint 26414192954 + 31381059609 z. -/
def route1397 : Chain :=
  ⟨⟨66634948308754, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66634948308754 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 7061977 (mod 8388608): B = 66645178216210 (mod 79164837199872), clock 43, endpoint 2935360901 + 3486784401 z. -/
def route1398 : Chain :=
  ⟨⟨66645178216210, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66645178216210 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 7062364 (mod 8388608): B = 66648830406418 (mod 79164837199872), clock 43, endpoint 713331787619 + 847288609443 z. -/
def route1399 : Chain :=
  ⟨⟨66648830406418, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66648830406418 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 7062384 (mod 8388608): B = 66649019150098 (mod 79164837199872), clock 43, endpoint 2140001423129 + 2541865828329 z. -/
def route1400 : Chain :=
  ⟨⟨66649019150098, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66649019150098 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 7062424 (mod 8388608): B = 66649396637458 (mod 79164837199872), clock 43, endpoint 26419920293 + 31381059609 z. -/
def route1401 : Chain :=
  ⟨⟨66649396637458, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66649396637458 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 7062994 (mod 8388608): B = 66654775832338 (mod 79164837199872), clock 43, endpoint 79266157841 + 94143178827 z. -/
def route1402 : Chain :=
  ⟨⟨66654775832338, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66654775832338 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 7063586 (mod 8388608): B = 66660362645266 (mod 79164837199872), clock 43, endpoint 79272801704 + 94143178827 z. -/
def route1403 : Chain :=
  ⟨⟨66660362645266, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66660362645266 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 7063587 (mod 8388608): B = 66660372082450 (mod 79164837199872), clock 43, endpoint 2140365948995 + 2541865828329 z. -/
def route1404 : Chain :=
  ⟨⟨66660372082450, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66660372082450 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 7063959 (mod 8388608): B = 66663882714898 (mod 79164837199872), clock 43, endpoint 237830963357 + 282429536481 z. -/
def route1405 : Chain :=
  ⟨⟨66663882714898, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66663882714898 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 7064172 (mod 8388608): B = 66665892835090 (mod 79164837199872), clock 43, endpoint 237838134689 + 282429536481 z. -/
def route1406 : Chain :=
  ⟨⟨66665892835090, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66665892835090 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 7064324 (mod 8388608): B = 66667327287058 (mod 79164837199872), clock 43, endpoint 713529756776 + 847288609443 z. -/
def route1407 : Chain :=
  ⟨⟨66667327287058, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66667327287058 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 7064452 (mod 8388608): B = 66668535246610 (mod 79164837199872), clock 43, endpoint 713542685375 + 847288609443 z. -/
def route1408 : Chain :=
  ⟨⟨66668535246610, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66668535246610 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 7064722 (mod 8388608): B = 66671083286290 (mod 79164837199872), clock 43, endpoint 26428516913 + 31381059609 z. -/
def route1409 : Chain :=
  ⟨⟨66671083286290, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66671083286290 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 7065002 (mod 8388608): B = 66673725697810 (mod 79164837199872), clock 43, endpoint 26429564369 + 31381059609 z. -/
def route1410 : Chain :=
  ⟨⟨66673725697810, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66673725697810 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 7065069 (mod 8388608): B = 66674357989138 (mod 79164837199872), clock 43, endpoint 26429815010 + 31381059609 z. -/
def route1411 : Chain :=
  ⟨⟨66674357989138, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66674357989138 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 7065392 (mod 8388608): B = 66677406199570 (mod 79164837199872), clock 43, endpoint 713637629768 + 847288609443 z. -/
def route1412 : Chain :=
  ⟨⟨66677406199570, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66677406199570 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 7065917 (mod 8388608): B = 66682360721170 (mod 79164837199872), clock 43, endpoint 79298961914 + 94143178827 z. -/
def route1413 : Chain :=
  ⟨⟨66682360721170, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66682360721170 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 7066177 (mod 8388608): B = 66684814389010 (mod 79164837199872), clock 43, endpoint 237905639480 + 282429536481 z. -/
def route1414 : Chain :=
  ⟨⟨66684814389010, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66684814389010 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 7066454 (mod 8388608): B = 66687428488978 (mod 79164837199872), clock 43, endpoint 237914965577 + 282429536481 z. -/
def route1415 : Chain :=
  ⟨⟨66687428488978, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66687428488978 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 7066637 (mod 8388608): B = 66689155493650 (mod 79164837199872), clock 43, endpoint 2937297863 + 3486784401 z. -/
def route1416 : Chain :=
  ⟨⟨66689155493650, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66689155493650 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 7067255 (mod 8388608): B = 66694987673362 (mod 79164837199872), clock 43, endpoint 237941933825 + 282429536481 z. -/
def route1417 : Chain :=
  ⟨⟨66694987673362, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66694987673362 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 7068246 (mod 8388608): B = 66704339922706 (mod 79164837199872), clock 43, endpoint 6425333073938 + 7625597484987 z. -/
def route1418 : Chain :=
  ⟨⟨66704339922706, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66704339922706 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 7068380 (mod 8388608): B = 66705604505362 (mod 79164837199872), clock 43, endpoint 237979810577 + 282429536481 z. -/
def route1419 : Chain :=
  ⟨⟨66705604505362, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66705604505362 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 7068621 (mod 8388608): B = 66707878866706 (mod 79164837199872), clock 43, endpoint 26443102736 + 31381059609 z. -/
def route1420 : Chain :=
  ⟨⟨66707878866706, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66707878866706 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 7068798 (mod 8388608): B = 66709549248274 (mod 79164837199872), clock 43, endpoint 237993883895 + 282429536481 z. -/
def route1421 : Chain :=
  ⟨⟨66709549248274, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66709549248274 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 7068914 (mod 8388608): B = 66710643961618 (mod 79164837199872), clock 43, endpoint 79332596471 + 94143178827 z. -/
def route1422 : Chain :=
  ⟨⟨66710643961618, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66710643961618 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 7068961 (mod 8388608): B = 66711087509266 (mod 79164837199872), clock 43, endpoint 237999371816 + 282429536481 z. -/
def route1423 : Chain :=
  ⟨⟨66711087509266, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66711087509266 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 7069476 (mod 8388608): B = 66715947659026 (mod 79164837199872), clock 43, endpoint 714050132852 + 847288609443 z. -/
def route1424 : Chain :=
  ⟨⟨66715947659026, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66715947659026 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 7069627 (mod 8388608): B = 66717372673810 (mod 79164837199872), clock 43, endpoint 714065384558 + 847288609443 z. -/
def route1425 : Chain :=
  ⟨⟨66717372673810, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66717372673810 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 7070006 (mod 8388608): B = 66720949366546 (mod 79164837199872), clock 43, endpoint 238034555111 + 282429536481 z. -/
def route1426 : Chain :=
  ⟨⟨66720949366546, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66720949366546 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 7070167 (mod 8388608): B = 66722468753170 (mod 79164837199872), clock 43, endpoint 238039975694 + 282429536481 z. -/
def route1427 : Chain :=
  ⟨⟨66722468753170, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66722468753170 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 7070575 (mod 8388608): B = 66726319124242 (mod 79164837199872), clock 43, endpoint 26450412482 + 31381059609 z. -/
def route1428 : Chain :=
  ⟨⟨66726319124242, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66726319124242 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 7070718 (mod 8388608): B = 66727668641554 (mod 79164837199872), clock 43, endpoint 714175580657 + 847288609443 z. -/
def route1429 : Chain :=
  ⟨⟨66727668641554, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66727668641554 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 7070792 (mod 8388608): B = 66728366993170 (mod 79164837199872), clock 43, endpoint 79353672779 + 94143178827 z. -/
def route1430 : Chain :=
  ⟨⟨66728366993170, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66728366993170 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 7070962 (mod 8388608): B = 66729971314450 (mod 79164837199872), clock 43, endpoint 714200225798 + 847288609443 z. -/
def route1431 : Chain :=
  ⟨⟨66729971314450, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66729971314450 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 7071023 (mod 8388608): B = 66730546982674 (mod 79164837199872), clock 43, endpoint 8817362804 + 10460353203 z. -/
def route1432 : Chain :=
  ⟨⟨66730546982674, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66730546982674 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 7071675 (mod 8388608): B = 66736700026642 (mod 79164837199872), clock 43, endpoint 2142816726386 + 2541865828329 z. -/
def route1433 : Chain :=
  ⟨⟨66736700026642, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66736700026642 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 7071676 (mod 8388608): B = 66736709463826 (mod 79164837199872), clock 43, endpoint 238090781045 + 282429536481 z. -/
def route1434 : Chain :=
  ⟨⟨66736709463826, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66736709463826 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 7071731 (mod 8388608): B = 66737228508946 (mod 79164837199872), clock 43, endpoint 79364210933 + 94143178827 z. -/
def route1435 : Chain :=
  ⟨⟨66737228508946, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66737228508946 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 7072359 (mod 8388608): B = 66743155060498 (mod 79164837199872), clock 43, endpoint 8819028758 + 10460353203 z. -/
def route1436 : Chain :=
  ⟨⟨66743155060498, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66743155060498 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 7073042 (mod 8388608): B = 66749600657170 (mod 79164837199872), clock 43, endpoint 26459641316 + 31381059609 z. -/
def route1437 : Chain :=
  ⟨⟨66749600657170, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66749600657170 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 7073184 (mod 8388608): B = 66750940737298 (mod 79164837199872), clock 43, endpoint 238141552727 + 282429536481 z. -/
def route1438 : Chain :=
  ⟨⟨66750940737298, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66750940737298 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 7073278 (mod 8388608): B = 66751827832594 (mod 79164837199872), clock 43, endpoint 238144717541 + 282429536481 z. -/
def route1439 : Chain :=
  ⟨⟨66751827832594, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66751827832594 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 7073488 (mod 8388608): B = 66753809641234 (mod 79164837199872), clock 43, endpoint 238151787869 + 282429536481 z. -/
def route1440 : Chain :=
  ⟨⟨66753809641234, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66753809641234 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 7073634 (mod 8388608): B = 66755187470098 (mod 79164837199872), clock 43, endpoint 26461855937 + 31381059609 z. -/
def route1441 : Chain :=
  ⟨⟨66755187470098, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66755187470098 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 7074226 (mod 8388608): B = 66760774283026 (mod 79164837199872), clock 43, endpoint 26464070558 + 31381059609 z. -/
def route1442 : Chain :=
  ⟨⟨66760774283026, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66760774283026 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 7074280 (mod 8388608): B = 66761283890962 (mod 79164837199872), clock 43, endpoint 714535359302 + 847288609443 z. -/
def route1443 : Chain :=
  ⟨⟨66761283890962, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66761283890962 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 7074509 (mod 8388608): B = 66763445006098 (mod 79164837199872), clock 43, endpoint 26465129237 + 31381059609 z. -/
def route1444 : Chain :=
  ⟨⟨66763445006098, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66763445006098 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 7074619 (mod 8388608): B = 66764483096338 (mod 79164837199872), clock 43, endpoint 79396622210 + 94143178827 z. -/
def route1445 : Chain :=
  ⟨⟨66764483096338, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66764483096338 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 7074786 (mod 8388608): B = 66766059106066 (mod 79164837199872), clock 43, endpoint 238195489223 + 282429536481 z. -/
def route1446 : Chain :=
  ⟨⟨66766059106066, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66766059106066 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 7075377 (mod 8388608): B = 66771636481810 (mod 79164837199872), clock 43, endpoint 8822792117 + 10460353203 z. -/
def route1447 : Chain :=
  ⟨⟨66771636481810, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66771636481810 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 7075421 (mod 8388608): B = 66772051717906 (mod 79164837199872), clock 43, endpoint 79405622849 + 94143178827 z. -/
def route1448 : Chain :=
  ⟨⟨66772051717906, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66772051717906 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 7075795 (mod 8388608): B = 66775581224722 (mod 79164837199872), clock 43, endpoint 238229460461 + 282429536481 z. -/
def route1449 : Chain :=
  ⟨⟨66775581224722, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66775581224722 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 7075865 (mod 8388608): B = 66776241827602 (mod 79164837199872), clock 43, endpoint 26470201916 + 31381059609 z. -/
def route1450 : Chain :=
  ⟨⟨66776241827602, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66776241827602 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 7075969 (mod 8388608): B = 66777223294738 (mod 79164837199872), clock 43, endpoint 8823530324 + 10460353203 z. -/
def route1451 : Chain :=
  ⟨⟨66777223294738, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66777223294738 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 7076203 (mod 8388608): B = 66779431595794 (mod 79164837199872), clock 43, endpoint 238243197098 + 282429536481 z. -/
def route1452 : Chain :=
  ⟨⟨66779431595794, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66779431595794 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 7076279 (mod 8388608): B = 66780148821778 (mod 79164837199872), clock 43, endpoint 26471750654 + 31381059609 z. -/
def route1453 : Chain :=
  ⟨⟨66780148821778, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66780148821778 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 7076446 (mod 8388608): B = 66781724831506 (mod 79164837199872), clock 43, endpoint 714754135424 + 847288609443 z. -/
def route1454 : Chain :=
  ⟨⟨66781724831506, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66781724831506 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 7076779 (mod 8388608): B = 66784867413778 (mod 79164837199872), clock 43, endpoint 79420863332 + 94143178827 z. -/
def route1455 : Chain :=
  ⟨⟨66784867413778, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66784867413778 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 7076829 (mod 8388608): B = 66785339272978 (mod 79164837199872), clock 43, endpoint 238264273406 + 282429536481 z. -/
def route1456 : Chain :=
  ⟨⟨66785339272978, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66785339272978 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 7076871 (mod 8388608): B = 66785735634706 (mod 79164837199872), clock 43, endpoint 26473965275 + 31381059609 z. -/
def route1457 : Chain :=
  ⟨⟨66785735634706, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66785735634706 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 7076976 (mod 8388608): B = 66786726539026 (mod 79164837199872), clock 43, endpoint 714807667901 + 847288609443 z. -/
def route1458 : Chain :=
  ⟨⟨66786726539026, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66786726539026 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 7077081 (mod 8388608): B = 66787717443346 (mod 79164837199872), clock 43, endpoint 26474750867 + 31381059609 z. -/
def route1459 : Chain :=
  ⟨⟨66787717443346, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66787717443346 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 7077154 (mod 8388608): B = 66788406357778 (mod 79164837199872), clock 43, endpoint 26475023954 + 31381059609 z. -/
def route1460 : Chain :=
  ⟨⟨66788406357778, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66788406357778 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 7077680 (mod 8388608): B = 66793370316562 (mod 79164837199872), clock 43, endpoint 6433908976721 + 7625597484987 z. -/
def route1461 : Chain :=
  ⟨⟨66793370316562, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66793370316562 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 7077778 (mod 8388608): B = 66794295160594 (mod 79164837199872), clock 43, endpoint 26477358284 + 31381059609 z. -/
def route1462 : Chain :=
  ⟨⟨66794295160594, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66794295160594 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 7077985 (mod 8388608): B = 66796248657682 (mod 79164837199872), clock 43, endpoint 26478132653 + 31381059609 z. -/
def route1463 : Chain :=
  ⟨⟨66796248657682, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66796248657682 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 7078098 (mod 8388608): B = 66797315059474 (mod 79164837199872), clock 43, endpoint 714920995145 + 847288609443 z. -/
def route1464 : Chain :=
  ⟨⟨66797315059474, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66797315059474 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 7078116 (mod 8388608): B = 66797484928786 (mod 79164837199872), clock 43, endpoint 238307604410 + 282429536481 z. -/
def route1465 : Chain :=
  ⟨⟨66797484928786, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66797484928786 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 7078465 (mod 8388608): B = 66800778506002 (mod 79164837199872), clock 43, endpoint 238319354621 + 282429536481 z. -/
def route1466 : Chain :=
  ⟨⟨66800778506002, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66800778506002 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 7078623 (mod 8388608): B = 66802269581074 (mod 79164837199872), clock 43, endpoint 79441558067 + 94143178827 z. -/
def route1467 : Chain :=
  ⟨⟨66802269581074, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66802269581074 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 7078882 (mod 8388608): B = 66804713811730 (mod 79164837199872), clock 43, endpoint 238333394270 + 282429536481 z. -/
def route1468 : Chain :=
  ⟨⟨66804713811730, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66804713811730 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 7079551 (mod 8388608): B = 66811027287826 (mod 79164837199872), clock 43, endpoint 26483990924 + 31381059609 z. -/
def route1469 : Chain :=
  ⟨⟨66811027287826, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66811027287826 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 7079632 (mod 8388608): B = 66811791699730 (mod 79164837199872), clock 43, endpoint 79452881813 + 94143178827 z. -/
def route1470 : Chain :=
  ⟨⟨66811791699730, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66811791699730 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 7079702 (mod 8388608): B = 66812452302610 (mod 79164837199872), clock 43, endpoint 79453667405 + 94143178827 z. -/
def route1471 : Chain :=
  ⟨⟨66812452302610, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66812452302610 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 7080143 (mod 8388608): B = 66816614100754 (mod 79164837199872), clock 43, endpoint 26486205545 + 31381059609 z. -/
def route1472 : Chain :=
  ⟨⟨66816614100754, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66816614100754 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 7080448 (mod 8388608): B = 66819492441874 (mod 79164837199872), clock 43, endpoint 238386118709 + 282429536481 z. -/
def route1473 : Chain :=
  ⟨⟨66819492441874, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66819492441874 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 7080502 (mod 8388608): B = 66820002049810 (mod 79164837199872), clock 43, endpoint 79462645598 + 94143178827 z. -/
def route1474 : Chain :=
  ⟨⟨66820002049810, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66820002049810 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 7080607 (mod 8388608): B = 66820992954130 (mod 79164837199872), clock 43, endpoint 79463823986 + 94143178827 z. -/
def route1475 : Chain :=
  ⟨⟨66820992954130, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66820992954130 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 7080640 (mod 8388608): B = 66821304381202 (mod 79164837199872), clock 43, endpoint 715177749026 + 847288609443 z. -/
def route1476 : Chain :=
  ⟨⟨66821304381202, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66821304381202 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 7080818 (mod 8388608): B = 66822984199954 (mod 79164837199872), clock 43, endpoint 79466191985 + 94143178827 z. -/
def route1477 : Chain :=
  ⟨⟨66822984199954, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66822984199954 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 7080918 (mod 8388608): B = 66823927918354 (mod 79164837199872), clock 43, endpoint 715205828324 + 847288609443 z. -/
def route1478 : Chain :=
  ⟨⟨66823927918354, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66823927918354 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 7080920 (mod 8388608): B = 66823946792722 (mod 79164837199872), clock 43, endpoint 79467336704 + 94143178827 z. -/
def route1479 : Chain :=
  ⟨⟨66823946792722, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66823946792722 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 7081121 (mod 8388608): B = 66825843666706 (mod 79164837199872), clock 43, endpoint 238408777424 + 282429536481 z. -/
def route1480 : Chain :=
  ⟨⟨66825843666706, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66825843666706 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 7081513 (mod 8388608): B = 66829543042834 (mod 79164837199872), clock 43, endpoint 79473991790 + 94143178827 z. -/
def route1481 : Chain :=
  ⟨⟨66829543042834, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66829543042834 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 7082279 (mod 8388608): B = 66836771925778 (mod 79164837199872), clock 43, endpoint 79482588410 + 94143178827 z. -/
def route1482 : Chain :=
  ⟨⟨66836771925778, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66836771925778 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 7082686 (mod 8388608): B = 66840612859666 (mod 79164837199872), clock 43, endpoint 26495718689 + 31381059609 z. -/
def route1483 : Chain :=
  ⟨⟨66840612859666, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66840612859666 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 7082922 (mod 8388608): B = 66842840035090 (mod 79164837199872), clock 43, endpoint 238469413898 + 282429536481 z. -/
def route1484 : Chain :=
  ⟨⟨66842840035090, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66842840035090 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 7083068 (mod 8388608): B = 66844217863954 (mod 79164837199872), clock 43, endpoint 715422988370 + 847288609443 z. -/
def route1485 : Chain :=
  ⟨⟨66844217863954, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66844217863954 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 7083534 (mod 8388608): B = 66848615591698 (mod 79164837199872), clock 43, endpoint 2146410169643 + 2541865828329 z. -/
def route1486 : Chain :=
  ⟨⟨66848615591698, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66848615591698 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 7085134 (mod 8388608): B = 66863715086098 (mod 79164837199872), clock 43, endpoint 79514629337 + 94143178827 z. -/
def route1487 : Chain :=
  ⟨⟨66863715086098, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66863715086098 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 7085319 (mod 8388608): B = 66865460965138 (mod 79164837199872), clock 43, endpoint 79516705544 + 94143178827 z. -/
def route1488 : Chain :=
  ⟨⟨66865460965138, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66865460965138 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 7085414 (mod 8388608): B = 66866357497618 (mod 79164837199872), clock 43, endpoint 79517771705 + 94143178827 z. -/
def route1489 : Chain :=
  ⟨⟨66866357497618, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66866357497618 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 7085876 (mod 8388608): B = 66870717476626 (mod 79164837199872), clock 43, endpoint 715706609492 + 847288609443 z. -/
def route1490 : Chain :=
  ⟨⟨66870717476626, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66870717476626 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 7086627 (mod 8388608): B = 66877804801810 (mod 79164837199872), clock 43, endpoint 715782464003 + 847288609443 z. -/
def route1491 : Chain :=
  ⟨⟨66877804801810, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66877804801810 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 7086943 (mod 8388608): B = 66880786951954 (mod 79164837199872), clock 43, endpoint 79534931276 + 94143178827 z. -/
def route1492 : Chain :=
  ⟨⟨66880786951954, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66880786951954 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 7087151 (mod 8388608): B = 66882749886226 (mod 79164837199872), clock 43, endpoint 26512421870 + 31381059609 z. -/
def route1493 : Chain :=
  ⟨⟨66882749886226, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66882749886226 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 7087849 (mod 8388608): B = 66889337040658 (mod 79164837199872), clock 43, endpoint 715905891722 + 847288609443 z. -/
def route1494 : Chain :=
  ⟨⟨66889337040658, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66889337040658 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 7088351 (mod 8388608): B = 66894074507026 (mod 79164837199872), clock 43, endpoint 238652198687 + 282429536481 z. -/
def route1495 : Chain :=
  ⟨⟨66894074507026, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66894074507026 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 7088452 (mod 8388608): B = 66895027662610 (mod 79164837199872), clock 43, endpoint 715966797530 + 847288609443 z. -/
def route1496 : Chain :=
  ⟨⟨66895027662610, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66895027662610 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 7088628 (mod 8388608): B = 66896688606994 (mod 79164837199872), clock 43, endpoint 2147953723058 + 2541865828329 z. -/
def route1497 : Chain :=
  ⟨⟨66896688606994, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66896688606994 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 7088675 (mod 8388608): B = 66897132154642 (mod 79164837199872), clock 43, endpoint 238663107191 + 282429536481 z. -/
def route1498 : Chain :=
  ⟨⟨66897132154642, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66897132154642 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 7088699 (mod 8388608): B = 66897358647058 (mod 79164837199872), clock 43, endpoint 2147975237063 + 2541865828329 z. -/
def route1499 : Chain :=
  ⟨⟨66897358647058, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66897358647058 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 7089066 (mod 8388608): B = 66900822093586 (mod 79164837199872), clock 43, endpoint 79558757156 + 94143178827 z. -/
def route1500 : Chain :=
  ⟨⟨66900822093586, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66900822093586 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 7089187 (mod 8388608): B = 66901963992850 (mod 79164837199872), clock 43, endpoint 716041035965 + 847288609443 z. -/
def route1501 : Chain :=
  ⟨⟨66901963992850, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66901963992850 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 7089360 (mod 8388608): B = 66903596625682 (mod 79164837199872), clock 43, endpoint 238686169925 + 282429536481 z. -/
def route1502 : Chain :=
  ⟨⟨66903596625682, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66903596625682 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 7089472 (mod 8388608): B = 66904653590290 (mod 79164837199872), clock 43, endpoint 26521104530 + 31381059609 z. -/
def route1503 : Chain :=
  ⟨⟨66904653590290, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66904653590290 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 7089623 (mod 8388608): B = 66906078605074 (mod 79164837199872), clock 43, endpoint 79565008223 + 94143178827 z. -/
def route1504 : Chain :=
  ⟨⟨66906078605074, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66906078605074 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 7089650 (mod 8388608): B = 66906333409042 (mod 79164837199872), clock 43, endpoint 238695933710 + 282429536481 z. -/
def route1505 : Chain :=
  ⟨⟨66906333409042, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66906333409042 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 7089883 (mod 8388608): B = 66908532272914 (mod 79164837199872), clock 43, endpoint 238703778407 + 282429536481 z. -/
def route1506 : Chain :=
  ⟨⟨66908532272914, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66908532272914 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 7090032 (mod 8388608): B = 66909938413330 (mod 79164837199872), clock 43, endpoint 2148379154741 + 2541865828329 z. -/
def route1507 : Chain :=
  ⟨⟨66909938413330, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66909938413330 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 7090131 (mod 8388608): B = 66910872694546 (mod 79164837199872), clock 43, endpoint 716136384377 + 847288609443 z. -/
def route1508 : Chain :=
  ⟨⟨66910872694546, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66910872694546 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 7090417 (mod 8388608): B = 66913571729170 (mod 79164837199872), clock 43, endpoint 26524639694 + 31381059609 z. -/
def route1509 : Chain :=
  ⟨⟨66913571729170, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66913571729170 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 7090599 (mod 8388608): B = 66915289296658 (mod 79164837199872), clock 43, endpoint 79575961619 + 94143178827 z. -/
def route1510 : Chain :=
  ⟨⟨66915289296658, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66915289296658 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 7090726 (mod 8388608): B = 66916487819026 (mod 79164837199872), clock 43, endpoint 26525795636 + 31381059609 z. -/
def route1511 : Chain :=
  ⟨⟨66916487819026, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66916487819026 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 7091032 (mod 8388608): B = 66919375597330 (mod 79164837199872), clock 43, endpoint 238742463197 + 282429536481 z. -/
def route1512 : Chain :=
  ⟨⟨66919375597330, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66919375597330 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 7091460 (mod 8388608): B = 66923414712082 (mod 79164837199872), clock 43, endpoint 238756873196 + 282429536481 z. -/
def route1513 : Chain :=
  ⟨⟨66923414712082, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66923414712082 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 7091839 (mod 8388608): B = 66926991404818 (mod 79164837199872), clock 43, endpoint 8843319758 + 10460353203 z. -/
def route1514 : Chain :=
  ⟨⟨66926991404818, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66926991404818 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 7092203 (mod 8388608): B = 66930426539794 (mod 79164837199872), clock 43, endpoint 79593962897 + 94143178827 z. -/
def route1515 : Chain :=
  ⟨⟨66930426539794, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66930426539794 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 7092397 (mod 8388608): B = 66932257353490 (mod 79164837199872), clock 43, endpoint 26532046703 + 31381059609 z. -/
def route1516 : Chain :=
  ⟨⟨66932257353490, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66932257353490 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 7092400 (mod 8388608): B = 66932285665042 (mod 79164837199872), clock 43, endpoint 238788521327 + 282429536481 z. -/
def route1517 : Chain :=
  ⟨⟨66932285665042, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66932285665042 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 7092788 (mod 8388608): B = 66935947292434 (mod 79164837199872), clock 43, endpoint 716404753793 + 847288609443 z. -/
def route1518 : Chain :=
  ⟨⟨66935947292434, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66935947292434 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 7092795 (mod 8388608): B = 66936013352722 (mod 79164837199872), clock 43, endpoint 79600606760 + 94143178827 z. -/
def route1519 : Chain :=
  ⟨⟨66936013352722, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66936013352722 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 7092824 (mod 8388608): B = 66936287031058 (mod 79164837199872), clock 43, endpoint 716408389964 + 847288609443 z. -/
def route1520 : Chain :=
  ⟨⟨66936287031058, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66936287031058 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 7093224 (mod 8388608): B = 66940061904658 (mod 79164837199872), clock 43, endpoint 238816263944 + 282429536481 z. -/
def route1521 : Chain :=
  ⟨⟨66940061904658, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66940061904658 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 7093294 (mod 8388608): B = 66940722507538 (mod 79164837199872), clock 43, endpoint 238818620720 + 282429536481 z. -/
def route1522 : Chain :=
  ⟨⟨66940722507538, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66940722507538 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 7093371 (mod 8388608): B = 66941449170706 (mod 79164837199872), clock 43, endpoint 26535690353 + 31381059609 z. -/
def route1523 : Chain :=
  ⟨⟨66941449170706, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66941449170706 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 7093377 (mod 8388608): B = 66941505793810 (mod 79164837199872), clock 43, endpoint 26535712799 + 31381059609 z. -/
def route1524 : Chain :=
  ⟨⟨66941505793810, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66941505793810 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 7093502 (mod 8388608): B = 66942685441810 (mod 79164837199872), clock 43, endpoint 2149430613392 + 2541865828329 z. -/
def route1525 : Chain :=
  ⟨⟨66942685441810, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66942685441810 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 7093858 (mod 8388608): B = 66946045079314 (mod 79164837199872), clock 43, endpoint 26537512178 + 31381059609 z. -/
def route1526 : Chain :=
  ⟨⟨66946045079314, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66946045079314 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 7094114 (mod 8388608): B = 66948460998418 (mod 79164837199872), clock 43, endpoint 79615409555 + 94143178827 z. -/
def route1527 : Chain :=
  ⟨⟨66948460998418, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66948460998418 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 7094443 (mod 8388608): B = 66951565831954 (mod 79164837199872), clock 43, endpoint 238857305510 + 282429536481 z. -/
def route1528 : Chain :=
  ⟨⟨66951565831954, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66951565831954 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 7094784 (mod 8388608): B = 66954783911698 (mod 79164837199872), clock 43, endpoint 716606359121 + 847288609443 z. -/
def route1529 : Chain :=
  ⟨⟨66954783911698, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66954783911698 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 7095192 (mod 8388608): B = 66958634282770 (mod 79164837199872), clock 43, endpoint 716647569032 + 847288609443 z. -/
def route1530 : Chain :=
  ⟨⟨66958634282770, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66958634282770 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 7095357 (mod 8388608): B = 66960191418130 (mod 79164837199872), clock 43, endpoint 26543119808 + 31381059609 z. -/
def route1531 : Chain :=
  ⟨⟨66960191418130, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66960191418130 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 7095504 (mod 8388608): B = 66961578684178 (mod 79164837199872), clock 43, endpoint 716679082487 + 847288609443 z. -/
def route1532 : Chain :=
  ⟨⟨66961578684178, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66961578684178 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 7095647 (mod 8388608): B = 66962928201490 (mod 79164837199872), clock 43, endpoint 79632614018 + 94143178827 z. -/
def route1533 : Chain :=
  ⟨⟨66962928201490, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66962928201490 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 7095750 (mod 8388608): B = 66963900231442 (mod 79164837199872), clock 43, endpoint 79633769960 + 94143178827 z. -/
def route1534 : Chain :=
  ⟨⟨66963900231442, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66963900231442 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 7096307 (mod 8388608): B = 66969156742930 (mod 79164837199872), clock 43, endpoint 79640021027 + 94143178827 z. -/
def route1535 : Chain :=
  ⟨⟨66969156742930, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66969156742930 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 7096585 (mod 8388608): B = 66971780280082 (mod 79164837199872), clock 43, endpoint 26547713651 + 31381059609 z. -/
def route1536 : Chain :=
  ⟨⟨66971780280082, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66971780280082 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 7096612 (mod 8388608): B = 66972035084050 (mod 79164837199872), clock 43, endpoint 238930331888 + 282429536481 z. -/
def route1537 : Chain :=
  ⟨⟨66972035084050, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66972035084050 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 7096647 (mod 8388608): B = 66972365385490 (mod 79164837199872), clock 43, endpoint 238931510276 + 282429536481 z. -/
def route1538 : Chain :=
  ⟨⟨66972365385490, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66972365385490 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 7096763 (mod 8388608): B = 66973460098834 (mod 79164837199872), clock 43, endpoint 238935415790 + 282429536481 z. -/
def route1539 : Chain :=
  ⟨⟨66973460098834, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66973460098834 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 7097552 (mod 8388608): B = 66980906037010 (mod 79164837199872), clock 43, endpoint 238961980019 + 282429536481 z. -/
def route1540 : Chain :=
  ⟨⟨66980906037010, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66980906037010 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 7097646 (mod 8388608): B = 66981793132306 (mod 79164837199872), clock 43, endpoint 238965144833 + 282429536481 z. -/
def route1541 : Chain :=
  ⟨⟨66981793132306, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66981793132306 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 7097726 (mod 8388608): B = 66982548107026 (mod 79164837199872), clock 43, endpoint 238967838290 + 282429536481 z. -/
def route1542 : Chain :=
  ⟨⟨66982548107026, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66982548107026 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 7097769 (mod 8388608): B = 66982953905938 (mod 79164837199872), clock 43, endpoint 26552142893 + 31381059609 z. -/
def route1543 : Chain :=
  ⟨⟨66982953905938, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66982953905938 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 7097951 (mod 8388608): B = 66984671473426 (mod 79164837199872), clock 43, endpoint 79658471216 + 94143178827 z. -/
def route1544 : Chain :=
  ⟨⟨66984671473426, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66984671473426 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 7098074 (mod 8388608): B = 66985832247058 (mod 79164837199872), clock 43, endpoint 8851094624 + 10460353203 z. -/
def route1545 : Chain :=
  ⟨⟨66985832247058, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66985832247058 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 7098351 (mod 8388608): B = 66988446347026 (mod 79164837199872), clock 43, endpoint 8851440035 + 10460353203 z. -/
def route1546 : Chain :=
  ⟨⟨66988446347026, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66988446347026 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 7098778 (mod 8388608): B = 66992476024594 (mod 79164837199872), clock 43, endpoint 79667752421 + 94143178827 z. -/
def route1547 : Chain :=
  ⟨⟨66992476024594, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66992476024594 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 7098795 (mod 8388608): B = 66992636456722 (mod 79164837199872), clock 43, endpoint 239003829623 + 282429536481 z. -/
def route1548 : Chain :=
  ⟨⟨66992636456722, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66992636456722 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 7099154 (mod 8388608): B = 66996024405778 (mod 79164837199872), clock 43, endpoint 26557324058 + 31381059609 z. -/
def route1549 : Chain :=
  ⟨⟨66996024405778, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66996024405778 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 7099229 (mod 8388608): B = 66996732194578 (mod 79164837199872), clock 43, endpoint 717055324895 + 847288609443 z. -/
def route1550 : Chain :=
  ⟨⟨66996732194578, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66996732194578 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 7099581 (mod 8388608): B = 67000054083346 (mod 79164837199872), clock 43, endpoint 79676764283 + 94143178827 z. -/
def route1551 : Chain :=
  ⟨⟨67000054083346, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67000054083346 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 7099613 (mod 8388608): B = 67000356073234 (mod 79164837199872), clock 43, endpoint 717094110692 + 847288609443 z. -/
def route1552 : Chain :=
  ⟨⟨67000356073234, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67000356073234 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 7099874 (mod 8388608): B = 67002819178258 (mod 79164837199872), clock 43, endpoint 239040157637 + 282429536481 z. -/
def route1553 : Chain :=
  ⟨⟨67002819178258, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67002819178258 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 7099931 (mod 8388608): B = 67003357097746 (mod 79164837199872), clock 43, endpoint 239042076725 + 282429536481 z. -/
def route1554 : Chain :=
  ⟨⟨67003357097746, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67003357097746 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 7100605 (mod 8388608): B = 67009717759762 (mod 79164837199872), clock 43, endpoint 239064769109 + 282429536481 z. -/
def route1555 : Chain :=
  ⟨⟨67009717759762, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67009717759762 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 7100883 (mod 8388608): B = 67012341296914 (mod 79164837199872), clock 43, endpoint 239074128875 + 282429536481 z. -/
def route1556 : Chain :=
  ⟨⟨67012341296914, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67012341296914 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 7101230 (mod 8388608): B = 67015615999762 (mod 79164837199872), clock 43, endpoint 2151772305734 + 2541865828329 z. -/
def route1557 : Chain :=
  ⟨⟨67015615999762, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67015615999762 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 7101309 (mod 8388608): B = 67016361537298 (mod 79164837199872), clock 43, endpoint 26565385727 + 31381059609 z. -/
def route1558 : Chain :=
  ⟨⟨67016361537298, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67016361537298 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 7101416 (mod 8388608): B = 67017371315986 (mod 79164837199872), clock 43, endpoint 239092074038 + 282429536481 z. -/
def route1559 : Chain :=
  ⟨⟨67017371315986, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67017371315986 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 7101456 (mod 8388608): B = 67017748803346 (mod 79164837199872), clock 43, endpoint 6455522360702 + 7625597484987 z. -/
def route1560 : Chain :=
  ⟨⟨67017748803346, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67017748803346 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 7102157 (mod 8388608): B = 67024364269330 (mod 79164837199872), clock 43, endpoint 79705674065 + 94143178827 z. -/
def route1561 : Chain :=
  ⟨⟨67024364269330, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67024364269330 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 7102219 (mod 8388608): B = 67024949374738 (mod 79164837199872), clock 43, endpoint 26568789959 + 31381059609 z. -/
def route1562 : Chain :=
  ⟨⟨67024949374738, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67024949374738 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 7102434 (mod 8388608): B = 67026978369298 (mod 79164837199872), clock 43, endpoint 79708782764 + 94143178827 z. -/
def route1563 : Chain :=
  ⟨⟨67026978369298, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67026978369298 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 7103133 (mod 8388608): B = 67033574960914 (mod 79164837199872), clock 43, endpoint 79716627461 + 94143178827 z. -/
def route1564 : Chain :=
  ⟨⟨67033574960914, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67033574960914 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 7103327 (mod 8388608): B = 67035405774610 (mod 79164837199872), clock 43, endpoint 26572934891 + 31381059609 z. -/
def route1565 : Chain :=
  ⟨⟨67035405774610, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67035405774610 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 7103466 (mod 8388608): B = 67036717543186 (mod 79164837199872), clock 43, endpoint 2952606098 + 3486784401 z. -/
def route1566 : Chain :=
  ⟨⟨67036717543186, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67036717543186 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 7103582 (mod 8388608): B = 67037812256530 (mod 79164837199872), clock 43, endpoint 79721666471 + 94143178827 z. -/
def route1567 : Chain :=
  ⟨⟨67037812256530, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67037812256530 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 7103598 (mod 8388608): B = 67037963251474 (mod 79164837199872), clock 43, endpoint 239165538104 + 282429536481 z. -/
def route1568 : Chain :=
  ⟨⟨67037963251474, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67037963251474 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 7104167 (mod 8388608): B = 67043333009170 (mod 79164837199872), clock 43, endpoint 26576077259 + 31381059609 z. -/
def route1569 : Chain :=
  ⟨⟨67043333009170, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67043333009170 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 7104526 (mod 8388608): B = 67046720958226 (mod 79164837199872), clock 43, endpoint 239196782216 + 282429536481 z. -/
def route1570 : Chain :=
  ⟨⟨67046720958226, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67046720958226 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 7104735 (mod 8388608): B = 67048693329682 (mod 79164837199872), clock 43, endpoint 239203818875 + 282429536481 z. -/
def route1571 : Chain :=
  ⟨⟨67048693329682, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67048693329682 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 7104766 (mod 8388608): B = 67048985882386 (mod 79164837199872), clock 43, endpoint 79734954197 + 94143178827 z. -/
def route1572 : Chain :=
  ⟨⟨67048985882386, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67048985882386 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 7104887 (mod 8388608): B = 67050127781650 (mod 79164837199872), clock 43, endpoint 239208936446 + 282429536481 z. -/
def route1573 : Chain :=
  ⟨⟨67050127781650, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67050127781650 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 7105374 (mod 8388608): B = 67054723690258 (mod 79164837199872), clock 43, endpoint 239225332871 + 282429536481 z. -/
def route1574 : Chain :=
  ⟨⟨67054723690258, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67054723690258 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 7105564 (mod 8388608): B = 67056516755218 (mod 79164837199872), clock 43, endpoint 717695189498 + 847288609443 z. -/
def route1575 : Chain :=
  ⟨⟨67056516755218, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67056516755218 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 7105796 (mod 8388608): B = 67058706181906 (mod 79164837199872), clock 43, endpoint 717718622582 + 847288609443 z. -/
def route1576 : Chain :=
  ⟨⟨67058706181906, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67058706181906 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 7105810 (mod 8388608): B = 67058838302482 (mod 79164837199872), clock 43, endpoint 717720036653 + 847288609443 z. -/
def route1577 : Chain :=
  ⟨⟨67058838302482, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67058838302482 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 7105859 (mod 8388608): B = 67059300724498 (mod 79164837199872), clock 43, endpoint 717724985876 + 847288609443 z. -/
def route1578 : Chain :=
  ⟨⟨67059300724498, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67059300724498 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 7106077 (mod 8388608): B = 67061358030610 (mod 79164837199872), clock 43, endpoint 26583222404 + 31381059609 z. -/
def route1579 : Chain :=
  ⟨⟨67061358030610, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67061358030610 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 7106290 (mod 8388608): B = 67063368150802 (mod 79164837199872), clock 43, endpoint 239256172964 + 282429536481 z. -/
def route1580 : Chain :=
  ⟨⟨67063368150802, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67063368150802 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 7106590 (mod 8388608): B = 67066199306002 (mod 79164837199872), clock 43, endpoint 717798820292 + 847288609443 z. -/
def route1581 : Chain :=
  ⟨⟨67066199306002, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67066199306002 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 7106599 (mod 8388608): B = 67066284240658 (mod 79164837199872), clock 43, endpoint 26585175161 + 31381059609 z. -/
def route1582 : Chain :=
  ⟨⟨67066284240658, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67066284240658 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 7106783 (mod 8388608): B = 67068020682514 (mod 79164837199872), clock 43, endpoint 717818314196 + 847288609443 z. -/
def route1583 : Chain :=
  ⟨⟨67068020682514, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67068020682514 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 7106820 (mod 8388608): B = 67068369858322 (mod 79164837199872), clock 43, endpoint 79758005708 + 94143178827 z. -/
def route1584 : Chain :=
  ⟨⟨67068369858322, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67068369858322 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 7107184 (mod 8388608): B = 67071804993298 (mod 79164837199872), clock 43, endpoint 239286272357 + 282429536481 z. -/
def route1585 : Chain :=
  ⟨⟨67071804993298, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67071804993298 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 7107294 (mod 8388608): B = 67072843083538 (mod 79164837199872), clock 43, endpoint 717869927582 + 847288609443 z. -/
def route1586 : Chain :=
  ⟨⟨67072843083538, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67072843083538 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 7108003 (mod 8388608): B = 67079534046994 (mod 79164837199872), clock 43, endpoint 79771282211 + 94143178827 z. -/
def route1587 : Chain :=
  ⟨⟨67079534046994, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67079534046994 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 7108038 (mod 8388608): B = 67079864348434 (mod 79164837199872), clock 43, endpoint 79771675007 + 94143178827 z. -/
def route1588 : Chain :=
  ⟨⟨67079864348434, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67079864348434 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 7108350 (mod 8388608): B = 67082808749842 (mod 79164837199872), clock 43, endpoint 717976588520 + 847288609443 z. -/
def route1589 : Chain :=
  ⟨⟨67082808749842, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67082808749842 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 7108522 (mod 8388608): B = 67084431945490 (mod 79164837199872), clock 43, endpoint 239331320441 + 282429536481 z. -/
def route1590 : Chain :=
  ⟨⟨67084431945490, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67084431945490 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 7108526 (mod 8388608): B = 67084469694226 (mod 79164837199872), clock 43, endpoint 79777151705 + 94143178827 z. -/
def route1591 : Chain :=
  ⟨⟨67084469694226, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67084469694226 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 7108842 (mod 8388608): B = 67087451844370 (mod 79164837199872), clock 43, endpoint 79780698092 + 94143178827 z. -/
def route1592 : Chain :=
  ⟨⟨67087451844370, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67087451844370 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 7108941 (mod 8388608): B = 67088386125586 (mod 79164837199872), clock 43, endpoint 26593936382 + 31381059609 z. -/
def route1593 : Chain :=
  ⟨⟨67088386125586, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67088386125586 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 7108942 (mod 8388608): B = 67088395562770 (mod 79164837199872), clock 43, endpoint 718036383287 + 847288609443 z. -/
def route1594 : Chain :=
  ⟨⟨67088395562770, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67088395562770 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 7109047 (mod 8388608): B = 67089386467090 (mod 79164837199872), clock 43, endpoint 718046988779 + 847288609443 z. -/
def route1595 : Chain :=
  ⟨⟨67089386467090, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67089386467090 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 7109134 (mod 8388608): B = 67090207502098 (mod 79164837199872), clock 43, endpoint 718055776181 + 847288609443 z. -/
def route1596 : Chain :=
  ⟨⟨67090207502098, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67090207502098 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 7109342 (mod 8388608): B = 67092170436370 (mod 79164837199872), clock 43, endpoint 239358928385 + 282429536481 z. -/
def route1597 : Chain :=
  ⟨⟨67092170436370, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67092170436370 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 7109660 (mod 8388608): B = 67095171460882 (mod 79164837199872), clock 43, endpoint 718108904639 + 847288609443 z. -/
def route1598 : Chain :=
  ⟨⟨67095171460882, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67095171460882 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 7109830 (mod 8388608): B = 67096775782162 (mod 79164837199872), clock 43, endpoint 239375358479 + 282429536481 z. -/
def route1599 : Chain :=
  ⟨⟨67096775782162, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67096775782162 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 7109887 (mod 8388608): B = 67097313701650 (mod 79164837199872), clock 43, endpoint 79792425857 + 94143178827 z. -/
def route1600 : Chain :=
  ⟨⟨67097313701650, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67097313701650 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 7109923 (mod 8388608): B = 67097653440274 (mod 79164837199872), clock 43, endpoint 718135468868 + 847288609443 z. -/
def route1601 : Chain :=
  ⟨⟨67097653440274, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67097653440274 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 7109934 (mod 8388608): B = 67097757249298 (mod 79164837199872), clock 43, endpoint 239378859974 + 282429536481 z. -/
def route1602 : Chain :=
  ⟨⟨67097757249298, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67097757249298 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 7110186 (mod 8388608): B = 67100135419666 (mod 79164837199872), clock 43, endpoint 26598593819 + 31381059609 z. -/
def route1603 : Chain :=
  ⟨⟨67100135419666, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67100135419666 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 7110745 (mod 8388608): B = 67105410805522 (mod 79164837199872), clock 43, endpoint 8866894997 + 10460353203 z. -/
def route1604 : Chain :=
  ⟨⟨67105410805522, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67105410805522 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 7111279 (mod 8388608): B = 67110450261778 (mod 79164837199872), clock 43, endpoint 8867560880 + 10460353203 z. -/
def route1605 : Chain :=
  ⟨⟨67110450261778, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67110450261778 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 7111763 (mod 8388608): B = 67115017858834 (mod 79164837199872), clock 43, endpoint 79813479719 + 94143178827 z. -/
def route1606 : Chain :=
  ⟨⟨67115017858834, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67115017858834 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 7111790 (mod 8388608): B = 67115272662802 (mod 79164837199872), clock 43, endpoint 239441348198 + 282429536481 z. -/
def route1607 : Chain :=
  ⟨⟨67115272662802, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67115272662802 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 7111930 (mod 8388608): B = 67116593868562 (mod 79164837199872), clock 43, endpoint 26605117973 + 31381059609 z. -/
def route1608 : Chain :=
  ⟨⟨67116593868562, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67116593868562 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 7112320 (mod 8388608): B = 67120274370322 (mod 79164837199872), clock 43, endpoint 79819730786 + 94143178827 z. -/
def route1609 : Chain :=
  ⟨⟨67120274370322, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67120274370322 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 7112493 (mod 8388608): B = 67121907003154 (mod 79164837199872), clock 43, endpoint 26607224108 + 31381059609 z. -/
def route1610 : Chain :=
  ⟨⟨67121907003154, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67121907003154 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 7112820 (mod 8388608): B = 67124992962322 (mod 79164837199872), clock 43, endpoint 718428079406 + 847288609443 z. -/
def route1611 : Chain :=
  ⟨⟨67124992962322, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67124992962322 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 7112877 (mod 8388608): B = 67125530881810 (mod 79164837199872), clock 43, endpoint 79825981853 + 94143178827 z. -/
def route1612 : Chain :=
  ⟨⟨67125530881810, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67125530881810 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 7112979 (mod 8388608): B = 67126493474578 (mod 79164837199872), clock 43, endpoint 718444139150 + 847288609443 z. -/
def route1613 : Chain :=
  ⟨⟨67126493474578, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67126493474578 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 7113171 (mod 8388608): B = 67128305413906 (mod 79164837199872), clock 43, endpoint 239487844016 + 282429536481 z. -/
def route1614 : Chain :=
  ⟨⟨67128305413906, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67128305413906 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 7113210 (mod 8388608): B = 67128673464082 (mod 79164837199872), clock 43, endpoint 239489157080 + 282429536481 z. -/
def route1615 : Chain :=
  ⟨⟨67128673464082, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67128673464082 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 7113821 (mod 8388608): B = 67134439583506 (mod 79164837199872), clock 43, endpoint 79836576122 + 94143178827 z. -/
def route1616 : Chain :=
  ⟨⟨67134439583506, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67134439583506 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 7114722 (mod 8388608): B = 67142942486290 (mod 79164837199872), clock 43, endpoint 79846687811 + 94143178827 z. -/
def route1617 : Chain :=
  ⟨⟨67142942486290, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67142942486290 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 7115172 (mod 8388608): B = 67147189219090 (mod 79164837199872), clock 43, endpoint 718665642398 + 847288609443 z. -/
def route1618 : Chain :=
  ⟨⟨67147189219090, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67147189219090 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 7115592 (mod 8388608): B = 67151152836370 (mod 79164837199872), clock 43, endpoint 79856451596 + 94143178827 z. -/
def route1619 : Chain :=
  ⟨⟨67151152836370, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67151152836370 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 7116321 (mod 8388608): B = 67158032543506 (mod 79164837199872), clock 43, endpoint 718781696768 + 847288609443 z. -/
def route1620 : Chain :=
  ⟨⟨67158032543506, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67158032543506 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 7116673 (mod 8388608): B = 67161354432274 (mod 79164837199872), clock 43, endpoint 79868583380 + 94143178827 z. -/
def route1621 : Chain :=
  ⟨⟨67161354432274, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67161354432274 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 7116846 (mod 8388608): B = 67162987065106 (mod 79164837199872), clock 43, endpoint 79870524914 + 94143178827 z. -/
def route1622 : Chain :=
  ⟨⟨67162987065106, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67162987065106 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 7117039 (mod 8388608): B = 67164808441618 (mod 79164837199872), clock 43, endpoint 239618072711 + 282429536481 z. -/
def route1623 : Chain :=
  ⟨⟨67164808441618, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67164808441618 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 7117230 (mod 8388608): B = 67166610943762 (mod 79164837199872), clock 43, endpoint 79874834447 + 94143178827 z. -/
def route1624 : Chain :=
  ⟨⟨67166610943762, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67166610943762 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 7117545 (mod 8388608): B = 67169583656722 (mod 79164837199872), clock 43, endpoint 79878369611 + 94143178827 z. -/
def route1625 : Chain :=
  ⟨⟨67169583656722, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67169583656722 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 7117739 (mod 8388608): B = 67171414470418 (mod 79164837199872), clock 43, endpoint 26626848941 + 31381059609 z. -/
def route1626 : Chain :=
  ⟨⟨67171414470418, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67171414470418 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 7117784 (mod 8388608): B = 67171839143698 (mod 79164837199872), clock 43, endpoint 718929466607 + 847288609443 z. -/
def route1627 : Chain :=
  ⟨⟨67171839143698, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67171839143698 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 7117927 (mod 8388608): B = 67173188661010 (mod 79164837199872), clock 43, endpoint 718943910284 + 847288609443 z. -/
def route1628 : Chain :=
  ⟨⟨67173188661010, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67173188661010 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 7118207 (mod 8388608): B = 67175831072530 (mod 79164837199872), clock 43, endpoint 239657397194 + 282429536481 z. -/
def route1629 : Chain :=
  ⟨⟨67175831072530, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67175831072530 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 7118288 (mod 8388608): B = 67176595484434 (mod 79164837199872), clock 43, endpoint 239660124320 + 282429536481 z. -/
def route1630 : Chain :=
  ⟨⟨67176595484434, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67176595484434 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 7118752 (mod 8388608): B = 67180974337810 (mod 79164837199872), clock 43, endpoint 239675746376 + 282429536481 z. -/
def route1631 : Chain :=
  ⟨⟨67180974337810, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67180974337810 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 7118868 (mod 8388608): B = 67182069051154 (mod 79164837199872), clock 43, endpoint 239679651890 + 282429536481 z. -/
def route1632 : Chain :=
  ⟨⟨67182069051154, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67182069051154 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 7119268 (mod 8388608): B = 67185843924754 (mod 79164837199872), clock 43, endpoint 719079357539 + 847288609443 z. -/
def route1633 : Chain :=
  ⟨⟨67185843924754, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67185843924754 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 7119280 (mod 8388608): B = 67185957170962 (mod 79164837199872), clock 43, endpoint 719080569596 + 847288609443 z. -/
def route1634 : Chain :=
  ⟨⟨67185957170962, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67185957170962 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 7119407 (mod 8388608): B = 67187155693330 (mod 79164837199872), clock 43, endpoint 239697799067 + 282429536481 z. -/
def route1635 : Chain :=
  ⟨⟨67187155693330, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67187155693330 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 7119460 (mod 8388608): B = 67187655864082 (mod 79164837199872), clock 43, endpoint 239699583479 + 282429536481 z. -/
def route1636 : Chain :=
  ⟨⟨67187655864082, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67187655864082 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 7119620 (mod 8388608): B = 67189165813522 (mod 79164837199872), clock 43, endpoint 719114911184 + 847288609443 z. -/
def route1637 : Chain :=
  ⟨⟨67189165813522, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67189165813522 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 7119890 (mod 8388608): B = 67191713853202 (mod 79164837199872), clock 43, endpoint 239714060816 + 282429536481 z. -/
def route1638 : Chain :=
  ⟨⟨67191713853202, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67191713853202 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 7120017 (mod 8388608): B = 67192912375570 (mod 79164837199872), clock 43, endpoint 239718336680 + 282429536481 z. -/
def route1639 : Chain :=
  ⟨⟨67192912375570, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67192912375570 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 7120018 (mod 8388608): B = 67192921812754 (mod 79164837199872), clock 43, endpoint 79906123451 + 94143178827 z. -/
def route1640 : Chain :=
  ⟨⟨67192921812754, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67192921812754 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 7120083 (mod 8388608): B = 67193535229714 (mod 79164837199872), clock 43, endpoint 79906852928 + 94143178827 z. -/
def route1641 : Chain :=
  ⟨⟨67193535229714, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67193535229714 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 7120775 (mod 8388608): B = 67200065761042 (mod 79164837199872), clock 43, endpoint 239743857194 + 282429536481 z. -/
def route1642 : Chain :=
  ⟨⟨67200065761042, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67200065761042 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 7121094 (mod 8388608): B = 67203076222738 (mod 79164837199872), clock 43, endpoint 79918199120 + 94143178827 z. -/
def route1643 : Chain :=
  ⟨⟨67203076222738, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67203076222738 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 7121197 (mod 8388608): B = 67204048252690 (mod 79164837199872), clock 43, endpoint 79919355062 + 94143178827 z. -/
def route1644 : Chain :=
  ⟨⟨67204048252690, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67204048252690 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 7121264 (mod 8388608): B = 67204680544018 (mod 79164837199872), clock 43, endpoint 719280962867 + 847288609443 z. -/
def route1645 : Chain :=
  ⟨⟨67204680544018, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67204680544018 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 7121325 (mod 8388608): B = 67205256212242 (mod 79164837199872), clock 43, endpoint 8880087953 + 10460353203 z. -/
def route1646 : Chain :=
  ⟨⟨67205256212242, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67205256212242 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 7121363 (mod 8388608): B = 67205614825234 (mod 79164837199872), clock 43, endpoint 239763654110 + 282429536481 z. -/
def route1647 : Chain :=
  ⟨⟨67205614825234, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67205614825234 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 7121917 (mod 8388608): B = 67210843025170 (mod 79164837199872), clock 43, endpoint 8880826160 + 10460353203 z. -/
def route1648 : Chain :=
  ⟨⟨67210843025170, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67210843025170 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 7122118 (mod 8388608): B = 67212739899154 (mod 79164837199872), clock 43, endpoint 239789073620 + 282429536481 z. -/
def route1649 : Chain :=
  ⟨⟨67212739899154, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67212739899154 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 7122241 (mod 8388608): B = 67213900672786 (mod 79164837199872), clock 43, endpoint 79931071604 + 94143178827 z. -/
def route1650 : Chain :=
  ⟨⟨67213900672786, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67213900672786 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 7122475 (mod 8388608): B = 67216108973842 (mod 79164837199872), clock 43, endpoint 26644565909 + 31381059609 z. -/
def route1651 : Chain :=
  ⟨⟨67216108973842, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67216108973842 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 7122664 (mod 8388608): B = 67217892601618 (mod 79164837199872), clock 43, endpoint 719422369409 + 847288609443 z. -/
def route1652 : Chain :=
  ⟨⟨67217892601618, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67217892601618 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 7123132 (mod 8388608): B = 67222309203730 (mod 79164837199872), clock 43, endpoint 719469639596 + 847288609443 z. -/
def route1653 : Chain :=
  ⟨⟨67222309203730, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67222309203730 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 7123277 (mod 8388608): B = 67223677595410 (mod 79164837199872), clock 43, endpoint 26647566122 + 31381059609 z. -/
def route1654 : Chain :=
  ⟨⟨67223677595410, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67223677595410 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 7123844 (mod 8388608): B = 67229028478738 (mod 79164837199872), clock 43, endpoint 79949061659 + 94143178827 z. -/
def route1655 : Chain :=
  ⟨⟨67229028478738, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67229028478738 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 7124041 (mod 8388608): B = 67230887603986 (mod 79164837199872), clock 43, endpoint 26650424180 + 31381059609 z. -/
def route1656 : Chain :=
  ⟨⟨67230887603986, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67230887603986 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 7124456 (mod 8388608): B = 67234804035346 (mod 79164837199872), clock 43, endpoint 719603369783 + 847288609443 z. -/
def route1657 : Chain :=
  ⟨⟨67234804035346, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67234804035346 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 7124477 (mod 8388608): B = 67235002216210 (mod 79164837199872), clock 43, endpoint 79956165656 + 94143178827 z. -/
def route1658 : Chain :=
  ⟨⟨67235002216210, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67235002216210 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 7124513 (mod 8388608): B = 67235341954834 (mod 79164837199872), clock 43, endpoint 719609127050 + 847288609443 z. -/
def route1659 : Chain :=
  ⟨⟨67235341954834, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67235341954834 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 7124868 (mod 8388608): B = 67238692155154 (mod 79164837199872), clock 43, endpoint 239881661237 + 282429536481 z. -/
def route1660 : Chain :=
  ⟨⟨67238692155154, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67238692155154 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 7124953 (mod 8388608): B = 67239494315794 (mod 79164837199872), clock 43, endpoint 8884611965 + 10460353203 z. -/
def route1661 : Chain :=
  ⟨⟨67239494315794, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67239494315794 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 7125193 (mod 8388608): B = 67241759239954 (mod 79164837199872), clock 43, endpoint 239892603410 + 282429536481 z. -/
def route1662 : Chain :=
  ⟨⟨67241759239954, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67241759239954 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 7125346 (mod 8388608): B = 67243203129106 (mod 79164837199872), clock 43, endpoint 79965918218 + 94143178827 z. -/
def route1663 : Chain :=
  ⟨⟨67243203129106, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67243203129106 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 7125360 (mod 8388608): B = 67243335249682 (mod 79164837199872), clock 43, endpoint 719694678008 + 847288609443 z. -/
def route1664 : Chain :=
  ⟨⟨67243335249682, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67243335249682 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 7125625 (mod 8388608): B = 67245836103442 (mod 79164837199872), clock 43, endpoint 2961816644 + 3486784401 z. -/
def route1665 : Chain :=
  ⟨⟨67245836103442, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67245836103442 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 7126473 (mod 8388608): B = 67253838835474 (mod 79164837199872), clock 43, endpoint 239935698740 + 282429536481 z. -/
def route1666 : Chain :=
  ⟨⟨67253838835474, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67253838835474 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 7126504 (mod 8388608): B = 67254131388178 (mod 79164837199872), clock 43, endpoint 239936742452 + 282429536481 z. -/
def route1667 : Chain :=
  ⟨⟨67254131388178, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67254131388178 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 7127256 (mod 8388608): B = 67261228150546 (mod 79164837199872), clock 43, endpoint 79987353653 + 94143178827 z. -/
def route1668 : Chain :=
  ⟨⟨67261228150546, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67261228150546 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 7127420 (mod 8388608): B = 67262775848722 (mod 79164837199872), clock 43, endpoint 239967582545 + 282429536481 z. -/
def route1669 : Chain :=
  ⟨⟨67262775848722, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67262775848722 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 7128176 (mod 8388608): B = 67269910359826 (mod 79164837199872), clock 43, endpoint 239993035724 + 282429536481 z. -/
def route1670 : Chain :=
  ⟨⟨67269910359826, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67269910359826 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 7128662 (mod 8388608): B = 67274496831250 (mod 79164837199872), clock 43, endpoint 240009398480 + 282429536481 z. -/
def route1671 : Chain :=
  ⟨⟨67274496831250, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67274496831250 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 7129238 (mod 8388608): B = 67279932649234 (mod 79164837199872), clock 43, endpoint 80009597126 + 94143178827 z. -/
def route1672 : Chain :=
  ⟨⟨67279932649234, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67279932649234 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 7129289 (mod 8388608): B = 67280413945618 (mod 79164837199872), clock 43, endpoint 240030508457 + 282429536481 z. -/
def route1673 : Chain :=
  ⟨⟨67280413945618, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67280413945618 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 7129552 (mod 8388608): B = 67282895925010 (mod 79164837199872), clock 43, endpoint 80013121067 + 94143178827 z. -/
def route1674 : Chain :=
  ⟨⟨67282895925010, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67282895925010 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 7129811 (mod 8388608): B = 67285340155666 (mod 79164837199872), clock 43, endpoint 240048083270 + 282429536481 z. -/
def route1675 : Chain :=
  ⟨⟨67285340155666, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67285340155666 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 7129936 (mod 8388608): B = 67286519803666 (mod 79164837199872), clock 43, endpoint 80017430600 + 94143178827 z. -/
def route1676 : Chain :=
  ⟨⟨67286519803666, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67286519803666 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 7130215 (mod 8388608): B = 67289152778002 (mod 79164837199872), clock 43, endpoint 26673520583 + 31381059609 z. -/
def route1677 : Chain :=
  ⟨⟨67289152778002, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67289152778002 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 7130310 (mod 8388608): B = 67290049310482 (mod 79164837199872), clock 43, endpoint 240064883714 + 282429536481 z. -/
def route1678 : Chain :=
  ⟨⟨67290049310482, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67290049310482 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 7130960 (mod 8388608): B = 67296183480082 (mod 79164837199872), clock 43, endpoint 240086768060 + 282429536481 z. -/
def route1679 : Chain :=
  ⟨⟨67296183480082, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67296183480082 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 7131255 (mod 8388608): B = 67298967449362 (mod 79164837199872), clock 43, endpoint 720290100557 + 847288609443 z. -/
def route1680 : Chain :=
  ⟨⟨67298967449362, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67298967449362 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 7131876 (mod 8388608): B = 67304827940626 (mod 79164837199872), clock 43, endpoint 240117608153 + 282429536481 z. -/
def route1681 : Chain :=
  ⟨⟨67304827940626, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67304827940626 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 7132737 (mod 8388608): B = 67312953356050 (mod 79164837199872), clock 43, endpoint 240146596496 + 282429536481 z. -/
def route1682 : Chain :=
  ⟨⟨67312953356050, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67312953356050 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 7132861 (mod 8388608): B = 67314123566866 (mod 79164837199872), clock 43, endpoint 80050257119 + 94143178827 z. -/
def route1683 : Chain :=
  ⟨⟨67314123566866, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67314123566866 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 7132961 (mod 8388608): B = 67315067285266 (mod 79164837199872), clock 43, endpoint 720462414530 + 847288609443 z. -/
def route1684 : Chain :=
  ⟨⟨67315067285266, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67315067285266 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 7133281 (mod 8388608): B = 67318087184146 (mod 79164837199872), clock 43, endpoint 80054970671 + 94143178827 z. -/
def route1685 : Chain :=
  ⟨⟨67318087184146, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67318087184146 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 7133319 (mod 8388608): B = 67318445797138 (mod 79164837199872), clock 43, endpoint 80055397136 + 94143178827 z. -/
def route1686 : Chain :=
  ⟨⟨67318445797138, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67318445797138 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 7133370 (mod 8388608): B = 67318927093522 (mod 79164837199872), clock 43, endpoint 26685323165 + 31381059609 z. -/
def route1687 : Chain :=
  ⟨⟨67318927093522, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67318927093522 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 7133476 (mod 8388608): B = 67319927435026 (mod 79164837199872), clock 43, endpoint 720514431935 + 847288609443 z. -/
def route1688 : Chain :=
  ⟨⟨67319927435026, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67319927435026 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 7133659 (mod 8388608): B = 67321654439698 (mod 79164837199872), clock 43, endpoint 80059212866 + 94143178827 z. -/
def route1689 : Chain :=
  ⟨⟨67321654439698, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67321654439698 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 7133885 (mod 8388608): B = 67323787243282 (mod 79164837199872), clock 43, endpoint 240185247617 + 282429536481 z. -/
def route1690 : Chain :=
  ⟨⟨67323787243282, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67323787243282 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 7134685 (mod 8388608): B = 67331336990482 (mod 79164837199872), clock 43, endpoint 2161909639766 + 2541865828329 z. -/
def route1691 : Chain :=
  ⟨⟨67331336990482, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67331336990482 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 7134998 (mod 8388608): B = 67334290829074 (mod 79164837199872), clock 43, endpoint 240222720350 + 282429536481 z. -/
def route1692 : Chain :=
  ⟨⟨67334290829074, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67334290829074 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 7135146 (mod 8388608): B = 67335687532306 (mod 79164837199872), clock 43, endpoint 26691967028 + 31381059609 z. -/
def route1693 : Chain :=
  ⟨⟨67335687532306, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67335687532306 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 7135330 (mod 8388608): B = 67337423974162 (mod 79164837199872), clock 43, endpoint 80077966067 + 94143178827 z. -/
def route1694 : Chain :=
  ⟨⟨67337423974162, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67337423974162 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 7135346 (mod 8388608): B = 67337574969106 (mod 79164837199872), clock 43, endpoint 240234436892 + 282429536481 z. -/
def route1695 : Chain :=
  ⟨⟨67337574969106, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67337574969106 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 7135363 (mod 8388608): B = 67337735401234 (mod 79164837199872), clock 43, endpoint 720705027755 + 847288609443 z. -/
def route1696 : Chain :=
  ⟨⟨67337735401234, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67337735401234 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 7135504 (mod 8388608): B = 67339066044178 (mod 79164837199872), clock 43, endpoint 80079918824 + 94143178827 z. -/
def route1697 : Chain :=
  ⟨⟨67339066044178, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67339066044178 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 7135676 (mod 8388608): B = 67340689239826 (mod 79164837199872), clock 43, endpoint 720736642217 + 847288609443 z. -/
def route1698 : Chain :=
  ⟨⟨67340689239826, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67340689239826 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 7136052 (mod 8388608): B = 67344237621010 (mod 79164837199872), clock 43, endpoint 720774619973 + 847288609443 z. -/
def route1699 : Chain :=
  ⟨⟨67344237621010, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67344237621010 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 7136718 (mod 8388608): B = 67350522785554 (mod 79164837199872), clock 43, endpoint 26697847745 + 31381059609 z. -/
def route1700 : Chain :=
  ⟨⟨67350522785554, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67350522785554 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 7136827 (mod 8388608): B = 67351551438610 (mod 79164837199872), clock 43, endpoint 80094766511 + 94143178827 z. -/
def route1701 : Chain :=
  ⟨⟨67351551438610, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67351551438610 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 7136862 (mod 8388608): B = 67351881740050 (mod 79164837199872), clock 43, endpoint 80095159307 + 94143178827 z. -/
def route1702 : Chain :=
  ⟨⟨67351881740050, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67351881740050 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 7137057 (mod 8388608): B = 67353721990930 (mod 79164837199872), clock 43, endpoint 720876129671 + 847288609443 z. -/
def route1703 : Chain :=
  ⟨⟨67353721990930, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67353721990930 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 7138291 (mod 8388608): B = 67365367475986 (mod 79164837199872), clock 43, endpoint 80111196605 + 94143178827 z. -/
def route1704 : Chain :=
  ⟨⟨67365367475986, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67365367475986 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 7138383 (mod 8388608): B = 67366235696914 (mod 79164837199872), clock 43, endpoint 26704076366 + 31381059609 z. -/
def route1705 : Chain :=
  ⟨⟨67366235696914, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67366235696914 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 7138688 (mod 8388608): B = 67369114038034 (mod 79164837199872), clock 43, endpoint 240346956098 + 282429536481 z. -/
def route1706 : Chain :=
  ⟨⟨67369114038034, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67369114038034 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 7138951 (mod 8388608): B = 67371596017426 (mod 79164837199872), clock 43, endpoint 80118603614 + 94143178827 z. -/
def route1707 : Chain :=
  ⟨⟨67371596017426, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67371596017426 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 7139060 (mod 8388608): B = 67372624670482 (mod 79164837199872), clock 43, endpoint 721078442030 + 847288609443 z. -/
def route1708 : Chain :=
  ⟨⟨67372624670482, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67372624670482 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 7139106 (mod 8388608): B = 67373058780946 (mod 79164837199872), clock 43, endpoint 2163249264746 + 2541865828329 z. -/
def route1709 : Chain :=
  ⟨⟨67373058780946, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67373058780946 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 7139357 (mod 8388608): B = 67375427514130 (mod 79164837199872), clock 43, endpoint 26707720016 + 31381059609 z. -/
def route1710 : Chain :=
  ⟨⟨67375427514130, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67375427514130 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 7140169 (mod 8388608): B = 67383090507538 (mod 79164837199872), clock 43, endpoint 80132272913 + 94143178827 z. -/
def route1711 : Chain :=
  ⟨⟨67383090507538, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67383090507538 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 7140541 (mod 8388608): B = 67386601139986 (mod 79164837199872), clock 43, endpoint 26712149258 + 31381059609 z. -/
def route1712 : Chain :=
  ⟨⟨67386601139986, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67386601139986 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 7140557 (mod 8388608): B = 67386752134930 (mod 79164837199872), clock 43, endpoint 80136627338 + 94143178827 z. -/
def route1713 : Chain :=
  ⟨⟨67386752134930, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67386752134930 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 7140751 (mod 8388608): B = 67388582948626 (mod 79164837199872), clock 43, endpoint 26712934850 + 31381059609 z. -/
def route1714 : Chain :=
  ⟨⟨67388582948626, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67388582948626 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 7140824 (mod 8388608): B = 67389271863058 (mod 79164837199872), clock 43, endpoint 26713207937 + 31381059609 z. -/
def route1715 : Chain :=
  ⟨⟨67389271863058, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67389271863058 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 7141806 (mod 8388608): B = 67398539177746 (mod 79164837199872), clock 43, endpoint 80150644541 + 94143178827 z. -/
def route1716 : Chain :=
  ⟨⟨67398539177746, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67398539177746 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 7141840 (mod 8388608): B = 67398860042002 (mod 79164837199872), clock 43, endpoint 80151026114 + 94143178827 z. -/
def route1717 : Chain :=
  ⟨⟨67398860042002, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67398860042002 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 7142119 (mod 8388608): B = 67401493016338 (mod 79164837199872), clock 43, endpoint 80154157259 + 94143178827 z. -/
def route1718 : Chain :=
  ⟨⟨67401493016338, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67401493016338 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 7143202 (mod 8388608): B = 67411713486610 (mod 79164837199872), clock 43, endpoint 80166311489 + 94143178827 z. -/
def route1719 : Chain :=
  ⟨⟨67411713486610, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67411713486610 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 7143250 (mod 8388608): B = 67412166471442 (mod 79164837199872), clock 43, endpoint 240500550539 + 282429536481 z. -/
def route1720 : Chain :=
  ⟨⟨67412166471442, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67412166471442 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 7143280 (mod 8388608): B = 67412449586962 (mod 79164837199872), clock 43, endpoint 721504681751 + 847288609443 z. -/
def route1721 : Chain :=
  ⟨⟨67412449586962, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67412449586962 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 7143469 (mod 8388608): B = 67414233214738 (mod 79164837199872), clock 43, endpoint 26723102654 + 31381059609 z. -/
def route1722 : Chain :=
  ⟨⟨67414233214738, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67414233214738 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 7143894 (mod 8388608): B = 67418244017938 (mod 79164837199872), clock 43, endpoint 80174077625 + 94143178827 z. -/
def route1723 : Chain :=
  ⟨⟨67418244017938, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67418244017938 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 7144068 (mod 8388608): B = 67419886087954 (mod 79164837199872), clock 43, endpoint 80176030382 + 94143178827 z. -/
def route1724 : Chain :=
  ⟨⟨67419886087954, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67419886087954 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 7144265 (mod 8388608): B = 67421745213202 (mod 79164837199872), clock 43, endpoint 26726080421 + 31381059609 z. -/
def route1725 : Chain :=
  ⟨⟨67421745213202, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67421745213202 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 7144271 (mod 8388608): B = 67421801836306 (mod 79164837199872), clock 43, endpoint 26726102867 + 31381059609 z. -/
def route1726 : Chain :=
  ⟨⟨67421801836306, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67421801836306 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 7144303 (mod 8388608): B = 67422103826194 (mod 79164837199872), clock 43, endpoint 26726222576 + 31381059609 z. -/
def route1727 : Chain :=
  ⟨⟨67422103826194, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67422103826194 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 7145034 (mod 8388608): B = 67429002407698 (mod 79164837199872), clock 43, endpoint 8909652395 + 10460353203 z. -/
def route1728 : Chain :=
  ⟨⟨67429002407698, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67429002407698 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 7145112 (mod 8388608): B = 67429738508050 (mod 79164837199872), clock 43, endpoint 80187746924 + 94143178827 z. -/
def route1729 : Chain :=
  ⟨⟨67429738508050, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67429738508050 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 7145156 (mod 8388608): B = 67430153744146 (mod 79164837199872), clock 43, endpoint 721694166518 + 847288609443 z. -/
def route1730 : Chain :=
  ⟨⟨67430153744146, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67430153744146 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 7145183 (mod 8388608): B = 67430408548114 (mod 79164837199872), clock 43, endpoint 80188543739 + 94143178827 z. -/
def route1731 : Chain :=
  ⟨⟨67430408548114, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67430408548114 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 7145837 (mod 8388608): B = 67436580466450 (mod 79164837199872), clock 43, endpoint 26731961138 + 31381059609 z. -/
def route1732 : Chain :=
  ⟨⟨67436580466450, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67436580466450 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 7146212 (mod 8388608): B = 67440119410450 (mod 79164837199872), clock 43, endpoint 721800827453 + 847288609443 z. -/
def route1733 : Chain :=
  ⟨⟨67440119410450, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67440119410450 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 7146270 (mod 8388608): B = 67440666767122 (mod 79164837199872), clock 43, endpoint 721806685724 + 847288609443 z. -/
def route1734 : Chain :=
  ⟨⟨67440666767122, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67440666767122 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 7146624 (mod 8388608): B = 67444007530258 (mod 79164837199872), clock 43, endpoint 2165527324136 + 2541865828329 z. -/
def route1735 : Chain :=
  ⟨⟨67444007530258, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67444007530258 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 7147306 (mod 8388608): B = 67450443689746 (mod 79164837199872), clock 43, endpoint 80212369619 + 94143178827 z. -/
def route1736 : Chain :=
  ⟨⟨67450443689746, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67450443689746 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 7147620 (mod 8388608): B = 67453406965522 (mod 79164837199872), clock 43, endpoint 80215893560 + 94143178827 z. -/
def route1737 : Chain :=
  ⟨⟨67453406965522, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67453406965522 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 7148199 (mod 8388608): B = 67458871095058 (mod 79164837199872), clock 43, endpoint 26740797176 + 31381059609 z. -/
def route1738 : Chain :=
  ⟨⟨67458871095058, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67458871095058 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 7148385 (mod 8388608): B = 67460626411282 (mod 79164837199872), clock 43, endpoint 80224478957 + 94143178827 z. -/
def route1739 : Chain :=
  ⟨⟨67460626411282, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67460626411282 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 7148594 (mod 8388608): B = 67462598782738 (mod 79164837199872), clock 43, endpoint 80226824510 + 94143178827 z. -/
def route1740 : Chain :=
  ⟨⟨67462598782738, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67462598782738 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 7148731 (mod 8388608): B = 67463891676946 (mod 79164837199872), clock 43, endpoint 722055258227 + 847288609443 z. -/
def route1741 : Chain :=
  ⟨⟨67463891676946, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67463891676946 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 7148769 (mod 8388608): B = 67464250289938 (mod 79164837199872), clock 43, endpoint 80228788490 + 94143178827 z. -/
def route1742 : Chain :=
  ⟨⟨67464250289938, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67464250289938 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 7148820 (mod 8388608): B = 67464731586322 (mod 79164837199872), clock 43, endpoint 722064247640 + 847288609443 z. -/
def route1743 : Chain :=
  ⟨⟨67464731586322, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67464731586322 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 7149870 (mod 8388608): B = 67474640629522 (mod 79164837199872), clock 43, endpoint 26747048243 + 31381059609 z. -/
def route1744 : Chain :=
  ⟨⟨67474640629522, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67474640629522 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 7150080 (mod 8388608): B = 67476622438162 (mod 79164837199872), clock 43, endpoint 722191513529 + 847288609443 z. -/
def route1745 : Chain :=
  ⟨⟨67476622438162, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67476622438162 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 7150281 (mod 8388608): B = 67478519312146 (mod 79164837199872), clock 43, endpoint 240737271824 + 282429536481 z. -/
def route1746 : Chain :=
  ⟨⟨67478519312146, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67478519312146 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 7150315 (mod 8388608): B = 67478840176402 (mod 79164837199872), clock 43, endpoint 240738416543 + 282429536481 z. -/
def route1747 : Chain :=
  ⟨⟨67478840176402, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67478840176402 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 7150660 (mod 8388608): B = 67482096004882 (mod 79164837199872), clock 43, endpoint 722250096239 + 847288609443 z. -/
def route1748 : Chain :=
  ⟨⟨67482096004882, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67482096004882 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 7150685 (mod 8388608): B = 67482331934482 (mod 79164837199872), clock 43, endpoint 80250291263 + 94143178827 z. -/
def route1749 : Chain :=
  ⟨⟨67482331934482, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67482331934482 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 7151015 (mod 8388608): B = 67485446205202 (mod 79164837199872), clock 43, endpoint 240761984300 + 282429536481 z. -/
def route1750 : Chain :=
  ⟨⟨67485446205202, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67485446205202 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 7151595 (mod 8388608): B = 67490919771922 (mod 79164837199872), clock 43, endpoint 80260503959 + 94143178827 z. -/
def route1751 : Chain :=
  ⟨⟨67490919771922, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67490919771922 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 7151649 (mod 8388608): B = 67491429379858 (mod 79164837199872), clock 43, endpoint 240783329954 + 282429536481 z. -/
def route1752 : Chain :=
  ⟨⟨67491429379858, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67491429379858 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 7151952 (mod 8388608): B = 67494288846610 (mod 79164837199872), clock 43, endpoint 240793531427 + 282429536481 z. -/
def route1753 : Chain :=
  ⟨⟨67494288846610, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67494288846610 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 7152214 (mod 8388608): B = 67496761388818 (mod 79164837199872), clock 43, endpoint 80267450834 + 94143178827 z. -/
def route1754 : Chain :=
  ⟨⟨67496761388818, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67496761388818 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 7152354 (mod 8388608): B = 67498082594578 (mod 79164837199872), clock 43, endpoint 80269022018 + 94143178827 z. -/
def route1755 : Chain :=
  ⟨⟨67498082594578, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67498082594578 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 7152571 (mod 8388608): B = 67500130463506 (mod 79164837199872), clock 43, endpoint 722443116170 + 847288609443 z. -/
def route1756 : Chain :=
  ⟨⟨67500130463506, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67500130463506 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 7152841 (mod 8388608): B = 67502678503186 (mod 79164837199872), clock 43, endpoint 80274487493 + 94143178827 z. -/
def route1757 : Chain :=
  ⟨⟨67502678503186, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67502678503186 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 7153015 (mod 8388608): B = 67504320573202 (mod 79164837199872), clock 43, endpoint 80276440250 + 94143178827 z. -/
def route1758 : Chain :=
  ⟨⟨67504320573202, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67504320573202 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 7153031 (mod 8388608): B = 67504471568146 (mod 79164837199872), clock 43, endpoint 240829859441 + 282429536481 z. -/
def route1759 : Chain :=
  ⟨⟨67504471568146, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67504471568146 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 7153622 (mod 8388608): B = 67510048943890 (mod 79164837199872), clock 43, endpoint 240849757361 + 282429536481 z. -/
def route1760 : Chain :=
  ⟨⟨67510048943890, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67510048943890 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 7153817 (mod 8388608): B = 67511889194770 (mod 79164837199872), clock 43, endpoint 80285440889 + 94143178827 z. -/
def route1761 : Chain :=
  ⟨⟨67511889194770, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67511889194770 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 7154234 (mod 8388608): B = 67515824500498 (mod 79164837199872), clock 43, endpoint 80290120772 + 94143178827 z. -/
def route1762 : Chain :=
  ⟨⟨67515824500498, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67515824500498 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 7154249 (mod 8388608): B = 67515966058258 (mod 79164837199872), clock 43, endpoint 240870867338 + 282429536481 z. -/
def route1763 : Chain :=
  ⟨⟨67515966058258, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67515966058258 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 7154689 (mod 8388608): B = 67520118419218 (mod 79164837199872), clock 43, endpoint 80295227120 + 94143178827 z. -/
def route1764 : Chain :=
  ⟨⟨67520118419218, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67520118419218 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 7154702 (mod 8388608): B = 67520241102610 (mod 79164837199872), clock 43, endpoint 240886119044 + 282429536481 z. -/
def route1765 : Chain :=
  ⟨⟨67520241102610, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67520241102610 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 7154782 (mod 8388608): B = 67520996077330 (mod 79164837199872), clock 43, endpoint 240888812501 + 282429536481 z. -/
def route1766 : Chain :=
  ⟨⟨67520996077330, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67520996077330 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 7154790 (mod 8388608): B = 67521071574802 (mod 79164837199872), clock 43, endpoint 80296360616 + 94143178827 z. -/
def route1767 : Chain :=
  ⟨⟨67521071574802, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67521071574802 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 7154876 (mod 8388608): B = 67521883172626 (mod 79164837199872), clock 43, endpoint 722675931941 + 847288609443 z. -/
def route1768 : Chain :=
  ⟨⟨67521883172626, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67521883172626 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 7154945 (mod 8388608): B = 67522534338322 (mod 79164837199872), clock 43, endpoint 240894300422 + 282429536481 z. -/
def route1769 : Chain :=
  ⟨⟨67522534338322, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67522534338322 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 7155090 (mod 8388608): B = 67523902730002 (mod 79164837199872), clock 43, endpoint 240899182319 + 282429536481 z. -/
def route1770 : Chain :=
  ⟨⟨67523902730002, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67523902730002 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 7155328 (mod 8388608): B = 67526148779794 (mod 79164837199872), clock 43, endpoint 240907195352 + 282429536481 z. -/
def route1771 : Chain :=
  ⟨⟨67526148779794, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67526148779794 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 7155383 (mod 8388608): B = 67526667824914 (mod 79164837199872), clock 43, endpoint 80303015702 + 94143178827 z. -/
def route1772 : Chain :=
  ⟨⟨67526667824914, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67526667824914 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 7155870 (mod 8388608): B = 67531263733522 (mod 79164837199872), clock 43, endpoint 722776330586 + 847288609443 z. -/
def route1773 : Chain :=
  ⟨⟨67531263733522, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67531263733522 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 7156547 (mod 8388608): B = 67537652707090 (mod 79164837199872), clock 43, endpoint 722844710750 + 847288609443 z. -/
def route1774 : Chain :=
  ⟨⟨67537652707090, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67537652707090 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 7156752 (mod 8388608): B = 67539587329810 (mod 79164837199872), clock 43, endpoint 722865416708 + 847288609443 z. -/
def route1775 : Chain :=
  ⟨⟨67539587329810, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67539587329810 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 7156964 (mod 8388608): B = 67541588012818 (mod 79164837199872), clock 43, endpoint 240962276567 + 282429536481 z. -/
def route1776 : Chain :=
  ⟨⟨67541588012818, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67541588012818 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 7157159 (mod 8388608): B = 67543428263698 (mod 79164837199872), clock 43, endpoint 80322947291 + 94143178827 z. -/
def route1777 : Chain :=
  ⟨⟨67543428263698, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67543428263698 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 7157227 (mod 8388608): B = 67544069992210 (mod 79164837199872), clock 43, endpoint 80323710437 + 94143178827 z. -/
def route1778 : Chain :=
  ⟨⟨67544069992210, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67544069992210 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 7157532 (mod 8388608): B = 67546948333330 (mod 79164837199872), clock 43, endpoint 240981400118 + 282429536481 z. -/
def route1779 : Chain :=
  ⟨⟨67546948333330, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67546948333330 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 7157615 (mod 8388608): B = 67547731619602 (mod 79164837199872), clock 43, endpoint 2975113514 + 3486784401 z. -/
def route1780 : Chain :=
  ⟨⟨67547731619602, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67547731619602 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 7158078 (mod 8388608): B = 67552101035794 (mod 79164837199872), clock 43, endpoint 240999782969 + 282429536481 z. -/
def route1781 : Chain :=
  ⟨⟨67552101035794, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67552101035794 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 7158113 (mod 8388608): B = 67552431337234 (mod 79164837199872), clock 43, endpoint 241000961357 + 282429536481 z. -/
def route1782 : Chain :=
  ⟨⟨67552431337234, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67552431337234 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 7159227 (mod 8388608): B = 67562944360210 (mod 79164837199872), clock 43, endpoint 241038467759 + 282429536481 z. -/
def route1783 : Chain :=
  ⟨⟨67562944360210, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67562944360210 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 7159366 (mod 8388608): B = 67564256128786 (mod 79164837199872), clock 43, endpoint 241043147642 + 282429536481 z. -/
def route1784 : Chain :=
  ⟨⟨67564256128786, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67564256128786 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 7160073 (mod 8388608): B = 67570928217874 (mod 79164837199872), clock 43, endpoint 8928405596 + 10460353203 z. -/
def route1785 : Chain :=
  ⟨⟨67570928217874, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67570928217874 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 7160798 (mod 8388608): B = 67577770176274 (mod 79164837199872), clock 43, endpoint 723274081616 + 847288609443 z. -/
def route1786 : Chain :=
  ⟨⟨67577770176274, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67577770176274 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 7161091 (mod 8388608): B = 67580535271186 (mod 79164837199872), clock 43, endpoint 80367075110 + 94143178827 z. -/
def route1787 : Chain :=
  ⟨⟨67580535271186, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67580535271186 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 7161439 (mod 8388608): B = 67583819411218 (mod 79164837199872), clock 43, endpoint 26790326876 + 31381059609 z. -/
def route1788 : Chain :=
  ⟨⟨67583819411218, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67583819411218 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 7162054 (mod 8388608): B = 67589623279378 (mod 79164837199872), clock 43, endpoint 26792627537 + 31381059609 z. -/
def route1789 : Chain :=
  ⟨⟨67589623279378, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67589623279378 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 7162465 (mod 8388608): B = 67593501962002 (mod 79164837199872), clock 43, endpoint 241147485470 + 282429536481 z. -/
def route1790 : Chain :=
  ⟨⟨67593501962002, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67593501962002 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 7162576 (mod 8388608): B = 67594549489426 (mod 79164837199872), clock 43, endpoint 26794580294 + 31381059609 z. -/
def route1791 : Chain :=
  ⟨⟨67594549489426, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67594549489426 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 7162684 (mod 8388608): B = 67595568705298 (mod 79164837199872), clock 43, endpoint 241154858810 + 282429536481 z. -/
def route1792 : Chain :=
  ⟨⟨67595568705298, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67595568705298 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 7163056 (mod 8388608): B = 67599079337746 (mod 79164837199872), clock 43, endpoint 241167383390 + 282429536481 z. -/
def route1793 : Chain :=
  ⟨⟨67599079337746, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67599079337746 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 7163624 (mod 8388608): B = 67604439658258 (mod 79164837199872), clock 43, endpoint 241186506941 + 282429536481 z. -/
def route1794 : Chain :=
  ⟨⟨67604439658258, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67604439658258 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 7163830 (mod 8388608): B = 67606383718162 (mod 79164837199872), clock 43, endpoint 26799271400 + 31381059609 z. -/
def route1795 : Chain :=
  ⟨⟨67606383718162, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67606383718162 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 7164982 (mod 8388608): B = 67617255354130 (mod 79164837199872), clock 43, endpoint 26803580933 + 31381059609 z. -/
def route1796 : Chain :=
  ⟨⟨67617255354130, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67617255354130 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 7165086 (mod 8388608): B = 67618236821266 (mod 79164837199872), clock 43, endpoint 241235729885 + 282429536481 z. -/
def route1797 : Chain :=
  ⟨⟨67618236821266, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67618236821266 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 7165129 (mod 8388608): B = 67618642620178 (mod 79164837199872), clock 43, endpoint 80412392540 + 94143178827 z. -/
def route1798 : Chain :=
  ⟨⟨67618642620178, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67618642620178 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 7165307 (mod 8388608): B = 67620322438930 (mod 79164837199872), clock 43, endpoint 80414390189 + 94143178827 z. -/
def route1799 : Chain :=
  ⟨⟨67620322438930, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67620322438930 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 7166262 (mod 8388608): B = 67629334949650 (mod 79164837199872), clock 43, endpoint 241275323720 + 282429536481 z. -/
def route1800 : Chain :=
  ⟨⟨67629334949650, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67629334949650 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 7166363 (mod 8388608): B = 67630288105234 (mod 79164837199872), clock 43, endpoint 241278724208 + 282429536481 z. -/
def route1801 : Chain :=
  ⟨⟨67630288105234, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67630288105234 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 7166442 (mod 8388608): B = 67631033642770 (mod 79164837199872), clock 43, endpoint 8936347556 + 10460353203 z. -/
def route1802 : Chain :=
  ⟨⟨67631033642770, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67631033642770 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 7166966 (mod 8388608): B = 67635978727186 (mod 79164837199872), clock 43, endpoint 241299026147 + 282429536481 z. -/
def route1803 : Chain :=
  ⟨⟨67635978727186, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67635978727186 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 7167321 (mod 8388608): B = 67639328927506 (mod 79164837199872), clock 43, endpoint 26812330931 + 31381059609 z. -/
def route1804 : Chain :=
  ⟨⟨67639328927506, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67639328927506 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 7167772 (mod 8388608): B = 67643585097490 (mod 79164837199872), clock 43, endpoint 723978488207 + 847288609443 z. -/
def route1805 : Chain :=
  ⟨⟨67643585097490, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67643585097490 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 7167818 (mod 8388608): B = 67644019207954 (mod 79164837199872), clock 43, endpoint 80442570494 + 94143178827 z. -/
def route1806 : Chain :=
  ⟨⟨67644019207954, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67644019207954 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 7167903 (mod 8388608): B = 67644821368594 (mod 79164837199872), clock 43, endpoint 8938169381 + 10460353203 z. -/
def route1807 : Chain :=
  ⟨⟨67644821368594, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67644821368594 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 7167965 (mod 8388608): B = 67645406474002 (mod 79164837199872), clock 43, endpoint 241332660704 + 282429536481 z. -/
def route1808 : Chain :=
  ⟨⟨67645406474002, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67645406474002 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 7168000 (mod 8388608): B = 67645736775442 (mod 79164837199872), clock 43, endpoint 241333839092 + 282429536481 z. -/
def route1809 : Chain :=
  ⟨⟨67645736775442, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67645736775442 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 7168033 (mod 8388608): B = 67646048202514 (mod 79164837199872), clock 43, endpoint 2172014551280 + 2541865828329 z. -/
def route1810 : Chain :=
  ⟨⟨67646048202514, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67646048202514 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 7168242 (mod 8388608): B = 67648020573970 (mod 79164837199872), clock 43, endpoint 2172077881211 + 2541865828329 z. -/
def route1811 : Chain :=
  ⟨⟨67648020573970, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67648020573970 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 7169021 (mod 8388608): B = 67655372140306 (mod 79164837199872), clock 43, endpoint 26818690484 + 31381059609 z. -/
def route1812 : Chain :=
  ⟨⟨67655372140306, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67655372140306 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 7169478 (mod 8388608): B = 67659684933394 (mod 79164837199872), clock 43, endpoint 724150802180 + 847288609443 z. -/
def route1813 : Chain :=
  ⟨⟨67659684933394, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67659684933394 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 7169787 (mod 8388608): B = 67662601023250 (mod 79164837199872), clock 43, endpoint 724182012623 + 847288609443 z. -/
def route1814 : Chain :=
  ⟨⟨67662601023250, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67662601023250 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 7170000 (mod 8388608): B = 67664611143442 (mod 79164837199872), clock 43, endpoint 724203526619 + 847288609443 z. -/
def route1815 : Chain :=
  ⟨⟨67664611143442, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67664611143442 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 7170027 (mod 8388608): B = 67664865947410 (mod 79164837199872), clock 43, endpoint 26822453843 + 31381059609 z. -/
def route1816 : Chain :=
  ⟨⟨67664865947410, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67664865947410 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 7170262 (mod 8388608): B = 67667083685650 (mod 79164837199872), clock 43, endpoint 241409996615 + 282429536481 z. -/
def route1817 : Chain :=
  ⟨⟨67667083685650, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67667083685650 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 7170281 (mod 8388608): B = 67667262992146 (mod 79164837199872), clock 43, endpoint 26823404036 + 31381059609 z. -/
def route1818 : Chain :=
  ⟨⟨67667262992146, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67667262992146 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 7170368 (mod 8388608): B = 67668084027154 (mod 79164837199872), clock 43, endpoint 241413565448 + 282429536481 z. -/
def route1819 : Chain :=
  ⟨⟨67668084027154, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67668084027154 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 7170576 (mod 8388608): B = 67670046961426 (mod 79164837199872), clock 43, endpoint 724261705310 + 847288609443 z. -/
def route1820 : Chain :=
  ⟨⟨67670046961426, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67670046961426 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 7170619 (mod 8388608): B = 67670452760338 (mod 79164837199872), clock 43, endpoint 26824668464 + 31381059609 z. -/
def route1821 : Chain :=
  ⟨⟨67670452760338, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67670452760338 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 7170702 (mod 8388608): B = 67671236046610 (mod 79164837199872), clock 43, endpoint 80474936879 + 94143178827 z. -/
def route1822 : Chain :=
  ⟨⟨67671236046610, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67671236046610 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 7170896 (mod 8388608): B = 67673066860306 (mod 79164837199872), clock 43, endpoint 26825704697 + 31381059609 z. -/
def route1823 : Chain :=
  ⟨⟨67673066860306, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67673066860306 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 7171012 (mod 8388608): B = 67674161573650 (mod 79164837199872), clock 43, endpoint 80478415928 + 94143178827 z. -/
def route1824 : Chain :=
  ⟨⟨67674161573650, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67674161573650 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 7171027 (mod 8388608): B = 67674303131410 (mod 79164837199872), clock 43, endpoint 2172921775256 + 2541865828329 z. -/
def route1825 : Chain :=
  ⟨⟨67674303131410, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67674303131410 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 7171391 (mod 8388608): B = 67677738266386 (mod 79164837199872), clock 43, endpoint 241448008040 + 282429536481 z. -/
def route1826 : Chain :=
  ⟨⟨67677738266386, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67677738266386 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 7171593 (mod 8388608): B = 67679644577554 (mod 79164837199872), clock 43, endpoint 26828312114 + 31381059609 z. -/
def route1827 : Chain :=
  ⟨⟨67679644577554, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67679644577554 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 7171837 (mod 8388608): B = 67681947250450 (mod 79164837199872), clock 43, endpoint 8943074966 + 10460353203 z. -/
def route1828 : Chain :=
  ⟨⟨67681947250450, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67681947250450 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 7172290 (mod 8388608): B = 67686222294802 (mod 79164837199872), clock 43, endpoint 26830919531 + 31381059609 z. -/
def route1829 : Chain :=
  ⟨⟨67686222294802, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67686222294802 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 7172429 (mod 8388608): B = 67687534063378 (mod 79164837199872), clock 43, endpoint 8943813173 + 10460353203 z. -/
def route1830 : Chain :=
  ⟨⟨67687534063378, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67687534063378 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 7172787 (mod 8388608): B = 67690912575250 (mod 79164837199872), clock 43, endpoint 80498336294 + 94143178827 z. -/
def route1831 : Chain :=
  ⟨⟨67690912575250, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67690912575250 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 7172882 (mod 8388608): B = 67691809107730 (mod 79164837199872), clock 43, endpoint 26833134152 + 31381059609 z. -/
def route1832 : Chain :=
  ⟨⟨67691809107730, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67691809107730 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 7173275 (mod 8388608): B = 67695517921042 (mod 79164837199872), clock 43, endpoint 80503812992 + 94143178827 z. -/
def route1833 : Chain :=
  ⟨⟨67695517921042, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67695517921042 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 7173345 (mod 8388608): B = 67696178523922 (mod 79164837199872), clock 43, endpoint 80504598584 + 94143178827 z. -/
def route1834 : Chain :=
  ⟨⟨67696178523922, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67696178523922 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 7173379 (mod 8388608): B = 67696499388178 (mod 79164837199872), clock 43, endpoint 80504980157 + 94143178827 z. -/
def route1835 : Chain :=
  ⟨⟨67696499388178, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67696499388178 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 7173442 (mod 8388608): B = 67697093930770 (mod 79164837199872), clock 43, endpoint 26835229064 + 31381059609 z. -/
def route1836 : Chain :=
  ⟨⟨67697093930770, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67697093930770 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 7173454 (mod 8388608): B = 67697207176978 (mod 79164837199872), clock 43, endpoint 724552396760 + 847288609443 z. -/
def route1837 : Chain :=
  ⟨⟨67697207176978, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67697207176978 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 7173571 (mod 8388608): B = 67698311327506 (mod 79164837199872), clock 43, endpoint 724564214306 + 847288609443 z. -/
def route1838 : Chain :=
  ⟨⟨67698311327506, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67698311327506 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 7173639 (mod 8388608): B = 67698953056018 (mod 79164837199872), clock 43, endpoint 241523694209 + 282429536481 z. -/
def route1839 : Chain :=
  ⟨⟨67698953056018, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67698953056018 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 7174034 (mod 8388608): B = 67702680743698 (mod 79164837199872), clock 43, endpoint 26837443685 + 31381059609 z. -/
def route1840 : Chain :=
  ⟨⟨67702680743698, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67702680743698 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 7174096 (mod 8388608): B = 67703265849106 (mod 79164837199872), clock 43, endpoint 724617241760 + 847288609443 z. -/
def route1841 : Chain :=
  ⟨⟨67703265849106, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67703265849106 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 7174126 (mod 8388608): B = 67703548964626 (mod 79164837199872), clock 43, endpoint 241540090634 + 282429536481 z. -/
def route1842 : Chain :=
  ⟨⟨67703548964626, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67703548964626 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 7174302 (mod 8388608): B = 67705209909010 (mod 79164837199872), clock 43, endpoint 724638048722 + 847288609443 z. -/
def route1843 : Chain :=
  ⟨⟨67705209909010, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67705209909010 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 7174415 (mod 8388608): B = 67706276310802 (mod 79164837199872), clock 43, endpoint 8946289658 + 10460353203 z. -/
def route1844 : Chain :=
  ⟨⟨67706276310802, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67706276310802 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 7174935 (mod 8388608): B = 67711183646482 (mod 79164837199872), clock 43, endpoint 26840814248 + 31381059609 z. -/
def route1845 : Chain :=
  ⟨⟨67711183646482, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67711183646482 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 7175028 (mod 8388608): B = 67712061304594 (mod 79164837199872), clock 43, endpoint 724711378115 + 847288609443 z. -/
def route1846 : Chain :=
  ⟨⟨67712061304594, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67712061304594 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 7175241 (mod 8388608): B = 67714071424786 (mod 79164837199872), clock 43, endpoint 241577630705 + 282429536481 z. -/
def route1847 : Chain :=
  ⟨⟨67714071424786, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67714071424786 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 7175275 (mod 8388608): B = 67714392289042 (mod 79164837199872), clock 43, endpoint 241578775424 + 282429536481 z. -/
def route1848 : Chain :=
  ⟨⟨67714392289042, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67714392289042 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 7175791 (mod 8388608): B = 67719261875986 (mod 79164837199872), clock 43, endpoint 80532049412 + 94143178827 z. -/
def route1849 : Chain :=
  ⟨⟨67719261875986, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67719261875986 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 7176162 (mod 8388608): B = 67722763071250 (mod 79164837199872), clock 43, endpoint 724825917416 + 847288609443 z. -/
def route1850 : Chain :=
  ⟨⟨67722763071250, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67722763071250 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 7176324 (mod 8388608): B = 67724291895058 (mod 79164837199872), clock 43, endpoint 724842280172 + 847288609443 z. -/
def route1851 : Chain :=
  ⟨⟨67724291895058, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67724291895058 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 7176336 (mod 8388608): B = 67724405141266 (mod 79164837199872), clock 43, endpoint 724843492229 + 847288609443 z. -/
def route1852 : Chain :=
  ⟨⟨67724405141266, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67724405141266 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 7176686 (mod 8388608): B = 67727708155666 (mod 79164837199872), clock 43, endpoint 80542093763 + 94143178827 z. -/
def route1853 : Chain :=
  ⟨⟨67727708155666, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67727708155666 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 7176702 (mod 8388608): B = 67727859150610 (mod 79164837199872), clock 43, endpoint 241626819980 + 282429536481 z. -/
def route1854 : Chain :=
  ⟨⟨67727859150610, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67727859150610 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 7177488 (mod 8388608): B = 67735276777234 (mod 79164837199872), clock 43, endpoint 80551094402 + 94143178827 z. -/
def route1855 : Chain :=
  ⟨⟨67735276777234, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67735276777234 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 7177838 (mod 8388608): B = 67738579791634 (mod 79164837199872), clock 43, endpoint 2174985603740 + 2541865828329 z. -/
def route1856 : Chain :=
  ⟨⟨67738579791634, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67738579791634 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 7177871 (mod 8388608): B = 67738891218706 (mod 79164837199872), clock 43, endpoint 8950599191 + 10460353203 z. -/
def route1857 : Chain :=
  ⟨⟨67738891218706, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67738891218706 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 7177875 (mod 8388608): B = 67738928967442 (mod 79164837199872), clock 43, endpoint 724998938420 + 847288609443 z. -/
def route1858 : Chain :=
  ⟨⟨67738928967442, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67738928967442 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 7178672 (mod 8388608): B = 67746450403090 (mod 79164837199872), clock 43, endpoint 80564382128 + 94143178827 z. -/
def route1859 : Chain :=
  ⟨⟨67746450403090, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67746450403090 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 7179163 (mod 8388608): B = 67751084060434 (mod 79164837199872), clock 43, endpoint 725129032439 + 847288609443 z. -/
def route1860 : Chain :=
  ⟨⟨67751084060434, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67751084060434 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 7179324 (mod 8388608): B = 67752603447058 (mod 79164837199872), clock 43, endpoint 241715098064 + 282429536481 z. -/
def route1861 : Chain :=
  ⟨⟨67752603447058, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67752603447058 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 7179585 (mod 8388608): B = 67755066552082 (mod 79164837199872), clock 43, endpoint 725171656412 + 847288609443 z. -/
def route1862 : Chain :=
  ⟨⟨67755066552082, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67755066552082 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 7179754 (mod 8388608): B = 67756661436178 (mod 79164837199872), clock 43, endpoint 80576525135 + 94143178827 z. -/
def route1863 : Chain :=
  ⟨⟨67756661436178, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67756661436178 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 7180014 (mod 8388608): B = 67759115104018 (mod 79164837199872), clock 43, endpoint 725214987416 + 847288609443 z. -/
def route1864 : Chain :=
  ⟨⟨67759115104018, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67759115104018 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 7180335 (mod 8388608): B = 67762144440082 (mod 79164837199872), clock 43, endpoint 8953671728 + 10460353203 z. -/
def route1865 : Chain :=
  ⟨⟨67762144440082, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67762144440082 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 7180376 (mod 8388608): B = 67762531364626 (mod 79164837199872), clock 43, endpoint 80583505679 + 94143178827 z. -/
def route1866 : Chain :=
  ⟨⟨67762531364626, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67762531364626 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 7180612 (mod 8388608): B = 67764758540050 (mod 79164837199872), clock 43, endpoint 241758462737 + 282429536481 z. -/
def route1867 : Chain :=
  ⟨⟨67764758540050, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67764758540050 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 7180670 (mod 8388608): B = 67765305896722 (mod 79164837199872), clock 43, endpoint 241760415494 + 282429536481 z. -/
def route1868 : Chain :=
  ⟨⟨67765305896722, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67765305896722 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 7180739 (mod 8388608): B = 67765957062418 (mod 79164837199872), clock 43, endpoint 2175864647411 + 2541865828329 z. -/
def route1869 : Chain :=
  ⟨⟨67765957062418, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67765957062418 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 7180935 (mod 8388608): B = 67767806750482 (mod 79164837199872), clock 43, endpoint 80589779192 + 94143178827 z. -/
def route1870 : Chain :=
  ⟨⟨67767806750482, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67767806750482 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 7180984 (mod 8388608): B = 67768269172498 (mod 79164837199872), clock 43, endpoint 241770987317 + 282429536481 z. -/
def route1871 : Chain :=
  ⟨⟨67768269172498, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67768269172498 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 7181924 (mod 8388608): B = 67777140125458 (mod 79164837199872), clock 43, endpoint 241802635448 + 282429536481 z. -/
def route1872 : Chain :=
  ⟨⟨67777140125458, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67777140125458 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 7182187 (mod 8388608): B = 67779622104850 (mod 79164837199872), clock 43, endpoint 80603830064 + 94143178827 z. -/
def route1873 : Chain :=
  ⟨⟨67779622104850, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67779622104850 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 7182228 (mod 8388608): B = 67780009029394 (mod 79164837199872), clock 43, endpoint 2176315835285 + 2541865828329 z. -/
def route1874 : Chain :=
  ⟨⟨67780009029394, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67780009029394 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 7182291 (mod 8388608): B = 67780603571986 (mod 79164837199872), clock 43, endpoint 80604997229 + 94143178827 z. -/
def route1875 : Chain :=
  ⟨⟨67780603571986, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67780603571986 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 7183560 (mod 8388608): B = 67792579358482 (mod 79164837199872), clock 43, endpoint 241857716663 + 282429536481 z. -/
def route1876 : Chain :=
  ⟨⟨67792579358482, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67792579358482 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 7184310 (mod 8388608): B = 67799657246482 (mod 79164837199872), clock 43, endpoint 80627655944 + 94143178827 z. -/
def route1877 : Chain :=
  ⟨⟨67799657246482, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67799657246482 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 7184894 (mod 8388608): B = 67805168561938 (mod 79164837199872), clock 43, endpoint 241902630074 + 282429536481 z. -/
def route1878 : Chain :=
  ⟨⟨67805168561938, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67805168561938 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 7184937 (mod 8388608): B = 67805574360850 (mod 79164837199872), clock 43, endpoint 80634692603 + 94143178827 z. -/
def route1879 : Chain :=
  ⟨⟨67805574360850, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67805574360850 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 7185019 (mod 8388608): B = 67806348209938 (mod 79164837199872), clock 43, endpoint 725720515805 + 847288609443 z. -/
def route1880 : Chain :=
  ⟨⟨67806348209938, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67806348209938 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 7185066 (mod 8388608): B = 67806791757586 (mod 79164837199872), clock 43, endpoint 26878713446 + 31381059609 z. -/
def route1881 : Chain :=
  ⟨⟨67806791757586, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67806791757586 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 7185242 (mod 8388608): B = 67808452701970 (mod 79164837199872), clock 43, endpoint 241914346616 + 282429536481 z. -/
def route1882 : Chain :=
  ⟨⟨67808452701970, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67808452701970 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 7185563 (mod 8388608): B = 67811482038034 (mod 79164837199872), clock 43, endpoint 80641718039 + 94143178827 z. -/
def route1883 : Chain :=
  ⟨⟨67811482038034, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67811482038034 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 7185625 (mod 8388608): B = 67812067143442 (mod 79164837199872), clock 43, endpoint 8960268206 + 10460353203 z. -/
def route1884 : Chain :=
  ⟨⟨67812067143442, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67812067143442 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 7185752 (mod 8388608): B = 67813265665810 (mod 79164837199872), clock 43, endpoint 2177383656692 + 2541865828329 z. -/
def route1885 : Chain :=
  ⟨⟨67813265665810, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67813265665810 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 7186241 (mod 8388608): B = 67817880448786 (mod 79164837199872), clock 43, endpoint 241947981173 + 282429536481 z. -/
def route1886 : Chain :=
  ⟨⟨67817880448786, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67817880448786 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 7186253 (mod 8388608): B = 67817993694994 (mod 79164837199872), clock 43, endpoint 26883153911 + 31381059609 z. -/
def route1887 : Chain :=
  ⟨⟨67817993694994, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67817993694994 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 7186346 (mod 8388608): B = 67818871353106 (mod 79164837199872), clock 43, endpoint 241951516337 + 282429536481 z. -/
def route1888 : Chain :=
  ⟨⟨67818871353106, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67818871353106 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 7187234 (mod 8388608): B = 67827251572498 (mod 79164837199872), clock 43, endpoint 80660471240 + 94143178827 z. -/
def route1889 : Chain :=
  ⟨⟨67827251572498, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67827251572498 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 7187401 (mod 8388608): B = 67828827582226 (mod 79164837199872), clock 43, endpoint 8962482827 + 10460353203 z. -/
def route1890 : Chain :=
  ⟨⟨67828827582226, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67828827582226 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 7187439 (mod 8388608): B = 67829186195218 (mod 79164837199872), clock 43, endpoint 8962530212 + 10460353203 z. -/
def route1891 : Chain :=
  ⟨⟨67829186195218, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67829186195218 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 7187513 (mod 8388608): B = 67829884546834 (mod 79164837199872), clock 43, endpoint 80663602385 + 94143178827 z. -/
def route1892 : Chain :=
  ⟨⟨67829884546834, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67829884546834 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 7187711 (mod 8388608): B = 67831753109266 (mod 79164837199872), clock 43, endpoint 26888608163 + 31381059609 z. -/
def route1893 : Chain :=
  ⟨⟨67831753109266, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67831753109266 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 7187742 (mod 8388608): B = 67832045661970 (mod 79164837199872), clock 43, endpoint 725995551530 + 847288609443 z. -/
def route1894 : Chain :=
  ⟨⟨67832045661970, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67832045661970 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 7187757 (mod 8388608): B = 67832187219730 (mod 79164837199872), clock 43, endpoint 80666340734 + 94143178827 z. -/
def route1895 : Chain :=
  ⟨⟨67832187219730, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67832187219730 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 7187826 (mod 8388608): B = 67832838385426 (mod 79164837199872), clock 43, endpoint 80667115103 + 94143178827 z. -/
def route1896 : Chain :=
  ⟨⟨67832838385426, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67832838385426 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 7188027 (mod 8388608): B = 67834735259410 (mod 79164837199872), clock 43, endpoint 242008112621 + 282429536481 z. -/
def route1897 : Chain :=
  ⟨⟨67834735259410, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67834735259410 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 7188183 (mod 8388608): B = 67836207460114 (mod 79164837199872), clock 43, endpoint 726040094591 + 847288609443 z. -/
def route1898 : Chain :=
  ⟨⟨67836207460114, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67836207460114 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 7188233 (mod 8388608): B = 67836679319314 (mod 79164837199872), clock 43, endpoint 26890560920 + 31381059609 z. -/
def route1899 : Chain :=
  ⟨⟨67836679319314, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67836679319314 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 7188340 (mod 8388608): B = 67837689098002 (mod 79164837199872), clock 43, endpoint 242018650775 + 282429536481 z. -/
def route1900 : Chain :=
  ⟨⟨67837689098002, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67837689098002 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 7188790 (mod 8388608): B = 67841935830802 (mod 79164837199872), clock 43, endpoint 26892644609 + 31381059609 z. -/
def route1901 : Chain :=
  ⟨⟨67841935830802, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67841935830802 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 7189016 (mod 8388608): B = 67844068634386 (mod 79164837199872), clock 43, endpoint 80680470167 + 94143178827 z. -/
def route1902 : Chain :=
  ⟨⟨67844068634386, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67844068634386 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 7189081 (mod 8388608): B = 67844682051346 (mod 79164837199872), clock 43, endpoint 8964577739 + 10460353203 z. -/
def route1903 : Chain :=
  ⟨⟨67844682051346, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67844682051346 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 7189290 (mod 8388608): B = 67846654422802 (mod 79164837199872), clock 43, endpoint 80683545197 + 94143178827 z. -/
def route1904 : Chain :=
  ⟨⟨67846654422802, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67846654422802 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 7189462 (mod 8388608): B = 67848277618450 (mod 79164837199872), clock 43, endpoint 80685475508 + 94143178827 z. -/
def route1905 : Chain :=
  ⟨⟨67848277618450, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67848277618450 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 7189742 (mod 8388608): B = 67850920029970 (mod 79164837199872), clock 43, endpoint 80688617876 + 94143178827 z. -/
def route1906 : Chain :=
  ⟨⟨67850920029970, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67850920029970 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 7189777 (mod 8388608): B = 67851250331410 (mod 79164837199872), clock 43, endpoint 80689010672 + 94143178827 z. -/
def route1907 : Chain :=
  ⟨⟨67851250331410, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67851250331410 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 7190011 (mod 8388608): B = 67853458632466 (mod 79164837199872), clock 43, endpoint 242074910378 + 282429536481 z. -/
def route1908 : Chain :=
  ⟨⟨67853458632466, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67853458632466 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 7190290 (mod 8388608): B = 67856091606802 (mod 79164837199872), clock 43, endpoint 242084303813 + 282429536481 z. -/
def route1909 : Chain :=
  ⟨⟨67856091606802, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67856091606802 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 7190314 (mod 8388608): B = 67856318099218 (mod 79164837199872), clock 43, endpoint 242085111851 + 282429536481 z. -/
def route1910 : Chain :=
  ⟨⟨67856318099218, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67856318099218 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 7190336 (mod 8388608): B = 67856525717266 (mod 79164837199872), clock 43, endpoint 242085852551 + 282429536481 z. -/
def route1911 : Chain :=
  ⟨⟨67856525717266, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67856525717266 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 7190504 (mod 8388608): B = 67858111164178 (mod 79164837199872), clock 43, endpoint 726274526438 + 847288609443 z. -/
def route1912 : Chain :=
  ⟨⟨67858111164178, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67858111164178 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 7190525 (mod 8388608): B = 67858309345042 (mod 79164837199872), clock 43, endpoint 242092215848 + 282429536481 z. -/
def route1913 : Chain :=
  ⟨⟨67858309345042, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67858309345042 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 7190953 (mod 8388608): B = 67862348459794 (mod 79164837199872), clock 43, endpoint 8966912069 + 10460353203 z. -/
def route1914 : Chain :=
  ⟨⟨67862348459794, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67862348459794 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 7191543 (mod 8388608): B = 67867916398354 (mod 79164837199872), clock 43, endpoint 242126490098 + 282429536481 z. -/
def route1915 : Chain :=
  ⟨⟨67867916398354, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67867916398354 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 7191546 (mod 8388608): B = 67867944709906 (mod 79164837199872), clock 43, endpoint 26902954568 + 31381059609 z. -/
def route1916 : Chain :=
  ⟨⟨67867944709906, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67867944709906 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 7191881 (mod 8388608): B = 67871106166546 (mod 79164837199872), clock 43, endpoint 242137869959 + 282429536481 z. -/
def route1917 : Chain :=
  ⟨⟨67871106166546, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67871106166546 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 7192003 (mod 8388608): B = 67872257502994 (mod 79164837199872), clock 43, endpoint 80713992494 + 94143178827 z. -/
def route1918 : Chain :=
  ⟨⟨67872257502994, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67872257502994 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 7192448 (mod 8388608): B = 67876457049874 (mod 79164837199872), clock 43, endpoint 242156959841 + 282429536481 z. -/
def route1919 : Chain :=
  ⟨⟨67876457049874, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67876457049874 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 7192750 (mod 8388608): B = 67879307079442 (mod 79164837199872), clock 43, endpoint 2179504148807 + 2541865828329 z. -/
def route1920 : Chain :=
  ⟨⟨67879307079442, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67879307079442 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 7192908 (mod 8388608): B = 67880798154514 (mod 79164837199872), clock 43, endpoint 80724149075 + 94143178827 z. -/
def route1921 : Chain :=
  ⟨⟨67880798154514, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67880798154514 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 7192976 (mod 8388608): B = 67881439883026 (mod 79164837199872), clock 43, endpoint 726524209991 + 847288609443 z. -/
def route1922 : Chain :=
  ⟨⟨67881439883026, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67881439883026 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 7193257 (mod 8388608): B = 67884091731730 (mod 79164837199872), clock 43, endpoint 80728065812 + 94143178827 z. -/
def route1923 : Chain :=
  ⟨⟨67884091731730, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67884091731730 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 7193293 (mod 8388608): B = 67884431470354 (mod 79164837199872), clock 43, endpoint 26909489945 + 31381059609 z. -/
def route1924 : Chain :=
  ⟨⟨67884431470354, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67884431470354 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 7193606 (mod 8388608): B = 67887385308946 (mod 79164837199872), clock 43, endpoint 80731982549 + 94143178827 z. -/
def route1925 : Chain :=
  ⟨⟨67887385308946, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67887385308946 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 7193660 (mod 8388608): B = 67887894916882 (mod 79164837199872), clock 43, endpoint 726593297186 + 847288609443 z. -/
def route1926 : Chain :=
  ⟨⟨67887894916882, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67887894916882 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 7194595 (mod 8388608): B = 67896718683922 (mod 79164837199872), clock 43, endpoint 242229245519 + 282429536481 z. -/
def route1927 : Chain :=
  ⟨⟨67896718683922, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67896718683922 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 7194755 (mod 8388608): B = 67898228633362 (mod 79164837199872), clock 43, endpoint 80744877479 + 94143178827 z. -/
def route1928 : Chain :=
  ⟨⟨67898228633362, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67898228633362 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 7195006 (mod 8388608): B = 67900597366546 (mod 79164837199872), clock 43, endpoint 726729249476 + 847288609443 z. -/
def route1929 : Chain :=
  ⟨⟨67900597366546, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67900597366546 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 7195011 (mod 8388608): B = 67900644552466 (mod 79164837199872), clock 43, endpoint 726729754499 + 847288609443 z. -/
def route1930 : Chain :=
  ⟨⟨67900644552466, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67900644552466 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 7195441 (mod 8388608): B = 67904702541586 (mod 79164837199872), clock 43, endpoint 8972508476 + 10460353203 z. -/
def route1931 : Chain :=
  ⟨⟨67904702541586, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67904702541586 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 7195442 (mod 8388608): B = 67904711978770 (mod 79164837199872), clock 43, endpoint 242257762505 + 282429536481 z. -/
def route1932 : Chain :=
  ⟨⟨67904711978770, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67904711978770 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 7195519 (mod 8388608): B = 67905438641938 (mod 79164837199872), clock 43, endpoint 80753451653 + 94143178827 z. -/
def route1933 : Chain :=
  ⟨⟨67905438641938, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67905438641938 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 7195631 (mod 8388608): B = 67906495606546 (mod 79164837199872), clock 43, endpoint 8972745401 + 10460353203 z. -/
def route1934 : Chain :=
  ⟨⟨67906495606546, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67906495606546 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 7195805 (mod 8388608): B = 67908137676562 (mod 79164837199872), clock 43, endpoint 80756661359 + 94143178827 z. -/
def route1935 : Chain :=
  ⟨⟨67908137676562, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67908137676562 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 7196146 (mod 8388608): B = 67911355756306 (mod 79164837199872), clock 43, endpoint 80760488312 + 94143178827 z. -/
def route1936 : Chain :=
  ⟨⟨67911355756306, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67911355756306 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 7196267 (mod 8388608): B = 67912497655570 (mod 79164837199872), clock 43, endpoint 242285538791 + 282429536481 z. -/
def route1937 : Chain :=
  ⟨⟨67912497655570, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67912497655570 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 7196823 (mod 8388608): B = 67917744729874 (mod 79164837199872), clock 43, endpoint 242304258323 + 282429536481 z. -/
def route1938 : Chain :=
  ⟨⟨67917744729874, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67917744729874 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 7196950 (mod 8388608): B = 67918943252242 (mod 79164837199872), clock 43, endpoint 242308534187 + 282429536481 z. -/
def route1939 : Chain :=
  ⟨⟨67918943252242, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67918943252242 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 7197051 (mod 8388608): B = 67919896407826 (mod 79164837199872), clock 43, endpoint 80770644893 + 94143178827 z. -/
def route1940 : Chain :=
  ⟨⟨67919896407826, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67919896407826 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 7197074 (mod 8388608): B = 67920113463058 (mod 79164837199872), clock 43, endpoint 8974544780 + 10460353203 z. -/
def route1941 : Chain :=
  ⟨⟨67920113463058, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67920113463058 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 7197161 (mod 8388608): B = 67920934498066 (mod 79164837199872), clock 43, endpoint 80771879396 + 94143178827 z. -/
def route1942 : Chain :=
  ⟨⟨67920934498066, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67920934498066 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 7197389 (mod 8388608): B = 67923086176018 (mod 79164837199872), clock 43, endpoint 8974937576 + 10460353203 z. -/
def route1943 : Chain :=
  ⟨⟨67923086176018, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67923086176018 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 7197540 (mod 8388608): B = 67924511190802 (mod 79164837199872), clock 43, endpoint 80776132814 + 94143178827 z. -/
def route1944 : Chain :=
  ⟨⟨67924511190802, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67924511190802 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 7197645 (mod 8388608): B = 67925502095122 (mod 79164837199872), clock 43, endpoint 80777311202 + 94143178827 z. -/
def route1945 : Chain :=
  ⟨⟨67925502095122, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67925502095122 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 7197710 (mod 8388608): B = 67926115512082 (mod 79164837199872), clock 43, endpoint 727002366113 + 847288609443 z. -/
def route1946 : Chain :=
  ⟨⟨67926115512082, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67926115512082 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 7197743 (mod 8388608): B = 67926426939154 (mod 79164837199872), clock 43, endpoint 26926137011 + 31381059609 z. -/
def route1947 : Chain :=
  ⟨⟨67926426939154, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67926426939154 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 7197938 (mod 8388608): B = 67928267190034 (mod 79164837199872), clock 43, endpoint 242341798394 + 282429536481 z. -/
def route1948 : Chain :=
  ⟨⟨67928267190034, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67928267190034 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 7197948 (mod 8388608): B = 67928361561874 (mod 79164837199872), clock 43, endpoint 242342135075 + 282429536481 z. -/
def route1949 : Chain :=
  ⟨⟨67928361561874, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67928361561874 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 7197981 (mod 8388608): B = 67928672988946 (mod 79164837199872), clock 43, endpoint 8975675783 + 10460353203 z. -/
def route1950 : Chain :=
  ⟨⟨67928672988946, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67928672988946 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 7198722 (mod 8388608): B = 67935665942290 (mod 79164837199872), clock 43, endpoint 80789398094 + 94143178827 z. -/
def route1951 : Chain :=
  ⟨⟨67935665942290, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67935665942290 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 7198896 (mod 8388608): B = 67937308012306 (mod 79164837199872), clock 43, endpoint 80791350851 + 94143178827 z. -/
def route1952 : Chain :=
  ⟨⟨67937308012306, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67937308012306 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 7199000 (mod 8388608): B = 67938289479442 (mod 79164837199872), clock 43, endpoint 80792518016 + 94143178827 z. -/
def route1953 : Chain :=
  ⟨⟨67938289479442, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67938289479442 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 7199138 (mod 8388608): B = 67939591810834 (mod 79164837199872), clock 43, endpoint 727146600788 + 847288609443 z. -/
def route1954 : Chain :=
  ⟨⟨67939591810834, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67939591810834 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 7199211 (mod 8388608): B = 67940280725266 (mod 79164837199872), clock 43, endpoint 80794886015 + 94143178827 z. -/
def route1955 : Chain :=
  ⟨⟨67940280725266, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67940280725266 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 7199383 (mod 8388608): B = 67941903920914 (mod 79164837199872), clock 43, endpoint 80796816326 + 94143178827 z. -/
def route1956 : Chain :=
  ⟨⟨67941903920914, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67941903920914 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 7199634 (mod 8388608): B = 67944272654098 (mod 79164837199872), clock 43, endpoint 80799633236 + 94143178827 z. -/
def route1957 : Chain :=
  ⟨⟨67944272654098, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67944272654098 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 7200034 (mod 8388608): B = 67948047527698 (mod 79164837199872), clock 43, endpoint 8978235815 + 10460353203 z. -/
def route1958 : Chain :=
  ⟨⟨67948047527698, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67948047527698 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 7200145 (mod 8388608): B = 67949095055122 (mod 79164837199872), clock 43, endpoint 242416104164 + 282429536481 z. -/
def route1959 : Chain :=
  ⟨⟨67949095055122, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67949095055122 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 7201219 (mod 8388608): B = 67959230590738 (mod 79164837199872), clock 43, endpoint 727356791510 + 847288609443 z. -/
def route1960 : Chain :=
  ⟨⟨67959230590738, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67959230590738 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 7201286 (mod 8388608): B = 67959862882066 (mod 79164837199872), clock 43, endpoint 26939391068 + 31381059609 z. -/
def route1961 : Chain :=
  ⟨⟨67959862882066, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67959862882066 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 7201472 (mod 8388608): B = 67961618198290 (mod 79164837199872), clock 43, endpoint 80820260633 + 94143178827 z. -/
def route1962 : Chain :=
  ⟨⟨67961618198290, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67961618198290 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 7201533 (mod 8388608): B = 67962193866514 (mod 79164837199872), clock 43, endpoint 8980105025 + 10460353203 z. -/
def route1963 : Chain :=
  ⟨⟨67962193866514, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67962193866514 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 7201849 (mod 8388608): B = 67965176016658 (mod 79164837199872), clock 43, endpoint 26941497203 + 31381059609 z. -/
def route1964 : Chain :=
  ⟨⟨67965176016658, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67965176016658 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 7202537 (mod 8388608): B = 67971668799250 (mod 79164837199872), clock 43, endpoint 242496638561 + 282429536481 z. -/
def route1965 : Chain :=
  ⟨⟨67971668799250, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67971668799250 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 7202717 (mod 8388608): B = 67973367492370 (mod 79164837199872), clock 43, endpoint 8981581439 + 10460353203 z. -/
def route1966 : Chain :=
  ⟨⟨67973367492370, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67973367492370 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 7202761 (mod 8388608): B = 67973782728466 (mod 79164837199872), clock 43, endpoint 80834726747 + 94143178827 z. -/
def route1967 : Chain :=
  ⟨⟨67973782728466, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67973782728466 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 7202776 (mod 8388608): B = 67973924286226 (mod 79164837199872), clock 43, endpoint 2182542167369 + 2541865828329 z. -/
def route1968 : Chain :=
  ⟨⟨67973924286226, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67973924286226 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 7203033 (mod 8388608): B = 67976349642514 (mod 79164837199872), clock 43, endpoint 26945926445 + 31381059609 z. -/
def route1969 : Chain :=
  ⟨⟨67976349642514, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67976349642514 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 7203143 (mod 8388608): B = 67977387732754 (mod 79164837199872), clock 43, endpoint 80839013834 + 94143178827 z. -/
def route1970 : Chain :=
  ⟨⟨67977387732754, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67977387732754 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 7203158 (mod 8388608): B = 67977529290514 (mod 79164837199872), clock 43, endpoint 2182657918718 + 2541865828329 z. -/
def route1971 : Chain :=
  ⟨⟨67977529290514, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67977529290514 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 7203264 (mod 8388608): B = 67978529632018 (mod 79164837199872), clock 43, endpoint 727563346067 + 847288609443 z. -/
def route1972 : Chain :=
  ⟨⟨67978529632018, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67978529632018 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 7203406 (mod 8388608): B = 67979869712146 (mod 79164837199872), clock 43, endpoint 242525896247 + 282429536481 z. -/
def route1973 : Chain :=
  ⟨⟨67979869712146, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67979869712146 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 7203665 (mod 8388608): B = 67982313942802 (mod 79164837199872), clock 43, endpoint 80844872105 + 94143178827 z. -/
def route1974 : Chain :=
  ⟨⟨67982313942802, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67982313942802 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 7203839 (mod 8388608): B = 67983956012818 (mod 79164837199872), clock 43, endpoint 80846824862 + 94143178827 z. -/
def route1975 : Chain :=
  ⟨⟨67983956012818, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67983956012818 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 7204062 (mod 8388608): B = 67986060504850 (mod 79164837199872), clock 43, endpoint 727643947796 + 847288609443 z. -/
def route1976 : Chain :=
  ⟨⟨67986060504850, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67986060504850 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 7204067 (mod 8388608): B = 67986107690770 (mod 79164837199872), clock 43, endpoint 242548150940 + 282429536481 z. -/
def route1977 : Chain :=
  ⟨⟨67986107690770, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67986107690770 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 7204141 (mod 8388608): B = 67986806042386 (mod 79164837199872), clock 43, endpoint 26950071377 + 31381059609 z. -/
def route1978 : Chain :=
  ⟨⟨67986806042386, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67986806042386 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 7204208 (mod 8388608): B = 67987438333714 (mod 79164837199872), clock 43, endpoint 727658694479 + 847288609443 z. -/
def route1979 : Chain :=
  ⟨⟨67987438333714, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67987438333714 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 7205524 (mod 8388608): B = 67999857667858 (mod 79164837199872), clock 43, endpoint 727791616628 + 847288609443 z. -/
def route1980 : Chain :=
  ⟨⟨67999857667858, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67999857667858 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 7205537 (mod 8388608): B = 67999980351250 (mod 79164837199872), clock 43, endpoint 242597643230 + 282429536481 z. -/
def route1981 : Chain :=
  ⟨⟨67999980351250, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67999980351250 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 7205630 (mod 8388608): B = 68000858009362 (mod 79164837199872), clock 43, endpoint 242600774375 + 282429536481 z. -/
def route1982 : Chain :=
  ⟨⟨68000858009362, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68000858009362 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 7205707 (mod 8388608): B = 68001584672530 (mod 79164837199872), clock 43, endpoint 26955929648 + 31381059609 z. -/
def route1983 : Chain :=
  ⟨⟨68001584672530, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68001584672530 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 7205789 (mod 8388608): B = 68002358521618 (mod 79164837199872), clock 43, endpoint 80868709208 + 94143178827 z. -/
def route1984 : Chain :=
  ⟨⟨68002358521618, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68002358521618 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 7205954 (mod 8388608): B = 68003915656978 (mod 79164837199872), clock 43, endpoint 8985617885 + 10460353203 z. -/
def route1985 : Chain :=
  ⟨⟨68003915656978, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68003915656978 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 7206872 (mod 8388608): B = 68012578991890 (mod 79164837199872), clock 43, endpoint 80880863438 + 94143178827 z. -/
def route1986 : Chain :=
  ⟨⟨68012578991890, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68012578991890 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 7207101 (mod 8388608): B = 68014740107026 (mod 79164837199872), clock 43, endpoint 26961144482 + 31381059609 z. -/
def route1987 : Chain :=
  ⟨⟨68014740107026, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68014740107026 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 7207483 (mod 8388608): B = 68018345111314 (mod 79164837199872), clock 43, endpoint 26962573511 + 31381059609 z. -/
def route1988 : Chain :=
  ⟨⟨68018345111314, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68018345111314 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 7207634 (mod 8388608): B = 68019770126098 (mod 79164837199872), clock 43, endpoint 80889415166 + 94143178827 z. -/
def route1989 : Chain :=
  ⟨⟨68019770126098, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68019770126098 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 7207741 (mod 8388608): B = 68020779904786 (mod 79164837199872), clock 43, endpoint 80890616000 + 94143178827 z. -/
def route1990 : Chain :=
  ⟨⟨68020779904786, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68020779904786 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 7207894 (mod 8388608): B = 68022223793938 (mod 79164837199872), clock 43, endpoint 242676999236 + 282429536481 z. -/
def route1991 : Chain :=
  ⟨⟨68022223793938, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68022223793938 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 7207927 (mod 8388608): B = 68022535221010 (mod 79164837199872), clock 43, endpoint 2184102992576 + 2541865828329 z. -/
def route1992 : Chain :=
  ⟨⟨68022535221010, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68022535221010 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 7207935 (mod 8388608): B = 68022610718482 (mod 79164837199872), clock 43, endpoint 26964264404 + 31381059609 z. -/
def route1993 : Chain :=
  ⟨⟨68022610718482, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68022610718482 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 7207939 (mod 8388608): B = 68022648467218 (mod 79164837199872), clock 43, endpoint 242678514305 + 282429536481 z. -/
def route1994 : Chain :=
  ⟨⟨68022648467218, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68022648467218 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 7208015 (mod 8388608): B = 68023365693202 (mod 79164837199872), clock 43, endpoint 728043219272 + 847288609443 z. -/
def route1995 : Chain :=
  ⟨⟨68023365693202, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68023365693202 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 7208285 (mod 8388608): B = 68025913732882 (mod 79164837199872), clock 43, endpoint 26965573724 + 31381059609 z. -/
def route1996 : Chain :=
  ⟨⟨68025913732882, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68025913732882 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 7208361 (mod 8388608): B = 68026630958866 (mod 79164837199872), clock 43, endpoint 26965858034 + 31381059609 z. -/
def route1997 : Chain :=
  ⟨⟨68026630958866, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68026630958866 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 7208798 (mod 8388608): B = 68030755008274 (mod 79164837199872), clock 43, endpoint 242707435310 + 282429536481 z. -/
def route1998 : Chain :=
  ⟨⟨68030755008274, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68030755008274 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 7208810 (mod 8388608): B = 68030868254482 (mod 79164837199872), clock 43, endpoint 26967537704 + 31381059609 z. -/
def route1999 : Chain :=
  ⟨⟨68030868254482, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68030868254482 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 7208818 (mod 8388608): B = 68030943751954 (mod 79164837199872), clock 43, endpoint 80902702892 + 94143178827 z. -/
def route2000 : Chain :=
  ⟨⟨68030943751954, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68030943751954 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 7209076 (mod 8388608): B = 68033378545426 (mod 79164837199872), clock 43, endpoint 242716795076 + 282429536481 z. -/
def route2001 : Chain :=
  ⟨⟨68033378545426, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68033378545426 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 7209634 (mod 8388608): B = 68038644494098 (mod 79164837199872), clock 43, endpoint 242735581946 + 282429536481 z. -/
def route2002 : Chain :=
  ⟨⟨68038644494098, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68038644494098 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 7209746 (mod 8388608): B = 68039701458706 (mod 79164837199872), clock 43, endpoint 26971039199 + 31381059609 z. -/
def route2003 : Chain :=
  ⟨⟨68039701458706, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68039701458706 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 7209896 (mod 8388608): B = 68041117036306 (mod 79164837199872), clock 43, endpoint 80914801007 + 94143178827 z. -/
def route2004 : Chain :=
  ⟨⟨68041117036306, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68041117036306 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 7210324 (mod 8388608): B = 68045156151058 (mod 79164837199872), clock 43, endpoint 728276439059 + 847288609443 z. -/
def route2005 : Chain :=
  ⟨⟨68045156151058, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68045156151058 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 7210353 (mod 8388608): B = 68045429829394 (mod 79164837199872), clock 43, endpoint 242759789399 + 282429536481 z. -/
def route2006 : Chain :=
  ⟨⟨68045429829394, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68045429829394 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 7210364 (mod 8388608): B = 68045533638418 (mod 79164837199872), clock 43, endpoint 242760159749 + 282429536481 z. -/
def route2007 : Chain :=
  ⟨⟨68045533638418, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68045533638418 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 7210840 (mod 8388608): B = 68050025738002 (mod 79164837199872), clock 43, endpoint 242776185824 + 282429536481 z. -/
def route2008 : Chain :=
  ⟨⟨68050025738002, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68050025738002 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 7210863 (mod 8388608): B = 68050242793234 (mod 79164837199872), clock 43, endpoint 242776960202 + 282429536481 z. -/
def route2009 : Chain :=
  ⟨⟨68050242793234, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68050242793234 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 7210996 (mod 8388608): B = 68051497938706 (mod 79164837199872), clock 43, endpoint 728344314200 + 847288609443 z. -/
def route2010 : Chain :=
  ⟨⟨68051497938706, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68051497938706 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 7211200 (mod 8388608): B = 68053423124242 (mod 79164837199872), clock 43, endpoint 242788306385 + 282429536481 z. -/
def route2011 : Chain :=
  ⟨⟨68053423124242, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68053423124242 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 7211290 (mod 8388608): B = 68054272470802 (mod 79164837199872), clock 43, endpoint 80930445509 + 94143178827 z. -/
def route2012 : Chain :=
  ⟨⟨68054272470802, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68054272470802 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 7211604 (mod 8388608): B = 68057235746578 (mod 79164837199872), clock 43, endpoint 2185217175122 + 2541865828329 z. -/
def route2013 : Chain :=
  ⟨⟨68057235746578, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68057235746578 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 7211830 (mod 8388608): B = 68059368550162 (mod 79164837199872), clock 43, endpoint 242809517366 + 282429536481 z. -/
def route2014 : Chain :=
  ⟨⟨68059368550162, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68059368550162 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 7211847 (mod 8388608): B = 68059528982290 (mod 79164837199872), clock 43, endpoint 80936696576 + 94143178827 z. -/
def route2015 : Chain :=
  ⟨⟨68059528982290, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68059528982290 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 7212907 (mod 8388608): B = 68069532397330 (mod 79164837199872), clock 43, endpoint 242845778045 + 282429536481 z. -/
def route2016 : Chain :=
  ⟨⟨68069532397330, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68069532397330 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 7212983 (mod 8388608): B = 68070249623314 (mod 79164837199872), clock 43, endpoint 26983148537 + 31381059609 z. -/
def route2017 : Chain :=
  ⟨⟨68070249623314, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68070249623314 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 7212992 (mod 8388608): B = 68070334557970 (mod 79164837199872), clock 43, endpoint 728545919528 + 847288609443 z. -/
def route2018 : Chain :=
  ⟨⟨68070334557970, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68070334557970 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 7213053 (mod 8388608): B = 68070910226194 (mod 79164837199872), clock 43, endpoint 26983410401 + 31381059609 z. -/
def route2019 : Chain :=
  ⟨⟨68070910226194, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68070910226194 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 7213219 (mod 8388608): B = 68072476798738 (mod 79164837199872), clock 43, endpoint 242856282530 + 282429536481 z. -/
def route2020 : Chain :=
  ⟨⟨68072476798738, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68072476798738 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 7213297 (mod 8388608): B = 68073212899090 (mod 79164837199872), clock 43, endpoint 8994774395 + 10460353203 z. -/
def route2021 : Chain :=
  ⟨⟨68073212899090, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68073212899090 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 7213518 (mod 8388608): B = 68075298516754 (mod 79164837199872), clock 43, endpoint 80955449777 + 94143178827 z. -/
def route2022 : Chain :=
  ⟨⟨68075298516754, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68075298516754 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 7213985 (mod 8388608): B = 68079705681682 (mod 79164837199872), clock 43, endpoint 242882072390 + 282429536481 z. -/
def route2023 : Chain :=
  ⟨⟨68079705681682, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68079705681682 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 7214250 (mod 8388608): B = 68082206535442 (mod 79164837199872), clock 43, endpoint 80963664824 + 94143178827 z. -/
def route2024 : Chain :=
  ⟨⟨68082206535442, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68082206535442 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 7214318 (mod 8388608): B = 68082848263954 (mod 79164837199872), clock 43, endpoint 80964427970 + 94143178827 z. -/
def route2025 : Chain :=
  ⟨⟨68082848263954, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68082848263954 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 7215421 (mod 8388608): B = 68093257477906 (mod 79164837199872), clock 43, endpoint 26992268885 + 31381059609 z. -/
def route2026 : Chain :=
  ⟨⟨68093257477906, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68093257477906 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 7215437 (mod 8388608): B = 68093408472850 (mod 79164837199872), clock 43, endpoint 80976986219 + 94143178827 z. -/
def route2027 : Chain :=
  ⟨⟨68093408472850, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68093408472850 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 7215599 (mod 8388608): B = 68094937296658 (mod 79164837199872), clock 43, endpoint 26992934768 + 31381059609 z. -/
def route2028 : Chain :=
  ⟨⟨68094937296658, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68094937296658 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 7215629 (mod 8388608): B = 68095220412178 (mod 79164837199872), clock 43, endpoint 26993046995 + 31381059609 z. -/
def route2029 : Chain :=
  ⟨⟨68095220412178, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68095220412178 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 7215876 (mod 8388608): B = 68097551396626 (mod 79164837199872), clock 43, endpoint 242945739002 + 282429536481 z. -/
def route2030 : Chain :=
  ⟨⟨68097551396626, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68097551396626 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 7216024 (mod 8388608): B = 68098948099858 (mod 79164837199872), clock 43, endpoint 80983573967 + 94143178827 z. -/
def route2031 : Chain :=
  ⟨⟨68098948099858, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68098948099858 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 7216785 (mod 8388608): B = 68106129796882 (mod 79164837199872), clock 43, endpoint 242976343418 + 282429536481 z. -/
def route2032 : Chain :=
  ⟨⟨68106129796882, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68106129796882 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 7217165 (mod 8388608): B = 68109715926802 (mod 79164837199872), clock 43, endpoint 26998793039 + 31381059609 z. -/
def route2033 : Chain :=
  ⟨⟨68109715926802, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68109715926802 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 7217292 (mod 8388608): B = 68110914449170 (mod 79164837199872), clock 43, endpoint 242993413208 + 282429536481 z. -/
def route2034 : Chain :=
  ⟨⟨68110914449170, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68110914449170 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 7217474 (mod 8388608): B = 68112632016658 (mod 79164837199872), clock 43, endpoint 26999948981 + 31381059609 z. -/
def route2035 : Chain :=
  ⟨⟨68112632016658, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68112632016658 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 7217487 (mod 8388608): B = 68112754700050 (mod 79164837199872), clock 43, endpoint 80999992838 + 94143178827 z. -/
def route2036 : Chain :=
  ⟨⟨68112754700050, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68112754700050 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 7217555 (mod 8388608): B = 68113396428562 (mod 79164837199872), clock 43, endpoint 81000755984 + 94143178827 z. -/
def route2037 : Chain :=
  ⟨⟨68113396428562, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68113396428562 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 7217919 (mod 8388608): B = 68116831563538 (mod 79164837199872), clock 43, endpoint 243014523185 + 282429536481 z. -/
def route2038 : Chain :=
  ⟨⟨68116831563538, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68116831563538 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 7218066 (mod 8388608): B = 68118218829586 (mod 79164837199872), clock 43, endpoint 27002163602 + 31381059609 z. -/
def route2039 : Chain :=
  ⟨⟨68118218829586, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68118218829586 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 7218179 (mod 8388608): B = 68119285231378 (mod 79164837199872), clock 43, endpoint 729069830768 + 847288609443 z. -/
def route2040 : Chain :=
  ⟨⟨68119285231378, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68119285231378 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 7218295 (mod 8388608): B = 68120379944722 (mod 79164837199872), clock 43, endpoint 729081547310 + 847288609443 z. -/
def route2041 : Chain :=
  ⟨⟨68120379944722, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68120379944722 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 7218359 (mod 8388608): B = 68120983924498 (mod 79164837199872), clock 43, endpoint 81009779069 + 94143178827 z. -/
def route2042 : Chain :=
  ⟨⟨68120983924498, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68120983924498 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 7218461 (mod 8388608): B = 68121946517266 (mod 79164837199872), clock 43, endpoint 81010923788 + 94143178827 z. -/
def route2043 : Chain :=
  ⟨⟨68121946517266, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68121946517266 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 7219533 (mod 8388608): B = 68132063178514 (mod 79164837199872), clock 43, endpoint 27007651523 + 31381059609 z. -/
def route2044 : Chain :=
  ⟨⟨68132063178514, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68132063178514 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 7219810 (mod 8388608): B = 68134677278482 (mod 79164837199872), clock 43, endpoint 27008687756 + 31381059609 z. -/
def route2045 : Chain :=
  ⟨⟨68134677278482, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68134677278482 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 7220018 (mod 8388608): B = 68136640212754 (mod 79164837199872), clock 43, endpoint 2187766735085 + 2541865828329 z. -/
def route2046 : Chain :=
  ⟨⟨68136640212754, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68136640212754 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 7220123 (mod 8388608): B = 68137631117074 (mod 79164837199872), clock 43, endpoint 243088727951 + 282429536481 z. -/
def route2047 : Chain :=
  ⟨⟨68137631117074, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68137631117074 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 7220340 (mod 8388608): B = 68139678986002 (mod 79164837199872), clock 43, endpoint 81032011319 + 94143178827 z. -/
def route2048 : Chain :=
  ⟨⟨68139678986002, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68139678986002 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 7220987 (mod 8388608): B = 68145784844050 (mod 79164837199872), clock 43, endpoint 729353451890 + 847288609443 z. -/
def route2049 : Chain :=
  ⟨⟨68145784844050, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68145784844050 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 7221026 (mod 8388608): B = 68146152894226 (mod 79164837199872), clock 43, endpoint 27013236707 + 31381059609 z. -/
def route2050 : Chain :=
  ⟨⟨68146152894226, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68146152894226 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 7221090 (mod 8388608): B = 68146756874002 (mod 79164837199872), clock 43, endpoint 243121285127 + 282429536481 z. -/
def route2051 : Chain :=
  ⟨⟨68146756874002, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68146756874002 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 7221122 (mod 8388608): B = 68147058863890 (mod 79164837199872), clock 43, endpoint 243122362508 + 282429536481 z. -/
def route2052 : Chain :=
  ⟨⟨68147058863890, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68147058863890 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 7221209 (mod 8388608): B = 68147879898898 (mod 79164837199872), clock 43, endpoint 3001546811 + 3486784401 z. -/
def route2053 : Chain :=
  ⟨⟨68147879898898, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68147879898898 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 7221411 (mod 8388608): B = 68149786210066 (mod 79164837199872), clock 43, endpoint 243132092624 + 282429536481 z. -/
def route2054 : Chain :=
  ⟨⟨68149786210066, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68149786210066 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 7221419 (mod 8388608): B = 68149861707538 (mod 79164837199872), clock 43, endpoint 81044120657 + 94143178827 z. -/
def route2055 : Chain :=
  ⟨⟨68149861707538, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68149861707538 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 7221454 (mod 8388608): B = 68150192008978 (mod 79164837199872), clock 43, endpoint 81044513453 + 94143178827 z. -/
def route2056 : Chain :=
  ⟨⟨68150192008978, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68150192008978 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 7221895 (mod 8388608): B = 68154353807122 (mod 79164837199872), clock 43, endpoint 27016487561 + 31381059609 z. -/
def route2057 : Chain :=
  ⟨⟨68154353807122, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68154353807122 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 7222343 (mod 8388608): B = 68158581665554 (mod 79164837199872), clock 43, endpoint 243163471409 + 282429536481 z. -/
def route2058 : Chain :=
  ⟨⟨68158581665554, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68158581665554 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 7222697 (mod 8388608): B = 68161922428690 (mod 79164837199872), clock 43, endpoint 27019487774 + 31381059609 z. -/
def route2059 : Chain :=
  ⟨⟨68161922428690, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68161922428690 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 7223009 (mod 8388608): B = 68164866830098 (mod 79164837199872), clock 43, endpoint 27020654939 + 31381059609 z. -/
def route2060 : Chain :=
  ⟨⟨68164866830098, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68164866830098 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 7223019 (mod 8388608): B = 68164961201938 (mod 79164837199872), clock 43, endpoint 729558693389 + 847288609443 z. -/
def route2061 : Chain :=
  ⟨⟨68164961201938, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68164961201938 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 7223024 (mod 8388608): B = 68165008387858 (mod 79164837199872), clock 43, endpoint 243186399470 + 282429536481 z. -/
def route2062 : Chain :=
  ⟨⟨68165008387858, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68165008387858 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 7223035 (mod 8388608): B = 68165112196882 (mod 79164837199872), clock 43, endpoint 2188680928382 + 2541865828329 z. -/
def route2063 : Chain :=
  ⟨⟨68165112196882, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68165112196882 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 7223124 (mod 8388608): B = 68165952106258 (mod 79164837199872), clock 43, endpoint 2188707896627 + 2541865828329 z. -/
def route2064 : Chain :=
  ⟨⟨68165952106258, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68165952106258 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 7223180 (mod 8388608): B = 68166480588562 (mod 79164837199872), clock 43, endpoint 729574955138 + 847288609443 z. -/
def route2065 : Chain :=
  ⟨⟨68166480588562, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68166480588562 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 7223954 (mod 8388608): B = 68173784968978 (mod 79164837199872), clock 43, endpoint 27024190103 + 31381059609 z. -/
def route2066 : Chain :=
  ⟨⟨68173784968978, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68173784968978 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 7224196 (mod 8388608): B = 68176068767506 (mod 79164837199872), clock 43, endpoint 243225858629 + 282429536481 z. -/
def route2067 : Chain :=
  ⟨⟨68176068767506, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68176068767506 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 7224269 (mod 8388608): B = 68176757681938 (mod 79164837199872), clock 43, endpoint 27025368491 + 31381059609 z. -/
def route2068 : Chain :=
  ⟨⟨68176757681938, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68176757681938 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 7224579 (mod 8388608): B = 68179683208978 (mod 79164837199872), clock 43, endpoint 243238753559 + 282429536481 z. -/
def route2069 : Chain :=
  ⟨⟨68179683208978, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68179683208978 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 7224695 (mod 8388608): B = 68180777922322 (mod 79164837199872), clock 43, endpoint 243242659073 + 282429536481 z. -/
def route2070 : Chain :=
  ⟨⟨68180777922322, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68180777922322 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 7225107 (mod 8388608): B = 68184666042130 (mod 79164837199872), clock 43, endpoint 729769591145 + 847288609443 z. -/
def route2071 : Chain :=
  ⟨⟨68184666042130, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68184666042130 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 7225342 (mod 8388608): B = 68186883780370 (mod 79164837199872), clock 43, endpoint 27029382491 + 31381059609 z. -/
def route2072 : Chain :=
  ⟨⟨68186883780370, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68186883780370 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 7225627 (mod 8388608): B = 68189573377810 (mod 79164837199872), clock 43, endpoint 243274037858 + 282429536481 z. -/
def route2073 : Chain :=
  ⟨⟨68189573377810, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68189573377810 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 7225840 (mod 8388608): B = 68191583498002 (mod 79164837199872), clock 43, endpoint 81093736397 + 94143178827 z. -/
def route2074 : Chain :=
  ⟨⟨68191583498002, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68191583498002 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 7225942 (mod 8388608): B = 68192546090770 (mod 79164837199872), clock 43, endpoint 729853930046 + 847288609443 z. -/
def route2075 : Chain :=
  ⟨⟨68192546090770, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68192546090770 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 7226045 (mod 8388608): B = 68193518120722 (mod 79164837199872), clock 43, endpoint 27032012354 + 31381059609 z. -/
def route2076 : Chain :=
  ⟨⟨68193518120722, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68193518120722 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 7226204 (mod 8388608): B = 68195018632978 (mod 79164837199872), clock 43, endpoint 243293464424 + 282429536481 z. -/
def route2077 : Chain :=
  ⟨⟨68195018632978, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68195018632978 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 7226569 (mod 8388608): B = 68198463205138 (mod 79164837199872), clock 43, endpoint 729917259977 + 847288609443 z. -/
def route2078 : Chain :=
  ⟨⟨68198463205138, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68198463205138 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 7226607 (mod 8388608): B = 68198821818130 (mod 79164837199872), clock 43, endpoint 81102344240 + 94143178827 z. -/
def route2079 : Chain :=
  ⟨⟨68198821818130, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68198821818130 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 7226921 (mod 8388608): B = 68201785093906 (mod 79164837199872), clock 43, endpoint 81105868181 + 94143178827 z. -/
def route2080 : Chain :=
  ⟨⟨68201785093906, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68201785093906 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 7226953 (mod 8388608): B = 68202087083794 (mod 79164837199872), clock 43, endpoint 729956045774 + 847288609443 z. -/
def route2081 : Chain :=
  ⟨⟨68202087083794, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68202087083794 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 7227131 (mod 8388608): B = 68203766902546 (mod 79164837199872), clock 43, endpoint 2189922073805 + 2541865828329 z. -/
def route2082 : Chain :=
  ⟨⟨68203766902546, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68203766902546 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 7227329 (mod 8388608): B = 68205635464978 (mod 79164837199872), clock 43, endpoint 243331341176 + 282429536481 z. -/
def route2083 : Chain :=
  ⟨⟨68205635464978, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68205635464978 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 7227427 (mod 8388608): B = 68206560309010 (mod 79164837199872), clock 43, endpoint 730003921985 + 847288609443 z. -/
def route2084 : Chain :=
  ⟨⟨68206560309010, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68206560309010 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 7227886 (mod 8388608): B = 68210891976466 (mod 79164837199872), clock 43, endpoint 243350094377 + 282429536481 z. -/
def route2085 : Chain :=
  ⟨⟨68210891976466, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68210891976466 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 7227945 (mod 8388608): B = 68211448770322 (mod 79164837199872), clock 43, endpoint 243352080803 + 282429536481 z. -/
def route2086 : Chain :=
  ⟨⟨68211448770322, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68211448770322 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 7228154 (mod 8388608): B = 68213421141778 (mod 79164837199872), clock 43, endpoint 243359117462 + 282429536481 z. -/
def route2087 : Chain :=
  ⟨⟨68213421141778, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68213421141778 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 7229150 (mod 8388608): B = 68222820577042 (mod 79164837199872), clock 43, endpoint 2190533859110 + 2541865828329 z. -/
def route2088 : Chain :=
  ⟨⟨68222820577042, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68222820577042 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 7229774 (mod 8388608): B = 68228709379858 (mod 79164837199872), clock 43, endpoint 81137886662 + 94143178827 z. -/
def route2089 : Chain :=
  ⟨⟨68228709379858, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68228709379858 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 7229806 (mod 8388608): B = 68229011369746 (mod 79164837199872), clock 43, endpoint 730244212103 + 847288609443 z. -/
def route2090 : Chain :=
  ⟨⟨68229011369746, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68229011369746 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 7229892 (mod 8388608): B = 68229822967570 (mod 79164837199872), clock 43, endpoint 730252898504 + 847288609443 z. -/
def route2091 : Chain :=
  ⟨⟨68229822967570, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68229822967570 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 7230212 (mod 8388608): B = 68232842866450 (mod 79164837199872), clock 43, endpoint 730285220000 + 847288609443 z. -/
def route2092 : Chain :=
  ⟨⟨68232842866450, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68232842866450 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 7230425 (mod 8388608): B = 68234852986642 (mod 79164837199872), clock 43, endpoint 27048397556 + 31381059609 z. -/
def route2093 : Chain :=
  ⟨⟨68234852986642, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68234852986642 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 7230877 (mod 8388608): B = 68239118593810 (mod 79164837199872), clock 43, endpoint 27050088449 + 31381059609 z. -/
def route2094 : Chain :=
  ⟨⟨68239118593810, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68239118593810 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 7230991 (mod 8388608): B = 68240194432786 (mod 79164837199872), clock 43, endpoint 27050514914 + 31381059609 z. -/
def route2095 : Chain :=
  ⟨⟨68240194432786, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68240194432786 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 7231335 (mod 8388608): B = 68243440824082 (mod 79164837199872), clock 43, endpoint 27051801788 + 31381059609 z. -/
def route2096 : Chain :=
  ⟨⟨68243440824082, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68243440824082 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 7231611 (mod 8388608): B = 68246045486866 (mod 79164837199872), clock 43, endpoint 243475508513 + 282429536481 z. -/
def route2097 : Chain :=
  ⟨⟨68246045486866, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68246045486866 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 7231727 (mod 8388608): B = 68247140200210 (mod 79164837199872), clock 43, endpoint 81159804677 + 94143178827 z. -/
def route2098 : Chain :=
  ⟨⟨68247140200210, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68247140200210 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 7231851 (mod 8388608): B = 68248310411026 (mod 79164837199872), clock 43, endpoint 27053732099 + 31381059609 z. -/
def route2099 : Chain :=
  ⟨⟨68248310411026, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68248310411026 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 7232036 (mod 8388608): B = 68250056290066 (mod 79164837199872), clock 43, endpoint 81163272503 + 94143178827 z. -/
def route2100 : Chain :=
  ⟨⟨68250056290066, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68250056290066 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 7232513 (mod 8388608): B = 68254557826834 (mod 79164837199872), clock 43, endpoint 27056208584 + 31381059609 z. -/
def route2101 : Chain :=
  ⟨⟨68254557826834, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68254557826834 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 7232959 (mod 8388608): B = 68258766810898 (mod 79164837199872), clock 43, endpoint 243520893281 + 282429536481 z. -/
def route2102 : Chain :=
  ⟨⟨68258766810898, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68258766810898 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 7233417 (mod 8388608): B = 68263089041170 (mod 79164837199872), clock 43, endpoint 27059590370 + 31381059609 z. -/
def route2103 : Chain :=
  ⟨⟨68263089041170, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68263089041170 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 7233548 (mod 8388608): B = 68264325312274 (mod 79164837199872), clock 43, endpoint 2191866514769 + 2541865828329 z. -/
def route2104 : Chain :=
  ⟨⟨68264325312274, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68264325312274 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 7233618 (mod 8388608): B = 68264985915154 (mod 79164837199872), clock 43, endpoint 2191887725753 + 2541865828329 z. -/
def route2105 : Chain :=
  ⟨⟨68264985915154, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68264985915154 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 7233743 (mod 8388608): B = 68266165563154 (mod 79164837199872), clock 43, endpoint 81182429723 + 94143178827 z. -/
def route2106 : Chain :=
  ⟨⟨68266165563154, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68266165563154 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 7233951 (mod 8388608): B = 68268128497426 (mod 79164837199872), clock 43, endpoint 27061588019 + 31381059609 z. -/
def route2107 : Chain :=
  ⟨⟨68268128497426, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68268128497426 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 7234079 (mod 8388608): B = 68269336456978 (mod 79164837199872), clock 43, endpoint 27062066855 + 31381059609 z. -/
def route2108 : Chain :=
  ⟨⟨68269336456978, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68269336456978 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 7234454 (mod 8388608): B = 68272875400978 (mod 79164837199872), clock 43, endpoint 243571227275 + 282429536481 z. -/
def route2109 : Chain :=
  ⟨⟨68272875400978, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68272875400978 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 7234543 (mod 8388608): B = 68273715310354 (mod 79164837199872), clock 43, endpoint 27063802640 + 31381059609 z. -/
def route2110 : Chain :=
  ⟨⟨68273715310354, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68273715310354 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 7234819 (mod 8388608): B = 68276319973138 (mod 79164837199872), clock 43, endpoint 730750548530 + 847288609443 z. -/
def route2111 : Chain :=
  ⟨⟨68276319973138, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68276319973138 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 7235263 (mod 8388608): B = 68280510082834 (mod 79164837199872), clock 43, endpoint 27066496097 + 31381059609 z. -/
def route2112 : Chain :=
  ⟨⟨68280510082834, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68280510082834 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 7235376 (mod 8388608): B = 68281576484626 (mod 79164837199872), clock 43, endpoint 730806808133 + 847288609443 z. -/
def route2113 : Chain :=
  ⟨⟨68281576484626, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68281576484626 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 7235440 (mod 8388608): B = 68282180464402 (mod 79164837199872), clock 43, endpoint 243604424144 + 282429536481 z. -/
def route2114 : Chain :=
  ⟨⟨68282180464402, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68282180464402 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 7236131 (mod 8388608): B = 68288701558546 (mod 79164837199872), clock 43, endpoint 730883066660 + 847288609443 z. -/
def route2115 : Chain :=
  ⟨⟨68288701558546, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68288701558546 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 7237124 (mod 8388608): B = 68298072682258 (mod 79164837199872), clock 43, endpoint 730983364301 + 847288609443 z. -/
def route2116 : Chain :=
  ⟨⟨68298072682258, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68298072682258 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 7237227 (mod 8388608): B = 68299044712210 (mod 79164837199872), clock 43, endpoint 81221529755 + 94143178827 z. -/
def route2117 : Chain :=
  ⟨⟨68299044712210, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68299044712210 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 7237291 (mod 8388608): B = 68299648691986 (mod 79164837199872), clock 43, endpoint 731000232083 + 847288609443 z. -/
def route2118 : Chain :=
  ⟨⟨68299648691986, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68299648691986 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 7237644 (mod 8388608): B = 68302980017938 (mod 79164837199872), clock 43, endpoint 2193107660192 + 2541865828329 z. -/
def route2119 : Chain :=
  ⟨⟨68302980017938, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68302980017938 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 7237838 (mod 8388608): B = 68304810831634 (mod 79164837199872), clock 43, endpoint 27076128950 + 31381059609 z. -/
def route2120 : Chain :=
  ⟨⟨68304810831634, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68304810831634 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 7237972 (mod 8388608): B = 68306075414290 (mod 79164837199872), clock 43, endpoint 731069016263 + 847288609443 z. -/
def route2121 : Chain :=
  ⟨⟨68306075414290, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68306075414290 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 7238039 (mod 8388608): B = 68306707705618 (mod 79164837199872), clock 43, endpoint 2193227350733 + 2541865828329 z. -/
def route2122 : Chain :=
  ⟨⟨68306707705618, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68306707705618 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 7238434 (mod 8388608): B = 68310435393298 (mod 79164837199872), clock 43, endpoint 243705226808 + 282429536481 z. -/
def route2123 : Chain :=
  ⟨⟨68310435393298, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68310435393298 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 7238460 (mod 8388608): B = 68310680760082 (mod 79164837199872), clock 43, endpoint 2193354919631 + 2541865828329 z. -/
def route2124 : Chain :=
  ⟨⟨68310680760082, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68310680760082 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 7238676 (mod 8388608): B = 68312719191826 (mod 79164837199872), clock 43, endpoint 731140123553 + 847288609443 z. -/
def route2125 : Chain :=
  ⟨⟨68312719191826, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68312719191826 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 7238911 (mod 8388608): B = 68314936930066 (mod 79164837199872), clock 43, endpoint 243721286552 + 282429536481 z. -/
def route2126 : Chain :=
  ⟨⟨68314936930066, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68314936930066 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 7238945 (mod 8388608): B = 68315257794322 (mod 79164837199872), clock 43, endpoint 243722431271 + 282429536481 z. -/
def route2127 : Chain :=
  ⟨⟨68315257794322, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68315257794322 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 7239697 (mod 8388608): B = 68322354556690 (mod 79164837199872), clock 43, endpoint 81249249926 + 94143178827 z. -/
def route2128 : Chain :=
  ⟨⟨68322354556690, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68322354556690 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 7239799 (mod 8388608): B = 68323317149458 (mod 79164837199872), clock 43, endpoint 81250394645 + 94143178827 z. -/
def route2129 : Chain :=
  ⟨⟨68323317149458, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68323317149458 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 7239812 (mod 8388608): B = 68323439832850 (mod 79164837199872), clock 43, endpoint 731254864862 + 847288609443 z. -/
def route2130 : Chain :=
  ⟨⟨68323439832850, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68323439832850 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 7240217 (mod 8388608): B = 68327261892370 (mod 79164837199872), clock 43, endpoint 81255085751 + 94143178827 z. -/
def route2131 : Chain :=
  ⟨⟨68327261892370, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68327261892370 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 7240298 (mod 8388608): B = 68328026304274 (mod 79164837199872), clock 43, endpoint 81255994793 + 94143178827 z. -/
def route2132 : Chain :=
  ⟨⟨68328026304274, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68328026304274 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 7240739 (mod 8388608): B = 68332188102418 (mod 79164837199872), clock 43, endpoint 81260944022 + 94143178827 z. -/
def route2133 : Chain :=
  ⟨⟨68332188102418, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68332188102418 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 7240836 (mod 8388608): B = 68333103509266 (mod 79164837199872), clock 43, endpoint 243786097883 + 282429536481 z. -/
def route2134 : Chain :=
  ⟨⟨68333103509266, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68333103509266 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 7240964 (mod 8388608): B = 68334311468818 (mod 79164837199872), clock 43, endpoint 243790407416 + 282429536481 z. -/
def route2135 : Chain :=
  ⟨⟨68334311468818, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68334311468818 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 7241120 (mod 8388608): B = 68335783669522 (mod 79164837199872), clock 43, endpoint 731386978976 + 847288609443 z. -/
def route2136 : Chain :=
  ⟨⟨68335783669522, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68335783669522 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 7241161 (mod 8388608): B = 68336170594066 (mod 79164837199872), clock 43, endpoint 81265680020 + 94143178827 z. -/
def route2137 : Chain :=
  ⟨⟨68336170594066, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68336170594066 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 7241295 (mod 8388608): B = 68337435176722 (mod 79164837199872), clock 43, endpoint 731404654796 + 847288609443 z. -/
def route2138 : Chain :=
  ⟨⟨68337435176722, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68337435176722 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 7242062 (mod 8388608): B = 68344673496850 (mod 79164837199872), clock 43, endpoint 81275791709 + 94143178827 z. -/
def route2139 : Chain :=
  ⟨⟨68344673496850, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68344673496850 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 7242388 (mod 8388608): B = 68347750018834 (mod 79164837199872), clock 43, endpoint 731515052900 + 847288609443 z. -/
def route2140 : Chain :=
  ⟨⟨68347750018834, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68347750018834 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 7242749 (mod 8388608): B = 68351156842258 (mod 79164837199872), clock 43, endpoint 27094500578 + 31381059609 z. -/
def route2141 : Chain :=
  ⟨⟨68351156842258, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68351156842258 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 7243400 (mod 8388608): B = 68357300449042 (mod 79164837199872), clock 43, endpoint 243872423210 + 282429536481 z. -/
def route2142 : Chain :=
  ⟨⟨68357300449042, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68357300449042 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 7243618 (mod 8388608): B = 68359357755154 (mod 79164837199872), clock 43, endpoint 27097751432 + 31381059609 z. -/
def route2143 : Chain :=
  ⟨⟨68359357755154, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68359357755154 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 7243696 (mod 8388608): B = 68360093855506 (mod 79164837199872), clock 43, endpoint 731647167014 + 847288609443 z. -/
def route2144 : Chain :=
  ⟨⟨68360093855506, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68360093855506 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 7243969 (mod 8388608): B = 68362670206738 (mod 79164837199872), clock 43, endpoint 243891580430 + 282429536481 z. -/
def route2145 : Chain :=
  ⟨⟨68362670206738, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68362670206738 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 7244411 (mod 8388608): B = 68366841442066 (mod 79164837199872), clock 43, endpoint 731719385354 + 847288609443 z. -/
def route2146 : Chain :=
  ⟨⟨68366841442066, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68366841442066 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 7244605 (mod 8388608): B = 68368672255762 (mod 79164837199872), clock 43, endpoint 81304331141 + 94143178827 z. -/
def route2147 : Chain :=
  ⟨⟨68368672255762, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68368672255762 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 7244713 (mod 8388608): B = 68369691471634 (mod 79164837199872), clock 43, endpoint 81305543198 + 94143178827 z. -/
def route2148 : Chain :=
  ⟨⟨68369691471634, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68369691471634 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 7245054 (mod 8388608): B = 68372909551378 (mod 79164837199872), clock 43, endpoint 731784331361 + 847288609443 z. -/
def route2149 : Chain :=
  ⟨⟨68372909551378, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68372909551378 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 7245057 (mod 8388608): B = 68372937862930 (mod 79164837199872), clock 43, endpoint 81309403820 + 94143178827 z. -/
def route2150 : Chain :=
  ⟨⟨68372937862930, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68372937862930 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 7245085 (mod 8388608): B = 68373202104082 (mod 79164837199872), clock 43, endpoint 27103239353 + 31381059609 z. -/
def route2151 : Chain :=
  ⟨⟨68373202104082, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68373202104082 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 7245161 (mod 8388608): B = 68373919330066 (mod 79164837199872), clock 43, endpoint 27103523663 + 31381059609 z. -/
def route2152 : Chain :=
  ⟨⟨68373919330066, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68373919330066 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 7245405 (mod 8388608): B = 68376222002962 (mod 79164837199872), clock 43, endpoint 81313309334 + 94143178827 z. -/
def route2153 : Chain :=
  ⟨⟨68376222002962, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68376222002962 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 7245732 (mod 8388608): B = 68379307962130 (mod 79164837199872), clock 43, endpoint 2195558437583 + 2541865828329 z. -/
def route2154 : Chain :=
  ⟨⟨68379307962130, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68379307962130 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 7246336 (mod 8388608): B = 68385008021266 (mod 79164837199872), clock 43, endpoint 243971273117 + 282429536481 z. -/
def route2155 : Chain :=
  ⟨⟨68385008021266, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68385008021266 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 7246446 (mod 8388608): B = 68386046111506 (mod 79164837199872), clock 43, endpoint 731924929865 + 847288609443 z. -/
def route2156 : Chain :=
  ⟨⟨68386046111506, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68386046111506 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 7246762 (mod 8388608): B = 68389028261650 (mod 79164837199872), clock 43, endpoint 81328538594 + 94143178827 z. -/
def route2157 : Chain :=
  ⟨⟨68389028261650, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68389028261650 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 7247003 (mod 8388608): B = 68391302622994 (mod 79164837199872), clock 43, endpoint 731981189468 + 847288609443 z. -/
def route2158 : Chain :=
  ⟨⟨68391302622994, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68391302622994 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 7247170 (mod 8388608): B = 68392878632722 (mod 79164837199872), clock 43, endpoint 27111039158 + 31381059609 z. -/
def route2159 : Chain :=
  ⟨⟨68392878632722, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68392878632722 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 7247243 (mod 8388608): B = 68393567547154 (mod 79164837199872), clock 43, endpoint 27111312245 + 31381059609 z. -/
def route2160 : Chain :=
  ⟨⟨68393567547154, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68393567547154 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 7247374 (mod 8388608): B = 68394803818258 (mod 79164837199872), clock 43, endpoint 732018662201 + 847288609443 z. -/
def route2161 : Chain :=
  ⟨⟨68394803818258, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68394803818258 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 7247530 (mod 8388608): B = 68396276018962 (mod 79164837199872), clock 43, endpoint 81337157660 + 94143178827 z. -/
def route2162 : Chain :=
  ⟨⟨68396276018962, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68396276018962 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 7247548 (mod 8388608): B = 68396445888274 (mod 79164837199872), clock 43, endpoint 732036237014 + 847288609443 z. -/
def route2163 : Chain :=
  ⟨⟨68396445888274, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68396445888274 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 7248537 (mod 8388608): B = 68405779263250 (mod 79164837199872), clock 43, endpoint 81348458960 + 94143178827 z. -/
def route2164 : Chain :=
  ⟨⟨68405779263250, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68405779263250 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 7248607 (mod 8388608): B = 68406439866130 (mod 79164837199872), clock 43, endpoint 81349244552 + 94143178827 z. -/
def route2165 : Chain :=
  ⟨⟨68406439866130, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68406439866130 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 7248937 (mod 8388608): B = 68409554136850 (mod 79164837199872), clock 43, endpoint 244058844170 + 282429536481 z. -/
def route2166 : Chain :=
  ⟨⟨68409554136850, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68409554136850 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 7249058 (mod 8388608): B = 68410696036114 (mod 79164837199872), clock 43, endpoint 732188754074 + 847288609443 z. -/
def route2167 : Chain :=
  ⟨⟨68410696036114, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68410696036114 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 7249295 (mod 8388608): B = 68412932648722 (mod 79164837199872), clock 43, endpoint 9039662867 + 10460353203 z. -/
def route2168 : Chain :=
  ⟨⟨68412932648722, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68412932648722 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 7249422 (mod 8388608): B = 68414131171090 (mod 79164837199872), clock 43, endpoint 2196676559315 + 2541865828329 z. -/
def route2169 : Chain :=
  ⟨⟨68414131171090, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68414131171090 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 7249478 (mod 8388608): B = 68414659653394 (mod 79164837199872), clock 43, endpoint 81359019560 + 94143178827 z. -/
def route2170 : Chain :=
  ⟨⟨68414659653394, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68414659653394 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 7249682 (mod 8388608): B = 68416584838930 (mod 79164837199872), clock 43, endpoint 244083926996 + 282429536481 z. -/
def route2171 : Chain :=
  ⟨⟨68416584838930, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68416584838930 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 7249828 (mod 8388608): B = 68417962667794 (mod 79164837199872), clock 43, endpoint 2196799583006 + 2541865828329 z. -/
def route2172 : Chain :=
  ⟨⟨68417962667794, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68417962667794 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 7250127 (mod 8388608): B = 68420784385810 (mod 79164837199872), clock 43, endpoint 27122101040 + 31381059609 z. -/
def route2173 : Chain :=
  ⟨⟨68420784385810, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68420784385810 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 7250302 (mod 8388608): B = 68422435893010 (mod 79164837199872), clock 43, endpoint 732314403884 + 847288609443 z. -/
def route2174 : Chain :=
  ⟨⟨68422435893010, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68422435893010 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 7250542 (mod 8388608): B = 68424700817170 (mod 79164837199872), clock 43, endpoint 732338645006 + 847288609443 z. -/
def route2175 : Chain :=
  ⟨⟨68424700817170, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68424700817170 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 7250583 (mod 8388608): B = 68425087741714 (mod 79164837199872), clock 43, endpoint 244114262066 + 282429536481 z. -/
def route2176 : Chain :=
  ⟨⟨68425087741714, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68425087741714 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 7250802 (mod 8388608): B = 68427154485010 (mod 79164837199872), clock 43, endpoint 81373878470 + 94143178827 z. -/
def route2177 : Chain :=
  ⟨⟨68427154485010, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68427154485010 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 7250834 (mod 8388608): B = 68427456474898 (mod 79164837199872), clock 43, endpoint 732368138375 + 847288609443 z. -/
def route2178 : Chain :=
  ⟨⟨68427456474898, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68427456474898 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 7250904 (mod 8388608): B = 68428117077778 (mod 79164837199872), clock 43, endpoint 81375023189 + 94143178827 z. -/
def route2179 : Chain :=
  ⟨⟨68428117077778, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68428117077778 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 7251817 (mod 8388608): B = 68436733226770 (mod 79164837199872), clock 43, endpoint 81385269554 + 94143178827 z. -/
def route2180 : Chain :=
  ⟨⟨68436733226770, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68436733226770 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 7252007 (mod 8388608): B = 68438526291730 (mod 79164837199872), clock 43, endpoint 9043044653 + 10460353203 z. -/
def route2181 : Chain :=
  ⟨⟨68438526291730, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68438526291730 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 7252266 (mod 8388608): B = 68440970522386 (mod 79164837199872), clock 43, endpoint 81390308564 + 94143178827 z. -/
def route2182 : Chain :=
  ⟨⟨68440970522386, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68440970522386 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 7252366 (mod 8388608): B = 68441914240786 (mod 79164837199872), clock 43, endpoint 81391430837 + 94143178827 z. -/
def route2183 : Chain :=
  ⟨⟨68441914240786, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68441914240786 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 7252368 (mod 8388608): B = 68441933115154 (mod 79164837199872), clock 43, endpoint 81391453283 + 94143178827 z. -/
def route2184 : Chain :=
  ⟨⟨68441933115154, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68441933115154 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 7252904 (mod 8388608): B = 68446991445778 (mod 79164837199872), clock 43, endpoint 244192406015 + 282429536481 z. -/
def route2185 : Chain :=
  ⟨⟨68446991445778, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68446991445778 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 7253692 (mod 8388608): B = 68454427946770 (mod 79164837199872), clock 43, endpoint 2197970429177 + 2541865828329 z. -/
def route2186 : Chain :=
  ⟨⟨68454427946770, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68454427946770 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 7254006 (mod 8388608): B = 68457391222546 (mod 79164837199872), clock 43, endpoint 244229508398 + 282429536481 z. -/
def route2187 : Chain :=
  ⟨⟨68457391222546, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68457391222546 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 7254260 (mod 8388608): B = 68459788267282 (mod 79164837199872), clock 43, endpoint 732714180380 + 847288609443 z. -/
def route2188 : Chain :=
  ⟨⟨68459788267282, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68459788267282 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 7254623 (mod 8388608): B = 68463213965074 (mod 79164837199872), clock 43, endpoint 9046306730 + 10460353203 z. -/
def route2189 : Chain :=
  ⟨⟨68463213965074, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68463213965074 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 7254699 (mod 8388608): B = 68463931191058 (mod 79164837199872), clock 43, endpoint 81417613493 + 94143178827 z. -/
def route2190 : Chain :=
  ⟨⟨68463931191058, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68463931191058 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 7254750 (mod 8388608): B = 68464412487442 (mod 79164837199872), clock 43, endpoint 732763672670 + 847288609443 z. -/
def route2191 : Chain :=
  ⟨⟨68464412487442, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68464412487442 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 7255363 (mod 8388608): B = 68470197481234 (mod 79164837199872), clock 43, endpoint 2198476765604 + 2541865828329 z. -/
def route2192 : Chain :=
  ⟨⟨68470197481234, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68470197481234 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 7255551 (mod 8388608): B = 68471971671826 (mod 79164837199872), clock 43, endpoint 244281525806 + 282429536481 z. -/
def route2193 : Chain :=
  ⟨⟨68471971671826, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68471971671826 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 7255778 (mod 8388608): B = 68474113912594 (mod 79164837199872), clock 43, endpoint 81429722831 + 94143178827 z. -/
def route2194 : Chain :=
  ⟨⟨68474113912594, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68474113912594 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 7256361 (mod 8388608): B = 68479615790866 (mod 79164837199872), clock 43, endpoint 9048473966 + 10460353203 z. -/
def route2195 : Chain :=
  ⟨⟨68479615790866, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68479615790866 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 7256927 (mod 8388608): B = 68484957237010 (mod 79164837199872), clock 43, endpoint 81442617761 + 94143178827 z. -/
def route2196 : Chain :=
  ⟨⟨68484957237010, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68484957237010 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 7257890 (mod 8388608): B = 68494045245202 (mod 79164837199872), clock 43, endpoint 27151141754 + 31381059609 z. -/
def route2197 : Chain :=
  ⟨⟨68494045245202, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68494045245202 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 7258033 (mod 8388608): B = 68495394762514 (mod 79164837199872), clock 43, endpoint 27151676705 + 31381059609 z. -/
def route2198 : Chain :=
  ⟨⟨68495394762514, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68495394762514 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 7258973 (mod 8388608): B = 68504265715474 (mod 79164837199872), clock 43, endpoint 244396738469 + 282429536481 z. -/
def route2199 : Chain :=
  ⟨⟨68504265715474, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68504265715474 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 7259015 (mod 8388608): B = 68504662077202 (mod 79164837199872), clock 43, endpoint 81466050845 + 94143178827 z. -/
def route2200 : Chain :=
  ⟨⟨68504662077202, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68504662077202 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 7259111 (mod 8388608): B = 68505568046866 (mod 79164837199872), clock 43, endpoint 9051903137 + 10460353203 z. -/
def route2201 : Chain :=
  ⟨⟨68505568046866, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68505568046866 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 7259152 (mod 8388608): B = 68505954971410 (mod 79164837199872), clock 43, endpoint 733208295242 + 847288609443 z. -/
def route2202 : Chain :=
  ⟨⟨68505954971410, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68505954971410 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 7259611 (mod 8388608): B = 68510286638866 (mod 79164837199872), clock 43, endpoint 244418218796 + 282429536481 z. -/
def route2203 : Chain :=
  ⟨⟨68510286638866, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68510286638866 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 7259631 (mod 8388608): B = 68510475382546 (mod 79164837199872), clock 43, endpoint 27157654685 + 31381059609 z. -/
def route2204 : Chain :=
  ⟨⟨68510475382546, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68510475382546 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 7259693 (mod 8388608): B = 68511060487954 (mod 79164837199872), clock 43, endpoint 244420979591 + 282429536481 z. -/
def route2205 : Chain :=
  ⟨⟨68511060487954, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68511060487954 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 7260552 (mod 8388608): B = 68519167029010 (mod 79164837199872), clock 43, endpoint 733349701784 + 847288609443 z. -/
def route2206 : Chain :=
  ⟨⟨68519167029010, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68519167029010 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 7260563 (mod 8388608): B = 68519270838034 (mod 79164837199872), clock 43, endpoint 244450270946 + 282429536481 z. -/
def route2207 : Chain :=
  ⟨⟨68519270838034, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68519270838034 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 7260672 (mod 8388608): B = 68520299491090 (mod 79164837199872), clock 43, endpoint 733361822345 + 847288609443 z. -/
def route2208 : Chain :=
  ⟨⟨68520299491090, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68520299491090 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 7260879 (mod 8388608): B = 68522252988178 (mod 79164837199872), clock 43, endpoint 244460910107 + 282429536481 z. -/
def route2209 : Chain :=
  ⟨⟨68522252988178, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68522252988178 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 7261039 (mod 8388608): B = 68523762937618 (mod 79164837199872), clock 43, endpoint 9054307298 + 10460353203 z. -/
def route2210 : Chain :=
  ⟨⟨68523762937618, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68523762937618 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 7261225 (mod 8388608): B = 68525518253842 (mod 79164837199872), clock 43, endpoint 244472559311 + 282429536481 z. -/
def route2211 : Chain :=
  ⟨⟨68525518253842, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68525518253842 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 7261697 (mod 8388608): B = 68529972604690 (mod 79164837199872), clock 43, endpoint 81496150238 + 94143178827 z. -/
def route2212 : Chain :=
  ⟨⟨68529972604690, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68529972604690 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 7262254 (mod 8388608): B = 68535229116178 (mod 79164837199872), clock 43, endpoint 81502401305 + 94143178827 z. -/
def route2213 : Chain :=
  ⟨⟨68535229116178, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68535229116178 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 7262311 (mod 8388608): B = 68535767035666 (mod 79164837199872), clock 43, endpoint 27167680334 + 31381059609 z. -/
def route2214 : Chain :=
  ⟨⟨68535767035666, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68535767035666 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 7262392 (mod 8388608): B = 68536531447570 (mod 79164837199872), clock 43, endpoint 81503950043 + 94143178827 z. -/
def route2215 : Chain :=
  ⟨⟨68536531447570, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68536531447570 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 7263190 (mod 8388608): B = 68544062320402 (mod 79164837199872), clock 43, endpoint 6602545369010 + 7625597484987 z. -/
def route2216 : Chain :=
  ⟨⟨68544062320402, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68544062320402 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 7263704 (mod 8388608): B = 68548913032978 (mod 79164837199872), clock 43, endpoint 9057630476 + 10460353203 z. -/
def route2217 : Chain :=
  ⟨⟨68548913032978, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68548913032978 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 7264125 (mod 8388608): B = 68552886087442 (mod 79164837199872), clock 43, endpoint 27174466352 + 31381059609 z. -/
def route2218 : Chain :=
  ⟨⟨68552886087442, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68552886087442 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 7264158 (mod 8388608): B = 68553197514514 (mod 79164837199872), clock 43, endpoint 733713924635 + 847288609443 z. -/
def route2219 : Chain :=
  ⟨⟨68553197514514, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68553197514514 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 7264463 (mod 8388608): B = 68556075855634 (mod 79164837199872), clock 43, endpoint 244581577022 + 282429536481 z. -/
def route2220 : Chain :=
  ⟨⟨68556075855634, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68556075855634 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 7264746 (mod 8388608): B = 68558746578706 (mod 79164837199872), clock 43, endpoint 244591105133 + 282429536481 z. -/
def route2221 : Chain :=
  ⟨⟨68558746578706, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68558746578706 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 7265241 (mod 8388608): B = 68563417984786 (mod 79164837199872), clock 43, endpoint 9059547071 + 10460353203 z. -/
def route2222 : Chain :=
  ⟨⟨68563417984786, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68563417984786 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 7265262 (mod 8388608): B = 68563616165650 (mod 79164837199872), clock 43, endpoint 2201476301390 + 2541865828329 z. -/
def route2223 : Chain :=
  ⟨⟨68563616165650, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68563616165650 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 7265519 (mod 8388608): B = 68566041521938 (mod 79164837199872), clock 43, endpoint 27179681186 + 31381059609 z. -/
def route2224 : Chain :=
  ⟨⟨68566041521938, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68566041521938 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 7265997 (mod 8388608): B = 68570552495890 (mod 79164837199872), clock 43, endpoint 244633224080 + 282429536481 z. -/
def route2225 : Chain :=
  ⟨⟨68570552495890, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68570552495890 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 7266648 (mod 8388608): B = 68576696102674 (mod 79164837199872), clock 43, endpoint 733965426272 + 847288609443 z. -/
def route2226 : Chain :=
  ⟨⟨68576696102674, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68576696102674 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 7266697 (mod 8388608): B = 68577158524690 (mod 79164837199872), clock 43, endpoint 27184087982 + 31381059609 z. -/
def route2227 : Chain :=
  ⟨⟨68577158524690, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68577158524690 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 7266703 (mod 8388608): B = 68577215147794 (mod 79164837199872), clock 43, endpoint 27184110428 + 31381059609 z. -/
def route2228 : Chain :=
  ⟨⟨68577215147794, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68577215147794 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 7266756 (mod 8388608): B = 68577715318546 (mod 79164837199872), clock 43, endpoint 733976334776 + 847288609443 z. -/
def route2229 : Chain :=
  ⟨⟨68577715318546, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68577715318546 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 7267386 (mod 8388608): B = 68583660744466 (mod 79164837199872), clock 43, endpoint 244679989241 + 282429536481 z. -/
def route2230 : Chain :=
  ⟨⟨68583660744466, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68583660744466 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 7267407 (mod 8388608): B = 68583858925330 (mod 79164837199872), clock 43, endpoint 81560232092 + 94143178827 z. -/
def route2231 : Chain :=
  ⟨⟨68583858925330, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68583858925330 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 7267526 (mod 8388608): B = 68584981950226 (mod 79164837199872), clock 43, endpoint 734054108375 + 847288609443 z. -/
def route2232 : Chain :=
  ⟨⟨68584981950226, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68584981950226 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 7267881 (mod 8388608): B = 68588332150546 (mod 79164837199872), clock 43, endpoint 27188517224 + 31381059609 z. -/
def route2233 : Chain :=
  ⟨⟨68588332150546, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68588332150546 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 7268082 (mod 8388608): B = 68590229024530 (mod 79164837199872), clock 43, endpoint 244703422325 + 282429536481 z. -/
def route2234 : Chain :=
  ⟨⟨68590229024530, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68590229024530 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 7268115 (mod 8388608): B = 68590540451602 (mod 79164837199872), clock 43, endpoint 734113600127 + 847288609443 z. -/
def route2235 : Chain :=
  ⟨⟨68590540451602, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68590540451602 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 7268464 (mod 8388608): B = 68593834028818 (mod 79164837199872), clock 43, endpoint 2202446552276 + 2541865828329 z. -/
def route2236 : Chain :=
  ⟨⟨68593834028818, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68593834028818 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 7268591 (mod 8388608): B = 68595032551186 (mod 79164837199872), clock 43, endpoint 81573519818 + 94143178827 z. -/
def route2237 : Chain :=
  ⟨⟨68595032551186, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68595032551186 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 7268717 (mod 8388608): B = 68596221636370 (mod 79164837199872), clock 43, endpoint 9063881543 + 10460353203 z. -/
def route2238 : Chain :=
  ⟨⟨68596221636370, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68596221636370 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 7268779 (mod 8388608): B = 68596806741778 (mod 79164837199872), clock 43, endpoint 244726889078 + 282429536481 z. -/
def route2239 : Chain :=
  ⟨⟨68596806741778, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68596806741778 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 7269071 (mod 8388608): B = 68599562399506 (mod 79164837199872), clock 43, endpoint 27192968912 + 31381059609 z. -/
def route2240 : Chain :=
  ⟨⟨68599562399506, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68599562399506 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 7269207 (mod 8388608): B = 68600845856530 (mod 79164837199872), clock 43, endpoint 244741299077 + 282429536481 z. -/
def route2241 : Chain :=
  ⟨⟨68600845856530, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68600845856530 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 7269511 (mod 8388608): B = 68603714760466 (mod 79164837199872), clock 43, endpoint 244751534219 + 282429536481 z. -/
def route2242 : Chain :=
  ⟨⟨68603714760466, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68603714760466 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 7269563 (mod 8388608): B = 68604205494034 (mod 79164837199872), clock 43, endpoint 81584428322 + 94143178827 z. -/
def route2243 : Chain :=
  ⟨⟨68604205494034, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68604205494034 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 7269633 (mod 8388608): B = 68604866096914 (mod 79164837199872), clock 43, endpoint 81585213914 + 94143178827 z. -/
def route2244 : Chain :=
  ⟨⟨68604866096914, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68604866096914 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 7269718 (mod 8388608): B = 68605668257554 (mod 79164837199872), clock 43, endpoint 244758503540 + 282429536481 z. -/
def route2245 : Chain :=
  ⟨⟨68605668257554, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68605668257554 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 7271131 (mod 8388608): B = 68619002998546 (mod 79164837199872), clock 43, endpoint 81602025581 + 94143178827 z. -/
def route2246 : Chain :=
  ⟨⟨68619002998546, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68619002998546 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 7271497 (mod 8388608): B = 68622457007890 (mod 79164837199872), clock 43, endpoint 244818399314 + 282429536481 z. -/
def route2247 : Chain :=
  ⟨⟨68622457007890, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68622457007890 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 7271687 (mod 8388608): B = 68624250072850 (mod 79164837199872), clock 43, endpoint 27202755143 + 31381059609 z. -/
def route2248 : Chain :=
  ⟨⟨68624250072850, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68624250072850 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 7271912 (mod 8388608): B = 68626373439250 (mod 79164837199872), clock 43, endpoint 734497114871 + 847288609443 z. -/
def route2249 : Chain :=
  ⟨⟨68626373439250, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68626373439250 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 7272031 (mod 8388608): B = 68627496464146 (mod 79164837199872), clock 43, endpoint 27204042017 + 31381059609 z. -/
def route2250 : Chain :=
  ⟨⟨68627496464146, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68627496464146 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 7272276 (mod 8388608): B = 68629808574226 (mod 79164837199872), clock 43, endpoint 2203601641715 + 2541865828329 z. -/
def route2251 : Chain :=
  ⟨⟨68629808574226, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68629808574226 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 7272280 (mod 8388608): B = 68629846322962 (mod 79164837199872), clock 43, endpoint 81614920511 + 94143178827 z. -/
def route2252 : Chain :=
  ⟨⟨68629846322962, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68629846322962 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 7272366 (mod 8388608): B = 68630657920786 (mod 79164837199872), clock 43, endpoint 244847657000 + 282429536481 z. -/
def route2253 : Chain :=
  ⟨⟨68630657920786, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68630657920786 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 7272468 (mod 8388608): B = 68631620513554 (mod 79164837199872), clock 43, endpoint 244851091157 + 282429536481 z. -/
def route2254 : Chain :=
  ⟨⟨68631620513554, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68631620513554 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 7273053 (mod 8388608): B = 68637141266194 (mod 79164837199872), clock 43, endpoint 81623595692 + 94143178827 z. -/
def route2255 : Chain :=
  ⟨⟨68637141266194, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68637141266194 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 7273138 (mod 8388608): B = 68637943426834 (mod 79164837199872), clock 43, endpoint 9069394403 + 10460353203 z. -/
def route2256 : Chain :=
  ⟨⟨68637943426834, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68637943426834 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 7273177 (mod 8388608): B = 68638311477010 (mod 79164837199872), clock 43, endpoint 27208329104 + 31381059609 z. -/
def route2257 : Chain :=
  ⟨⟨68638311477010, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68638311477010 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 7273426 (mod 8388608): B = 68640661335826 (mod 79164837199872), clock 43, endpoint 734650035950 + 847288609443 z. -/
def route2258 : Chain :=
  ⟨⟨68640661335826, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68640661335826 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 7273881 (mod 8388608): B = 68644955254546 (mod 79164837199872), clock 43, endpoint 81632888120 + 94143178827 z. -/
def route2259 : Chain :=
  ⟨⟨68644955254546, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68644955254546 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 7274054 (mod 8388608): B = 68646587887378 (mod 79164837199872), clock 43, endpoint 81634829654 + 94143178827 z. -/
def route2260 : Chain :=
  ⟨⟨68646587887378, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68646587887378 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 7274198 (mod 8388608): B = 68647946841874 (mod 79164837199872), clock 43, endpoint 734728011554 + 847288609443 z. -/
def route2261 : Chain :=
  ⟨⟨68647946841874, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68647946841874 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 7274510 (mod 8388608): B = 68650891243282 (mod 79164837199872), clock 43, endpoint 244919841671 + 282429536481 z. -/
def route2262 : Chain :=
  ⟨⟨68650891243282, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68650891243282 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 7275229 (mod 8388608): B = 68657676578578 (mod 79164837199872), clock 43, endpoint 9072001820 + 10460353203 z. -/
def route2263 : Chain :=
  ⟨⟨68657676578578, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68657676578578 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 7275299 (mod 8388608): B = 68658337181458 (mod 79164837199872), clock 43, endpoint 244946405900 + 282429536481 z. -/
def route2264 : Chain :=
  ⟨⟨68658337181458, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68658337181458 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 7275463 (mod 8388608): B = 68659884879634 (mod 79164837199872), clock 43, endpoint 244951927490 + 282429536481 z. -/
def route2265 : Chain :=
  ⟨⟨68659884879634, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68659884879634 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 7275655 (mod 8388608): B = 68661696818962 (mod 79164837199872), clock 43, endpoint 81652797263 + 94143178827 z. -/
def route2266 : Chain :=
  ⟨⟨68661696818962, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68661696818962 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 7276144 (mod 8388608): B = 68666311601938 (mod 79164837199872), clock 43, endpoint 81658285184 + 94143178827 z. -/
def route2267 : Chain :=
  ⟨⟨68666311601938, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68666311601938 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 7276274 (mod 8388608): B = 68667538435858 (mod 79164837199872), clock 43, endpoint 244979232419 + 282429536481 z. -/
def route2268 : Chain :=
  ⟨⟨68667538435858, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68667538435858 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 7276282 (mod 8388608): B = 68667613933330 (mod 79164837199872), clock 43, endpoint 81659833922 + 94143178827 z. -/
def route2269 : Chain :=
  ⟨⟨68667613933330, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68667613933330 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 7277255 (mod 8388608): B = 68676796313362 (mod 79164837199872), clock 43, endpoint 735036782843 + 847288609443 z. -/
def route2270 : Chain :=
  ⟨⟨68676796313362, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68676796313362 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 7277884 (mod 8388608): B = 68682732302098 (mod 79164837199872), clock 43, endpoint 735100314779 + 847288609443 z. -/
def route2271 : Chain :=
  ⟨⟨68682732302098, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68682732302098 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 7278025 (mod 8388608): B = 68684062945042 (mod 79164837199872), clock 43, endpoint 81679395161 + 94143178827 z. -/
def route2272 : Chain :=
  ⟨⟨68684062945042, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68684062945042 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 7278305 (mod 8388608): B = 68686705356562 (mod 79164837199872), clock 43, endpoint 81682537529 + 94143178827 z. -/
def route2273 : Chain :=
  ⟨⟨68686705356562, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68686705356562 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 7278429 (mod 8388608): B = 68687875567378 (mod 79164837199872), clock 43, endpoint 27227976383 + 31381059609 z. -/
def route2274 : Chain :=
  ⟨⟨68687875567378, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68687875567378 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 7279918 (mod 8388608): B = 68701927534354 (mod 79164837199872), clock 43, endpoint 245101919429 + 282429536481 z. -/
def route2275 : Chain :=
  ⟨⟨68701927534354, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68701927534354 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 7279995 (mod 8388608): B = 68702654197522 (mod 79164837199872), clock 43, endpoint 27233834654 + 31381059609 z. -/
def route2276 : Chain :=
  ⟨⟨68702654197522, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68702654197522 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 7280146 (mod 8388608): B = 68704079212306 (mod 79164837199872), clock 43, endpoint 81703198595 + 94143178827 z. -/
def route2277 : Chain :=
  ⟨⟨68704079212306, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68704079212306 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

/-- n = 7280660 (mod 8388608): B = 68708929924882 (mod 79164837199872), clock 43, endpoint 245126901251 + 282429536481 z. -/
def route2278 : Chain :=
  ⟨⟨68708929924882, 79164837199872⟩, 43, [], 43⟩

theorem line2278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68708929924882 79164837199872 :=
  path (face J) hinv route2278 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23M
