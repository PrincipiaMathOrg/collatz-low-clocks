import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 G: 2278 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23G
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 3361769 (mod 8388608): B = 31725634481938 (mod 79164837199872), clock 43, endpoint 12576088856 + 31381059609 z. -/
def route0 : Chain :=
  ⟨⟨31725634481938, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31725634481938 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 3362217 (mod 8388608): B = 31729862340370 (mod 79164837199872), clock 43, endpoint 4192588262 + 10460353203 z. -/
def route1 : Chain :=
  ⟨⟨31729862340370, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31729862340370 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 3362401 (mod 8388608): B = 31731598782226 (mod 79164837199872), clock 43, endpoint 37735359338 + 94143178827 z. -/
def route2 : Chain :=
  ⟨⟨31731598782226, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31731598782226 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 3362505 (mod 8388608): B = 31732580249362 (mod 79164837199872), clock 43, endpoint 339628738529 + 847288609443 z. -/
def route3 : Chain :=
  ⟨⟨31732580249362, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31732580249362 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 3362910 (mod 8388608): B = 31736402308882 (mod 79164837199872), clock 43, endpoint 339669645416 + 847288609443 z. -/
def route4 : Chain :=
  ⟨⟨31736402308882, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31736402308882 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3363716 (mod 8388608): B = 31744008679186 (mod 79164837199872), clock 43, endpoint 113250351728 + 282429536481 z. -/
def route5 : Chain :=
  ⟨⟨31744008679186, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31744008679186 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3363809 (mod 8388608): B = 31744886337298 (mod 79164837199872), clock 43, endpoint 113253482873 + 282429536481 z. -/
def route6 : Chain :=
  ⟨⟨31744886337298, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31744886337298 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3363844 (mod 8388608): B = 31745216638738 (mod 79164837199872), clock 43, endpoint 113254661261 + 282429536481 z. -/
def route7 : Chain :=
  ⟨⟨31745216638738, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31745216638738 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3363937 (mod 8388608): B = 31746094296850 (mod 79164837199872), clock 43, endpoint 37752597470 + 94143178827 z. -/
def route8 : Chain :=
  ⟨⟨31746094296850, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31746094296850 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3364174 (mod 8388608): B = 31748330909458 (mod 79164837199872), clock 43, endpoint 339797315324 + 847288609443 z. -/
def route9 : Chain :=
  ⟨⟨31748330909458, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31748330909458 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3364220 (mod 8388608): B = 31748765019922 (mod 79164837199872), clock 43, endpoint 339801961538 + 847288609443 z. -/
def route10 : Chain :=
  ⟨⟨31748765019922, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31748765019922 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3364319 (mod 8388608): B = 31749699301138 (mod 79164837199872), clock 43, endpoint 37756884557 + 94143178827 z. -/
def route11 : Chain :=
  ⟨⟨31749699301138, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31749699301138 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3364526 (mod 8388608): B = 31751652798226 (mod 79164837199872), clock 43, endpoint 37759207664 + 94143178827 z. -/
def route12 : Chain :=
  ⟨⟨31751652798226, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31751652798226 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3364577 (mod 8388608): B = 31752134094610 (mod 79164837199872), clock 43, endpoint 113279340071 + 282429536481 z. -/
def route13 : Chain :=
  ⟨⟨31752134094610, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31752134094610 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3364594 (mod 8388608): B = 31752294526738 (mod 79164837199872), clock 43, endpoint 37759970810 + 94143178827 z. -/
def route14 : Chain :=
  ⟨⟨31752294526738, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31752294526738 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3364603 (mod 8388608): B = 31752379461394 (mod 79164837199872), clock 43, endpoint 339840646328 + 847288609443 z. -/
def route15 : Chain :=
  ⟨⟨31752379461394, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31752379461394 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3364795 (mod 8388608): B = 31754191400722 (mod 79164837199872), clock 43, endpoint 113286679742 + 282429536481 z. -/
def route16 : Chain :=
  ⟨⟨31754191400722, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31754191400722 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3364943 (mod 8388608): B = 31755588103954 (mod 79164837199872), clock 43, endpoint 37763887547 + 94143178827 z. -/
def route17 : Chain :=
  ⟨⟨31755588103954, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31755588103954 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3364958 (mod 8388608): B = 31755729661714 (mod 79164837199872), clock 43, endpoint 113292167663 + 282429536481 z. -/
def route18 : Chain :=
  ⟨⟨31755729661714, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31755729661714 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3365102 (mod 8388608): B = 31757088616210 (mod 79164837199872), clock 43, endpoint 339891047660 + 847288609443 z. -/
def route19 : Chain :=
  ⟨⟨31757088616210, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31757088616210 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3365105 (mod 8388608): B = 31757116927762 (mod 79164837199872), clock 43, endpoint 12588568544 + 31381059609 z. -/
def route20 : Chain :=
  ⟨⟨31757116927762, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31757116927762 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3365592 (mod 8388608): B = 31761712836370 (mod 79164837199872), clock 43, endpoint 12590390369 + 31381059609 z. -/
def route21 : Chain :=
  ⟨⟨31761712836370, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31761712836370 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3365654 (mod 8388608): B = 31762297941778 (mod 79164837199872), clock 43, endpoint 113315600747 + 282429536481 z. -/
def route22 : Chain :=
  ⟨⟨31762297941778, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31762297941778 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3366096 (mod 8388608): B = 31766469177106 (mod 79164837199872), clock 43, endpoint 339991446305 + 847288609443 z. -/
def route23 : Chain :=
  ⟨⟨31766469177106, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31766469177106 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3366195 (mod 8388608): B = 31767403458322 (mod 79164837199872), clock 43, endpoint 37777938419 + 94143178827 z. -/
def route24 : Chain :=
  ⟨⟨31767403458322, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31767403458322 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3366333 (mod 8388608): B = 31768705789714 (mod 79164837199872), clock 43, endpoint 340015384415 + 847288609443 z. -/
def route25 : Chain :=
  ⟨⟨31768705789714, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31768705789714 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3366335 (mod 8388608): B = 31768724664082 (mod 79164837199872), clock 43, endpoint 37779509603 + 94143178827 z. -/
def route26 : Chain :=
  ⟨⟨31768724664082, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31768724664082 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3366370 (mod 8388608): B = 31769054965522 (mod 79164837199872), clock 43, endpoint 37779902399 + 94143178827 z. -/
def route27 : Chain :=
  ⟨⟨31769054965522, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31769054965522 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3366404 (mod 8388608): B = 31769375829778 (mod 79164837199872), clock 43, endpoint 37780283972 + 94143178827 z. -/
def route28 : Chain :=
  ⟨⟨31769375829778, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31769375829778 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3366571 (mod 8388608): B = 31770951839506 (mod 79164837199872), clock 43, endpoint 113346474509 + 282429536481 z. -/
def route29 : Chain :=
  ⟨⟨31770951839506, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31770951839506 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3366640 (mod 8388608): B = 31771603005202 (mod 79164837199872), clock 43, endpoint 113348797616 + 282429536481 z. -/
def route30 : Chain :=
  ⟨⟨31771603005202, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31771603005202 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3366924 (mod 8388608): B = 31774283165458 (mod 79164837199872), clock 43, endpoint 340075078175 + 847288609443 z. -/
def route31 : Chain :=
  ⟨⟨31774283165458, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31774283165458 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3366947 (mod 8388608): B = 31774500220690 (mod 79164837199872), clock 43, endpoint 340077401282 + 847288609443 z. -/
def route32 : Chain :=
  ⟨⟨31774500220690, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31774500220690 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3367403 (mod 8388608): B = 31778803576594 (mod 79164837199872), clock 43, endpoint 12597165164 + 31381059609 z. -/
def route33 : Chain :=
  ⟨⟨31778803576594, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31778803576594 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3367441 (mod 8388608): B = 31779162189586 (mod 79164837199872), clock 43, endpoint 12597307319 + 31381059609 z. -/
def route34 : Chain :=
  ⟨⟨31779162189586, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31779162189586 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3367971 (mod 8388608): B = 31784163897106 (mod 79164837199872), clock 43, endpoint 37797870008 + 94143178827 z. -/
def route35 : Chain :=
  ⟨⟨31784163897106, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31784163897106 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3368595 (mod 8388608): B = 31790052699922 (mod 79164837199872), clock 43, endpoint 340243856984 + 847288609443 z. -/
def route36 : Chain :=
  ⟨⟨31790052699922, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31790052699922 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 3368978 (mod 8388608): B = 31793667141394 (mod 79164837199872), clock 43, endpoint 340282541774 + 847288609443 z. -/
def route37 : Chain :=
  ⟨⟨31793667141394, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31793667141394 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 3369178 (mod 8388608): B = 31795554578194 (mod 79164837199872), clock 43, endpoint 4201268429 + 10460353203 z. -/
def route38 : Chain :=
  ⟨⟨31795554578194, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31795554578194 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 3369216 (mod 8388608): B = 31795913191186 (mod 79164837199872), clock 43, endpoint 113435526962 + 282429536481 z. -/
def route39 : Chain :=
  ⟨⟨31795913191186, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31795913191186 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 3369561 (mod 8388608): B = 31799169019666 (mod 79164837199872), clock 43, endpoint 12605238056 + 31381059609 z. -/
def route40 : Chain :=
  ⟨⟨31799169019666, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31799169019666 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 3369642 (mod 8388608): B = 31799933431570 (mod 79164837199872), clock 43, endpoint 37816623209 + 94143178827 z. -/
def route41 : Chain :=
  ⟨⟨31799933431570, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31799933431570 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 3369825 (mod 8388608): B = 31801660436242 (mod 79164837199872), clock 43, endpoint 340368092732 + 847288609443 z. -/
def route42 : Chain :=
  ⟨⟨31801660436242, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31801660436242 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 3369960 (mod 8388608): B = 31802934456082 (mod 79164837199872), clock 43, endpoint 340381728362 + 847288609443 z. -/
def route43 : Chain :=
  ⟨⟨31802934456082, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31802934456082 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 3370458 (mod 8388608): B = 31807634173714 (mod 79164837199872), clock 43, endpoint 113477342897 + 282429536481 z. -/
def route44 : Chain :=
  ⟨⟨31807634173714, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31807634173714 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 3371197 (mod 8388608): B = 31814608252690 (mod 79164837199872), clock 43, endpoint 12611358191 + 31381059609 z. -/
def route45 : Chain :=
  ⟨⟨31814608252690, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31814608252690 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 3371243 (mod 8388608): B = 31815042363154 (mod 79164837199872), clock 43, endpoint 37834590818 + 94143178827 z. -/
def route46 : Chain :=
  ⟨⟨31815042363154, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31815042363154 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 3371538 (mod 8388608): B = 31817826332434 (mod 79164837199872), clock 43, endpoint 113513704580 + 282429536481 z. -/
def route47 : Chain :=
  ⟨⟨31817826332434, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31817826332434 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 3371716 (mod 8388608): B = 31819506151186 (mod 79164837199872), clock 43, endpoint 340559092568 + 847288609443 z. -/
def route48 : Chain :=
  ⟨⟨31819506151186, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31819506151186 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 3371780 (mod 8388608): B = 31820110130962 (mod 79164837199872), clock 43, endpoint 1021696670603 + 2541865828329 z. -/
def route49 : Chain :=
  ⟨⟨31820110130962, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31820110130962 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 3371937 (mod 8388608): B = 31821591768850 (mod 79164837199872), clock 43, endpoint 340581414602 + 847288609443 z. -/
def route50 : Chain :=
  ⟨⟨31821591768850, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31821591768850 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 3372591 (mod 8388608): B = 31827763687186 (mod 79164837199872), clock 43, endpoint 12616573025 + 31381059609 z. -/
def route51 : Chain :=
  ⟨⟨31827763687186, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31827763687186 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 3372884 (mod 8388608): B = 31830528782098 (mod 79164837199872), clock 43, endpoint 340677066026 + 847288609443 z. -/
def route52 : Chain :=
  ⟨⟨31830528782098, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31830528782098 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 3374345 (mod 8388608): B = 31844316507922 (mod 79164837199872), clock 43, endpoint 37869403763 + 94143178827 z. -/
def route53 : Chain :=
  ⟨⟨31844316507922, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31844316507922 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 3374409 (mod 8388608): B = 31844920487698 (mod 79164837199872), clock 43, endpoint 340831098155 + 847288609443 z. -/
def route54 : Chain :=
  ⟨⟨31844920487698, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31844920487698 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 3375134 (mod 8388608): B = 31851762446098 (mod 79164837199872), clock 43, endpoint 113634775514 + 282429536481 z. -/
def route55 : Chain :=
  ⟨⟨31851762446098, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31851762446098 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 3375309 (mod 8388608): B = 31853413953298 (mod 79164837199872), clock 43, endpoint 12626740829 + 31381059609 z. -/
def route56 : Chain :=
  ⟨⟨31853413953298, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31853413953298 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 3376941 (mod 8388608): B = 31868815437586 (mod 79164837199872), clock 43, endpoint 4210948667 + 10460353203 z. -/
def route57 : Chain :=
  ⟨⟨31868815437586, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31868815437586 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 3377003 (mod 8388608): B = 31869400542994 (mod 79164837199872), clock 43, endpoint 113697701426 + 282429536481 z. -/
def route58 : Chain :=
  ⟨⟨31869400542994, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31869400542994 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 3377085 (mod 8388608): B = 31870174392082 (mod 79164837199872), clock 43, endpoint 12633384692 + 31381059609 z. -/
def route59 : Chain :=
  ⟨⟨31870174392082, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31870174392082 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 3377460 (mod 8388608): B = 31873713336082 (mod 79164837199872), clock 43, endpoint 341139263411 + 847288609443 z. -/
def route60 : Chain :=
  ⟨⟨31873713336082, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31873713336082 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 3377518 (mod 8388608): B = 31874260692754 (mod 79164837199872), clock 43, endpoint 341145121682 + 847288609443 z. -/
def route61 : Chain :=
  ⟨⟨31874260692754, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31874260692754 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 3377741 (mod 8388608): B = 31876365184786 (mod 79164837199872), clock 43, endpoint 12635838731 + 31381059609 z. -/
def route62 : Chain :=
  ⟨⟨31876365184786, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31876365184786 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 3377743 (mod 8388608): B = 31876384059154 (mod 79164837199872), clock 43, endpoint 4211948738 + 10460353203 z. -/
def route63 : Chain :=
  ⟨⟨31876384059154, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31876384059154 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 3378155 (mod 8388608): B = 31880272178962 (mod 79164837199872), clock 43, endpoint 113736487223 + 282429536481 z. -/
def route64 : Chain :=
  ⟨⟨31880272178962, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31880272178962 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 3378222 (mod 8388608): B = 31880904470290 (mod 79164837199872), clock 43, endpoint 113738742992 + 282429536481 z. -/
def route65 : Chain :=
  ⟨⟨31880904470290, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31880904470290 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 3378578 (mod 8388608): B = 31884264107794 (mod 79164837199872), clock 43, endpoint 12638969876 + 31381059609 z. -/
def route66 : Chain :=
  ⟨⟨31884264107794, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31884264107794 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 3378591 (mod 8388608): B = 31884386791186 (mod 79164837199872), clock 43, endpoint 37917055523 + 94143178827 z. -/
def route67 : Chain :=
  ⟨⟨31884386791186, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31884386791186 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 3378766 (mod 8388608): B = 31886038298386 (mod 79164837199872), clock 43, endpoint 37919019503 + 94143178827 z. -/
def route68 : Chain :=
  ⟨⟨31886038298386, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31886038298386 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 3378824 (mod 8388608): B = 31886585655058 (mod 79164837199872), clock 43, endpoint 113759011262 + 282429536481 z. -/
def route69 : Chain :=
  ⟨⟨31886585655058, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31886585655058 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 3379108 (mod 8388608): B = 31889265815314 (mod 79164837199872), clock 43, endpoint 341305719113 + 847288609443 z. -/
def route70 : Chain :=
  ⟨⟨31889265815314, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31889265815314 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 3379250 (mod 8388608): B = 31890605895442 (mod 79164837199872), clock 43, endpoint 37924451309 + 94143178827 z. -/
def route71 : Chain :=
  ⟨⟨31890605895442, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31890605895442 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 3379484 (mod 8388608): B = 31892814196498 (mod 79164837199872), clock 43, endpoint 341343696869 + 847288609443 z. -/
def route72 : Chain :=
  ⟨⟨31892814196498, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31892814196498 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 3379505 (mod 8388608): B = 31893012377362 (mod 79164837199872), clock 43, endpoint 37927313108 + 94143178827 z. -/
def route73 : Chain :=
  ⟨⟨31893012377362, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31893012377362 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 3379586 (mod 8388608): B = 31893776789266 (mod 79164837199872), clock 43, endpoint 4214246906 + 10460353203 z. -/
def route74 : Chain :=
  ⟨⟨31893776789266, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31893776789266 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 3379683 (mod 8388608): B = 31894692196114 (mod 79164837199872), clock 43, endpoint 113787932267 + 282429536481 z. -/
def route75 : Chain :=
  ⟨⟨31894692196114, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31894692196114 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 3379997 (mod 8388608): B = 31897655471890 (mod 79164837199872), clock 43, endpoint 113798504090 + 282429536481 z. -/
def route76 : Chain :=
  ⟨⟨31897655471890, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31897655471890 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 3380484 (mod 8388608): B = 31902251380498 (mod 79164837199872), clock 43, endpoint 113814900515 + 282429536481 z. -/
def route77 : Chain :=
  ⟨⟨31902251380498, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31902251380498 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 3380862 (mod 8388608): B = 31905818636050 (mod 79164837199872), clock 43, endpoint 1024448643926 + 2541865828329 z. -/
def route78 : Chain :=
  ⟨⟨31905818636050, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31905818636050 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 3381006 (mod 8388608): B = 31907177590546 (mod 79164837199872), clock 43, endpoint 113832475328 + 282429536481 z. -/
def route79 : Chain :=
  ⟨⟨31907177590546, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31907177590546 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 3381234 (mod 8388608): B = 31909329268498 (mod 79164837199872), clock 43, endpoint 37946717228 + 94143178827 z. -/
def route80 : Chain :=
  ⟨⟨31909329268498, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31909329268498 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 3381908 (mod 8388608): B = 31915689930514 (mod 79164837199872), clock 43, endpoint 341588532197 + 847288609443 z. -/
def route81 : Chain :=
  ⟨⟨31915689930514, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31915689930514 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 3381965 (mod 8388608): B = 31916227850002 (mod 79164837199872), clock 43, endpoint 341594289470 + 847288609443 z. -/
def route82 : Chain :=
  ⟨⟨31916227850002, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31916227850002 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 3382719 (mod 8388608): B = 31923343486738 (mod 79164837199872), clock 43, endpoint 12654461000 + 31381059609 z. -/
def route83 : Chain :=
  ⟨⟨31923343486738, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31923343486738 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 3382834 (mod 8388608): B = 31924428762898 (mod 79164837199872), clock 43, endpoint 341682062528 + 847288609443 z. -/
def route84 : Chain :=
  ⟨⟨31924428762898, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31924428762898 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 3383548 (mod 8388608): B = 31931166912274 (mod 79164837199872), clock 43, endpoint 341754179861 + 847288609443 z. -/
def route85 : Chain :=
  ⟨⟨31931166912274, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31931166912274 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 3383552 (mod 8388608): B = 31931204661010 (mod 79164837199872), clock 43, endpoint 341754583880 + 847288609443 z. -/
def route86 : Chain :=
  ⟨⟨31931204661010, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31931204661010 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 3383984 (mod 8388608): B = 31935281524498 (mod 79164837199872), clock 43, endpoint 37977579767 + 94143178827 z. -/
def route87 : Chain :=
  ⟨⟨31935281524498, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31935281524498 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 3384290 (mod 8388608): B = 31938169302802 (mod 79164837199872), clock 43, endpoint 113943041777 + 282429536481 z. -/
def route88 : Chain :=
  ⟨⟨31938169302802, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31938169302802 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 3384349 (mod 8388608): B = 31938726096658 (mod 79164837199872), clock 43, endpoint 113945028203 + 282429536481 z. -/
def route89 : Chain :=
  ⟨⟨31938726096658, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31938726096658 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 3384543 (mod 8388608): B = 31940556910354 (mod 79164837199872), clock 43, endpoint 37983853280 + 94143178827 z. -/
def route90 : Chain :=
  ⟨⟨31940556910354, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31940556910354 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 3384750 (mod 8388608): B = 31942510407442 (mod 79164837199872), clock 43, endpoint 37986176387 + 94143178827 z. -/
def route91 : Chain :=
  ⟨⟨31942510407442, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31942510407442 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 3384755 (mod 8388608): B = 31942557593362 (mod 79164837199872), clock 43, endpoint 341876092502 + 847288609443 z. -/
def route92 : Chain :=
  ⟨⟨31942557593362, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31942557593362 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 3384959 (mod 8388608): B = 31944482778898 (mod 79164837199872), clock 43, endpoint 37988521940 + 94143178827 z. -/
def route93 : Chain :=
  ⟨⟨31944482778898, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31944482778898 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 3384960 (mod 8388608): B = 31944492216082 (mod 79164837199872), clock 43, endpoint 341896798460 + 847288609443 z. -/
def route94 : Chain :=
  ⟨⟨31944492216082, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31944492216082 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 3385168 (mod 8388608): B = 31946455150354 (mod 79164837199872), clock 43, endpoint 37990867493 + 94143178827 z. -/
def route95 : Chain :=
  ⟨⟨31946455150354, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31946455150354 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 3385195 (mod 8388608): B = 31946709954322 (mod 79164837199872), clock 43, endpoint 113973511520 + 282429536481 z. -/
def route96 : Chain :=
  ⟨⟨31946709954322, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31946709954322 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 3385495 (mod 8388608): B = 31949541109522 (mod 79164837199872), clock 43, endpoint 341950835960 + 847288609443 z. -/
def route97 : Chain :=
  ⟨⟨31949541109522, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31949541109522 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 3385551 (mod 8388608): B = 31950069591826 (mod 79164837199872), clock 43, endpoint 37995165803 + 94143178827 z. -/
def route98 : Chain :=
  ⟨⟨31950069591826, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31950069591826 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 3385810 (mod 8388608): B = 31952513822482 (mod 79164837199872), clock 43, endpoint 113994217478 + 282429536481 z. -/
def route99 : Chain :=
  ⟨⟨31952513822482, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31952513822482 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 3385821 (mod 8388608): B = 31952617631506 (mod 79164837199872), clock 43, endpoint 4222021772 + 10460353203 z. -/
def route100 : Chain :=
  ⟨⟨31952617631506, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31952617631506 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 3386282 (mod 8388608): B = 31956968173330 (mod 79164837199872), clock 43, endpoint 38003369627 + 94143178827 z. -/
def route101 : Chain :=
  ⟨⟨31956968173330, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31956968173330 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 3386593 (mod 8388608): B = 31959903137554 (mod 79164837199872), clock 43, endpoint 342061739093 + 847288609443 z. -/
def route102 : Chain :=
  ⟨⟨31959903137554, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31959903137554 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 3386894 (mod 8388608): B = 31962743729938 (mod 79164837199872), clock 43, endpoint 342092141498 + 847288609443 z. -/
def route103 : Chain :=
  ⟨⟨31962743729938, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31962743729938 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 3387326 (mod 8388608): B = 31966820593426 (mod 79164837199872), clock 43, endpoint 38015086169 + 94143178827 z. -/
def route104 : Chain :=
  ⟨⟨31966820593426, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31966820593426 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 3387999 (mod 8388608): B = 31973171818258 (mod 79164837199872), clock 43, endpoint 38022639077 + 94143178827 z. -/
def route105 : Chain :=
  ⟨⟨31973171818258, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31973171818258 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 3388250 (mod 8388608): B = 31975540551442 (mod 79164837199872), clock 43, endpoint 114076367945 + 282429536481 z. -/
def route106 : Chain :=
  ⟨⟨31975540551442, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31975540551442 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 3388804 (mod 8388608): B = 31980768751378 (mod 79164837199872), clock 43, endpoint 114095020142 + 282429536481 z. -/
def route107 : Chain :=
  ⟨⟨31980768751378, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31980768751378 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 3388942 (mod 8388608): B = 31982071082770 (mod 79164837199872), clock 43, endpoint 1026896997206 + 2541865828329 z. -/
def route108 : Chain :=
  ⟨⟨31982071082770, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31982071082770 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 3388986 (mod 8388608): B = 31982486318866 (mod 79164837199872), clock 43, endpoint 12677905307 + 31381059609 z. -/
def route109 : Chain :=
  ⟨⟨31982486318866, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31982486318866 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 3389523 (mod 8388608): B = 31987554086674 (mod 79164837199872), clock 43, endpoint 114119227595 + 282429536481 z. -/
def route110 : Chain :=
  ⟨⟨31987554086674, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31987554086674 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 3389545 (mod 8388608): B = 31987761704722 (mod 79164837199872), clock 43, endpoint 4226665493 + 10460353203 z. -/
def route111 : Chain :=
  ⟨⟨31987761704722, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31987761704722 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 3389779 (mod 8388608): B = 31989970005778 (mod 79164837199872), clock 43, endpoint 114127846661 + 282429536481 z. -/
def route112 : Chain :=
  ⟨⟨31989970005778, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31989970005778 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 3389908 (mod 8388608): B = 31991187402514 (mod 79164837199872), clock 43, endpoint 342396569582 + 847288609443 z. -/
def route113 : Chain :=
  ⟨⟨31991187402514, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31991187402514 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 3389911 (mod 8388608): B = 31991215714066 (mod 79164837199872), clock 43, endpoint 342396872597 + 847288609443 z. -/
def route114 : Chain :=
  ⟨⟨31991215714066, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31991215714066 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 3390138 (mod 8388608): B = 31993357954834 (mod 79164837199872), clock 43, endpoint 12682214840 + 31381059609 z. -/
def route115 : Chain :=
  ⟨⟨31993357954834, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31993357954834 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 3390422 (mod 8388608): B = 31996038115090 (mod 79164837199872), clock 43, endpoint 342448485986 + 847288609443 z. -/
def route116 : Chain :=
  ⟨⟨31996038115090, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31996038115090 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 3391330 (mod 8388608): B = 32004607078162 (mod 79164837199872), clock 43, endpoint 38060022026 + 94143178827 z. -/
def route117 : Chain :=
  ⟨⟨32004607078162, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32004607078162 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 3391418 (mod 8388608): B = 32005437550354 (mod 79164837199872), clock 43, endpoint 114183028883 + 282429536481 z. -/
def route118 : Chain :=
  ⟨⟨32005437550354, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32005437550354 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 3391675 (mod 8388608): B = 32007862906642 (mod 79164837199872), clock 43, endpoint 342575044841 + 847288609443 z. -/
def route119 : Chain :=
  ⟨⟨32007862906642, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32007862906642 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 3391681 (mod 8388608): B = 32007919529746 (mod 79164837199872), clock 43, endpoint 114191883623 + 282429536481 z. -/
def route120 : Chain :=
  ⟨⟨32007919529746, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32007919529746 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 3391747 (mod 8388608): B = 32008542383890 (mod 79164837199872), clock 43, endpoint 38064701909 + 94143178827 z. -/
def route121 : Chain :=
  ⟨⟨32008542383890, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32008542383890 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 3391855 (mod 8388608): B = 32009561599762 (mod 79164837199872), clock 43, endpoint 4229545997 + 10460353203 z. -/
def route122 : Chain :=
  ⟨⟨32009561599762, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32009561599762 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 3392528 (mod 8388608): B = 32015912824594 (mod 79164837199872), clock 43, endpoint 114220400609 + 282429536481 z. -/
def route123 : Chain :=
  ⟨⟨32015912824594, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32015912824594 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 3392638 (mod 8388608): B = 32016950914834 (mod 79164837199872), clock 43, endpoint 342672312341 + 847288609443 z. -/
def route124 : Chain :=
  ⟨⟨32016950914834, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32016950914834 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 3393038 (mod 8388608): B = 32020725788434 (mod 79164837199872), clock 43, endpoint 1028138142629 + 2541865828329 z. -/
def route125 : Chain :=
  ⟨⟨32020725788434, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32020725788434 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 3393135 (mod 8388608): B = 32021641195282 (mod 79164837199872), clock 43, endpoint 4231142120 + 10460353203 z. -/
def route126 : Chain :=
  ⟨⟨32021641195282, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32021641195282 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 3393156 (mod 8388608): B = 32021839376146 (mod 79164837199872), clock 43, endpoint 114241544255 + 282429536481 z. -/
def route127 : Chain :=
  ⟨⟨32021839376146, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32021839376146 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 3394002 (mod 8388608): B = 32029823233810 (mod 79164837199872), clock 43, endpoint 114270027572 + 282429536481 z. -/
def route128 : Chain :=
  ⟨⟨32029823233810, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32029823233810 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 3394176 (mod 8388608): B = 32031465303826 (mod 79164837199872), clock 43, endpoint 114275885843 + 282429536481 z. -/
def route129 : Chain :=
  ⟨⟨32031465303826, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32031465303826 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 3394397 (mod 8388608): B = 32033550921490 (mod 79164837199872), clock 43, endpoint 38094442175 + 94143178827 z. -/
def route130 : Chain :=
  ⟨⟨32033550921490, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32033550921490 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 3395220 (mod 8388608): B = 32041317723922 (mod 79164837199872), clock 43, endpoint 114311035469 + 282429536481 z. -/
def route131 : Chain :=
  ⟨⟨32041317723922, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32041317723922 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 3395543 (mod 8388608): B = 32044365934354 (mod 79164837199872), clock 43, endpoint 38107303436 + 94143178827 z. -/
def route132 : Chain :=
  ⟨⟨32044365934354, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32044365934354 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 3396462 (mod 8388608): B = 32053038706450 (mod 79164837199872), clock 43, endpoint 114352851404 + 282429536481 z. -/
def route133 : Chain :=
  ⟨⟨32053038706450, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32053038706450 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 3396813 (mod 8388608): B = 32056351158034 (mod 79164837199872), clock 43, endpoint 114364668953 + 282429536481 z. -/
def route134 : Chain :=
  ⟨⟨32056351158034, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32056351158034 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 3396862 (mod 8388608): B = 32056813580050 (mod 79164837199872), clock 43, endpoint 343098956081 + 847288609443 z. -/
def route135 : Chain :=
  ⟨⟨32056813580050, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32056813580050 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 3397042 (mod 8388608): B = 32058512273170 (mod 79164837199872), clock 43, endpoint 38124126326 + 94143178827 z. -/
def route136 : Chain :=
  ⟨⟨32058512273170, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32058512273170 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 3397080 (mod 8388608): B = 32058870886162 (mod 79164837199872), clock 43, endpoint 38124552791 + 94143178827 z. -/
def route137 : Chain :=
  ⟨⟨32058870886162, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32058870886162 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 3397241 (mod 8388608): B = 32060390272786 (mod 79164837199872), clock 43, endpoint 4236262184 + 10460353203 z. -/
def route138 : Chain :=
  ⟨⟨32060390272786, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32060390272786 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 3397249 (mod 8388608): B = 32060465770258 (mod 79164837199872), clock 43, endpoint 38126449433 + 94143178827 z. -/
def route139 : Chain :=
  ⟨⟨32060465770258, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32060465770258 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 3397313 (mod 8388608): B = 32061069750034 (mod 79164837199872), clock 43, endpoint 114381503063 + 282429536481 z. -/
def route140 : Chain :=
  ⟨⟨32061069750034, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32061069750034 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 3397873 (mod 8388608): B = 32066354573074 (mod 79164837199872), clock 43, endpoint 343201071809 + 847288609443 z. -/
def route141 : Chain :=
  ⟨⟨32066354573074, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32066354573074 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 3397956 (mod 8388608): B = 32067137859346 (mod 79164837199872), clock 43, endpoint 343209455192 + 847288609443 z. -/
def route142 : Chain :=
  ⟨⟨32067137859346, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32067137859346 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 3398223 (mod 8388608): B = 32069657587474 (mod 79164837199872), clock 43, endpoint 38137380383 + 94143178827 z. -/
def route143 : Chain :=
  ⟨⟨32069657587474, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32069657587474 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 3398303 (mod 8388608): B = 32070412562194 (mod 79164837199872), clock 43, endpoint 38138278202 + 94143178827 z. -/
def route144 : Chain :=
  ⟨⟨32070412562194, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32070412562194 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 3398617 (mod 8388608): B = 32073375837970 (mod 79164837199872), clock 43, endpoint 38141802146 + 94143178827 z. -/
def route145 : Chain :=
  ⟨⟨32073375837970, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32073375837970 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 3398713 (mod 8388608): B = 32074281807634 (mod 79164837199872), clock 43, endpoint 38142879527 + 94143178827 z. -/
def route146 : Chain :=
  ⟨⟨32074281807634, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32074281807634 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 3398830 (mod 8388608): B = 32075385958162 (mod 79164837199872), clock 43, endpoint 114432577760 + 282429536481 z. -/
def route147 : Chain :=
  ⟨⟨32075385958162, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32075385958162 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 3399017 (mod 8388608): B = 32077150711570 (mod 79164837199872), clock 43, endpoint 4238476805 + 10460353203 z. -/
def route148 : Chain :=
  ⟨⟨32077150711570, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32077150711570 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 3399108 (mod 8388608): B = 32078009495314 (mod 79164837199872), clock 43, endpoint 114441937526 + 282429536481 z. -/
def route149 : Chain :=
  ⟨⟨32078009495314, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32078009495314 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 3399499 (mod 8388608): B = 32081699434258 (mod 79164837199872), clock 43, endpoint 12717233534 + 31381059609 z. -/
def route150 : Chain :=
  ⟨⟨32081699434258, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32081699434258 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 3399581 (mod 8388608): B = 32082473283346 (mod 79164837199872), clock 43, endpoint 12717540290 + 31381059609 z. -/
def route151 : Chain :=
  ⟨⟨32082473283346, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32082473283346 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 3400407 (mod 8388608): B = 32090268397330 (mod 79164837199872), clock 43, endpoint 114485672549 + 282429536481 z. -/
def route152 : Chain :=
  ⟨⟨32090268397330, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32090268397330 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 3400659 (mod 8388608): B = 32092646567698 (mod 79164837199872), clock 43, endpoint 38164718981 + 94143178827 z. -/
def route153 : Chain :=
  ⟨⟨32092646567698, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32092646567698 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 3400683 (mod 8388608): B = 32092873060114 (mod 79164837199872), clock 43, endpoint 12721662776 + 31381059609 z. -/
def route154 : Chain :=
  ⟨⟨32092873060114, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32092873060114 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 3400733 (mod 8388608): B = 32093344919314 (mod 79164837199872), clock 43, endpoint 114496648391 + 282429536481 z. -/
def route155 : Chain :=
  ⟨⟨32093344919314, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32093344919314 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 3400918 (mod 8388608): B = 32095090798354 (mod 79164837199872), clock 43, endpoint 114502877012 + 282429536481 z. -/
def route156 : Chain :=
  ⟨⟨32095090798354, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32095090798354 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 3400960 (mod 8388608): B = 32095487160082 (mod 79164837199872), clock 43, endpoint 12722699009 + 31381059609 z. -/
def route157 : Chain :=
  ⟨⟨32095487160082, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32095487160082 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 3400964 (mod 8388608): B = 32095524908818 (mod 79164837199872), clock 43, endpoint 114504425750 + 282429536481 z. -/
def route158 : Chain :=
  ⟨⟨32095524908818, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32095524908818 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 3401103 (mod 8388608): B = 32096836677394 (mod 79164837199872), clock 43, endpoint 12723233960 + 31381059609 z. -/
def route159 : Chain :=
  ⟨⟨32096836677394, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32096836677394 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 3401183 (mod 8388608): B = 32097591652114 (mod 79164837199872), clock 43, endpoint 38170599698 + 94143178827 z. -/
def route160 : Chain :=
  ⟨⟨32097591652114, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32097591652114 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 3401840 (mod 8388608): B = 32103791882002 (mod 79164837199872), clock 43, endpoint 343601757344 + 847288609443 z. -/
def route161 : Chain :=
  ⟨⟨32103791882002, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32103791882002 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 3401904 (mod 8388608): B = 32104395861778 (mod 79164837199872), clock 43, endpoint 114536073881 + 282429536481 z. -/
def route162 : Chain :=
  ⟨⟨32104395861778, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32104395861778 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 3402240 (mod 8388608): B = 32107566755602 (mod 79164837199872), clock 43, endpoint 1030926477638 + 2541865828329 z. -/
def route163 : Chain :=
  ⟨⟨32107566755602, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32107566755602 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 3402252 (mod 8388608): B = 32107680001810 (mod 79164837199872), clock 43, endpoint 114547790423 + 282429536481 z. -/
def route164 : Chain :=
  ⟨⟨32107680001810, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32107680001810 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 3402262 (mod 8388608): B = 32107774373650 (mod 79164837199872), clock 43, endpoint 38182709036 + 94143178827 z. -/
def route165 : Chain :=
  ⟨⟨32107774373650, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32107774373650 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 3402786 (mod 8388608): B = 32112719458066 (mod 79164837199872), clock 43, endpoint 114565769255 + 282429536481 z. -/
def route166 : Chain :=
  ⟨⟨32112719458066, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32112719458066 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 3402887 (mod 8388608): B = 32113672613650 (mod 79164837199872), clock 43, endpoint 38189723249 + 94143178827 z. -/
def route167 : Chain :=
  ⟨⟨32113672613650, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32113672613650 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 3402914 (mod 8388608): B = 32113927417618 (mod 79164837199872), clock 43, endpoint 114570078788 + 282429536481 z. -/
def route168 : Chain :=
  ⟨⟨32113927417618, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32113927417618 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 3403058 (mod 8388608): B = 32115286372114 (mod 79164837199872), clock 43, endpoint 3093523029317 + 7625597484987 z. -/
def route169 : Chain :=
  ⟨⟨32115286372114, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32115286372114 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 3403339 (mod 8388608): B = 32117938220818 (mod 79164837199872), clock 43, endpoint 38194795928 + 94143178827 z. -/
def route170 : Chain :=
  ⟨⟨32117938220818, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32117938220818 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 3403386 (mod 8388608): B = 32118381768466 (mod 79164837199872), clock 43, endpoint 38195323397 + 94143178827 z. -/
def route171 : Chain :=
  ⟨⟨32118381768466, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32118381768466 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 3403634 (mod 8388608): B = 32120722190098 (mod 79164837199872), clock 43, endpoint 114594319910 + 282429536481 z. -/
def route172 : Chain :=
  ⟨⟨32120722190098, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32120722190098 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 3403677 (mod 8388608): B = 32121127989010 (mod 79164837199872), clock 43, endpoint 4244287691 + 10460353203 z. -/
def route173 : Chain :=
  ⟨⟨32121127989010, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32121127989010 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 3403687 (mod 8388608): B = 32121222360850 (mod 79164837199872), clock 43, endpoint 12732900482 + 31381059609 z. -/
def route174 : Chain :=
  ⟨⟨32121222360850, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32121222360850 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 3403755 (mod 8388608): B = 32121864089362 (mod 79164837199872), clock 43, endpoint 3094156631648 + 7625597484987 z. -/
def route175 : Chain :=
  ⟨⟨32121864089362, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32121864089362 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 3403931 (mod 8388608): B = 32123525033746 (mod 79164837199872), clock 43, endpoint 38201439791 + 94143178827 z. -/
def route176 : Chain :=
  ⟨⟨32123525033746, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32123525033746 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 3404471 (mod 8388608): B = 32128621113106 (mod 79164837199872), clock 43, endpoint 114622500215 + 282429536481 z. -/
def route177 : Chain :=
  ⟨⟨32128621113106, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32128621113106 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 3404654 (mod 8388608): B = 32130348117778 (mod 79164837199872), clock 43, endpoint 114628661498 + 282429536481 z. -/
def route178 : Chain :=
  ⟨⟨32130348117778, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32130348117778 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 3404818 (mod 8388608): B = 32131895815954 (mod 79164837199872), clock 43, endpoint 114634183088 + 282429536481 z. -/
def route179 : Chain :=
  ⟨⟨32131895815954, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32131895815954 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 3405177 (mod 8388608): B = 32135283765010 (mod 79164837199872), clock 43, endpoint 12738474443 + 31381059609 z. -/
def route180 : Chain :=
  ⟨⟨32135283765010, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32135283765010 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 3405211 (mod 8388608): B = 32135604629266 (mod 79164837199872), clock 43, endpoint 114647414699 + 282429536481 z. -/
def route181 : Chain :=
  ⟨⟨32135604629266, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32135604629266 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 3405602 (mod 8388608): B = 32139294568210 (mod 79164837199872), clock 43, endpoint 38220192992 + 94143178827 z. -/
def route182 : Chain :=
  ⟨⟨32139294568210, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32139294568210 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 3405880 (mod 8388608): B = 32141918105362 (mod 79164837199872), clock 43, endpoint 38223312914 + 94143178827 z. -/
def route183 : Chain :=
  ⟨⟨32141918105362, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32141918105362 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 3405897 (mod 8388608): B = 32142078537490 (mod 79164837199872), clock 43, endpoint 114670511102 + 282429536481 z. -/
def route184 : Chain :=
  ⟨⟨32142078537490, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32142078537490 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 3406047 (mod 8388608): B = 32143494115090 (mod 79164837199872), clock 43, endpoint 114675561335 + 282429536481 z. -/
def route185 : Chain :=
  ⟨⟨32143494115090, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32143494115090 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 3406276 (mod 8388608): B = 32145655230226 (mod 79164837199872), clock 43, endpoint 344049814073 + 847288609443 z. -/
def route186 : Chain :=
  ⟨⟨32145655230226, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32145655230226 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 3406489 (mod 8388608): B = 32147665350418 (mod 79164837199872), clock 43, endpoint 114690442691 + 282429536481 z. -/
def route187 : Chain :=
  ⟨⟨32147665350418, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32147665350418 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 3406610 (mod 8388608): B = 32148807249682 (mod 79164837199872), clock 43, endpoint 344083549637 + 847288609443 z. -/
def route188 : Chain :=
  ⟨⟨32148807249682, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32148807249682 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 3406646 (mod 8388608): B = 32149146988306 (mod 79164837199872), clock 43, endpoint 38231909534 + 94143178827 z. -/
def route189 : Chain :=
  ⟨⟨32149146988306, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32149146988306 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 3406976 (mod 8388608): B = 32152261259026 (mod 79164837199872), clock 43, endpoint 114706839116 + 282429536481 z. -/
def route190 : Chain :=
  ⟨⟨32152261259026, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32152261259026 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 3407056 (mod 8388608): B = 32153016233746 (mod 79164837199872), clock 43, endpoint 114709532573 + 282429536481 z. -/
def route191 : Chain :=
  ⟨⟨32153016233746, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32153016233746 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 3407170 (mod 8388608): B = 32154092072722 (mod 79164837199872), clock 43, endpoint 38237790251 + 94143178827 z. -/
def route192 : Chain :=
  ⟨⟨32154092072722, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32154092072722 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 3407568 (mod 8388608): B = 32157848071954 (mod 79164837199872), clock 43, endpoint 114726770705 + 282429536481 z. -/
def route193 : Chain :=
  ⟨⟨32157848071954, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32157848071954 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 3407760 (mod 8388608): B = 32159660011282 (mod 79164837199872), clock 43, endpoint 38244411668 + 94143178827 z. -/
def route194 : Chain :=
  ⟨⟨32159660011282, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32159660011282 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 3408137 (mod 8388608): B = 32163217829650 (mod 79164837199872), clock 43, endpoint 12749547548 + 31381059609 z. -/
def route195 : Chain :=
  ⟨⟨32163217829650, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32163217829650 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 3408605 (mod 8388608): B = 32167634431762 (mod 79164837199872), clock 43, endpoint 38253894887 + 94143178827 z. -/
def route196 : Chain :=
  ⟨⟨32167634431762, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32167634431762 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 3409028 (mod 8388608): B = 32171626360594 (mod 79164837199872), clock 43, endpoint 1032983336801 + 2541865828329 z. -/
def route197 : Chain :=
  ⟨⟨32171626360594, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32171626360594 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 3409048 (mod 8388608): B = 32171815104274 (mod 79164837199872), clock 43, endpoint 38258866559 + 94143178827 z. -/
def route198 : Chain :=
  ⟨⟨32171815104274, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32171815104274 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 3409238 (mod 8388608): B = 32173608169234 (mod 79164837199872), clock 43, endpoint 114782996639 + 282429536481 z. -/
def route199 : Chain :=
  ⟨⟨32173608169234, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32173608169234 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 3409761 (mod 8388608): B = 32178543816466 (mod 79164837199872), clock 43, endpoint 114800605121 + 282429536481 z. -/
def route200 : Chain :=
  ⟨⟨32178543816466, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32178543816466 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 3409865 (mod 8388608): B = 32179525283602 (mod 79164837199872), clock 43, endpoint 114804106616 + 282429536481 z. -/
def route201 : Chain :=
  ⟨⟨32179525283602, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32179525283602 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 3410504 (mod 8388608): B = 32185555644178 (mod 79164837199872), clock 43, endpoint 4252800764 + 10460353203 z. -/
def route202 : Chain :=
  ⟨⟨32185555644178, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32185555644178 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 3410920 (mod 8388608): B = 32189481512722 (mod 79164837199872), clock 43, endpoint 114839626592 + 282429536481 z. -/
def route203 : Chain :=
  ⟨⟨32189481512722, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32189481512722 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 3411689 (mod 8388608): B = 32196738707218 (mod 79164837199872), clock 43, endpoint 12762835274 + 31381059609 z. -/
def route204 : Chain :=
  ⟨⟨32196738707218, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32196738707218 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 3412163 (mod 8388608): B = 32201211932434 (mod 79164837199872), clock 43, endpoint 344644428584 + 847288609443 z. -/
def route205 : Chain :=
  ⟨⟨32201211932434, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32201211932434 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 3412253 (mod 8388608): B = 32202061278994 (mod 79164837199872), clock 43, endpoint 38294835446 + 94143178827 z. -/
def route206 : Chain :=
  ⟨⟨32202061278994, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32202061278994 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 3412650 (mod 8388608): B = 32205807841042 (mod 79164837199872), clock 43, endpoint 114897872621 + 282429536481 z. -/
def route207 : Chain :=
  ⟨⟨32205807841042, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32205807841042 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 3412724 (mod 8388608): B = 32206506192658 (mod 79164837199872), clock 43, endpoint 344701092206 + 847288609443 z. -/
def route208 : Chain :=
  ⟨⟨32206506192658, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32206506192658 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 3413144 (mod 8388608): B = 32210469809938 (mod 79164837199872), clock 43, endpoint 12768278303 + 31381059609 z. -/
def route209 : Chain :=
  ⟨⟨32210469809938, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32210469809938 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 3413149 (mod 8388608): B = 32210516995858 (mod 79164837199872), clock 43, endpoint 4256099003 + 10460353203 z. -/
def route210 : Chain :=
  ⟨⟨32210516995858, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32210516995858 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 3413490 (mod 8388608): B = 32213735075602 (mod 79164837199872), clock 43, endpoint 344778461786 + 847288609443 z. -/
def route211 : Chain :=
  ⟨⟨32213735075602, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32213735075602 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 3413819 (mod 8388608): B = 32216839909138 (mod 79164837199872), clock 43, endpoint 38312410259 + 94143178827 z. -/
def route212 : Chain :=
  ⟨⟨32216839909138, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32216839909138 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 3414216 (mod 8388608): B = 32220586471186 (mod 79164837199872), clock 43, endpoint 114950597060 + 282429536481 z. -/
def route213 : Chain :=
  ⟨⟨32220586471186, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32220586471186 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 3414237 (mod 8388608): B = 32220784652050 (mod 79164837199872), clock 43, endpoint 4257455708 + 10460353203 z. -/
def route214 : Chain :=
  ⟨⟨32220784652050, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32220784652050 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 3414459 (mod 8388608): B = 32222879706898 (mod 79164837199872), clock 43, endpoint 1034629005944 + 2541865828329 z. -/
def route215 : Chain :=
  ⟨⟨32222879706898, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32222879706898 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 3414514 (mod 8388608): B = 32223398752018 (mod 79164837199872), clock 43, endpoint 38320210064 + 94143178827 z. -/
def route216 : Chain :=
  ⟨⟨32223398752018, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32223398752018 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 3414819 (mod 8388608): B = 32226277093138 (mod 79164837199872), clock 43, endpoint 114970898999 + 282429536481 z. -/
def route217 : Chain :=
  ⟨⟨32226277093138, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32226277093138 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 3415512 (mod 8388608): B = 32232817061650 (mod 79164837199872), clock 43, endpoint 12777136787 + 31381059609 z. -/
def route218 : Chain :=
  ⟨⟨32232817061650, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32232817061650 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 3415713 (mod 8388608): B = 32234713935634 (mod 79164837199872), clock 43, endpoint 115000998392 + 282429536481 z. -/
def route219 : Chain :=
  ⟨⟨32234713935634, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32234713935634 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 3415722 (mod 8388608): B = 32234798870290 (mod 79164837199872), clock 43, endpoint 12777922379 + 31381059609 z. -/
def route220 : Chain :=
  ⟨⟨32234798870290, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32234798870290 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 3415757 (mod 8388608): B = 32235129171730 (mod 79164837199872), clock 43, endpoint 12778053311 + 31381059609 z. -/
def route221 : Chain :=
  ⟨⟨32235129171730, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32235129171730 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 3415794 (mod 8388608): B = 32235478347538 (mod 79164837199872), clock 43, endpoint 115003725518 + 282429536481 z. -/
def route222 : Chain :=
  ⟨⟨32235478347538, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32235478347538 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 3415956 (mod 8388608): B = 32237007171346 (mod 79164837199872), clock 43, endpoint 115009179770 + 282429536481 z. -/
def route223 : Chain :=
  ⟨⟨32237007171346, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32237007171346 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 3416112 (mod 8388608): B = 32238479372050 (mod 79164837199872), clock 43, endpoint 3105389664344 + 7625597484987 z. -/
def route224 : Chain :=
  ⟨⟨32238479372050, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32238479372050 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 3416410 (mod 8388608): B = 32241291652882 (mod 79164837199872), clock 43, endpoint 115024465145 + 282429536481 z. -/
def route225 : Chain :=
  ⟨⟨32241291652882, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32241291652882 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 3416777 (mod 8388608): B = 32244755099410 (mod 79164837199872), clock 43, endpoint 38345607128 + 94143178827 z. -/
def route226 : Chain :=
  ⟨⟨32244755099410, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32244755099410 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 3416874 (mod 8388608): B = 32245670506258 (mod 79164837199872), clock 43, endpoint 12782231912 + 31381059609 z. -/
def route227 : Chain :=
  ⟨⟨32245670506258, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32245670506258 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 3417159 (mod 8388608): B = 32248360103698 (mod 79164837199872), clock 43, endpoint 38349894215 + 94143178827 z. -/
def route228 : Chain :=
  ⟨⟨32248360103698, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32248360103698 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 3417558 (mod 8388608): B = 32252125540114 (mod 79164837199872), clock 43, endpoint 115063116266 + 282429536481 z. -/
def route229 : Chain :=
  ⟨⟨32252125540114, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32252125540114 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 3417604 (mod 8388608): B = 32252559650578 (mod 79164837199872), clock 43, endpoint 115064665004 + 282429536481 z. -/
def route230 : Chain :=
  ⟨⟨32252559650578, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32252559650578 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 3417876 (mod 8388608): B = 32255126564626 (mod 79164837199872), clock 43, endpoint 345221468282 + 847288609443 z. -/
def route231 : Chain :=
  ⟨⟨32255126564626, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32255126564626 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 3417906 (mod 8388608): B = 32255409680146 (mod 79164837199872), clock 43, endpoint 1035673495274 + 2541865828329 z. -/
def route232 : Chain :=
  ⟨⟨32255409680146, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32255409680146 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 3418169 (mod 8388608): B = 32257891659538 (mod 79164837199872), clock 43, endpoint 38361229184 + 94143178827 z. -/
def route233 : Chain :=
  ⟨⟨32257891659538, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32257891659538 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 3418544 (mod 8388608): B = 32261430603538 (mod 79164837199872), clock 43, endpoint 115096313135 + 282429536481 z. -/
def route234 : Chain :=
  ⟨⟨32261430603538, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32261430603538 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 3418636 (mod 8388608): B = 32262298824466 (mod 79164837199872), clock 43, endpoint 1035894695501 + 2541865828329 z. -/
def route235 : Chain :=
  ⟨⟨32262298824466, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32262298824466 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 3419147 (mod 8388608): B = 32267121225490 (mod 79164837199872), clock 43, endpoint 38372205026 + 94143178827 z. -/
def route236 : Chain :=
  ⟨⟨32267121225490, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32267121225490 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 3419236 (mod 8388608): B = 32267961134866 (mod 79164837199872), clock 43, endpoint 12791067950 + 31381059609 z. -/
def route237 : Chain :=
  ⟨⟨32267961134866, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32267961134866 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 3419271 (mod 8388608): B = 32268291436306 (mod 79164837199872), clock 43, endpoint 12791198882 + 31381059609 z. -/
def route238 : Chain :=
  ⟨⟨32268291436306, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32268291436306 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 3419551 (mod 8388608): B = 32270933847826 (mod 79164837199872), clock 43, endpoint 12792246338 + 31381059609 z. -/
def route239 : Chain :=
  ⟨⟨32270933847826, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32270933847826 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 3419595 (mod 8388608): B = 32271349083922 (mod 79164837199872), clock 43, endpoint 12792410939 + 31381059609 z. -/
def route240 : Chain :=
  ⟨⟨32271349083922, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32271349083922 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 3419853 (mod 8388608): B = 32273783877394 (mod 79164837199872), clock 43, endpoint 38380128284 + 94143178827 z. -/
def route241 : Chain :=
  ⟨⟨32273783877394, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32273783877394 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 3420118 (mod 8388608): B = 32276284731154 (mod 79164837199872), clock 43, endpoint 38383102307 + 94143178827 z. -/
def route242 : Chain :=
  ⟨⟨32276284731154, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32276284731154 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 3420177 (mod 8388608): B = 32276841525010 (mod 79164837199872), clock 43, endpoint 4264862717 + 10460353203 z. -/
def route243 : Chain :=
  ⟨⟨32276841525010, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32276841525010 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 3421117 (mod 8388608): B = 32285712477970 (mod 79164837199872), clock 43, endpoint 12798104609 + 31381059609 z. -/
def route244 : Chain :=
  ⟨⟨32285712477970, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32285712477970 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 3421133 (mod 8388608): B = 32285863472914 (mod 79164837199872), clock 43, endpoint 38394493391 + 94143178827 z. -/
def route245 : Chain :=
  ⟨⟨32285863472914, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32285863472914 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 3421268 (mod 8388608): B = 32287137492754 (mod 79164837199872), clock 43, endpoint 345564076133 + 847288609443 z. -/
def route246 : Chain :=
  ⟨⟨32287137492754, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32287137492754 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 3421307 (mod 8388608): B = 32287505542930 (mod 79164837199872), clock 43, endpoint 345568015316 + 847288609443 z. -/
def route247 : Chain :=
  ⟨⟨32287505542930, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32287505542930 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 3421919 (mod 8388608): B = 32293281099538 (mod 79164837199872), clock 43, endpoint 12801104822 + 31381059609 z. -/
def route248 : Chain :=
  ⟨⟨32293281099538, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32293281099538 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 3421979 (mod 8388608): B = 32293847330578 (mod 79164837199872), clock 43, endpoint 115211963486 + 282429536481 z. -/
def route249 : Chain :=
  ⟨⟨32293847330578, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32293847330578 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 3422049 (mod 8388608): B = 32294507933458 (mod 79164837199872), clock 43, endpoint 115214320262 + 282429536481 z. -/
def route250 : Chain :=
  ⟨⟨32294507933458, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32294507933458 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 3422207 (mod 8388608): B = 32295999008530 (mod 79164837199872), clock 43, endpoint 38406546614 + 94143178827 z. -/
def route251 : Chain :=
  ⟨⟨32295999008530, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32295999008530 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 3422324 (mod 8388608): B = 32297103159058 (mod 79164837199872), clock 43, endpoint 345670737068 + 847288609443 z. -/
def route252 : Chain :=
  ⟨⟨32297103159058, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32297103159058 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 3422500 (mod 8388608): B = 32298764103442 (mod 79164837199872), clock 43, endpoint 1037065541672 + 2541865828329 z. -/
def route253 : Chain :=
  ⟨⟨32298764103442, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32298764103442 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 3423128 (mod 8388608): B = 32304690654994 (mod 79164837199872), clock 43, endpoint 115250648276 + 282429536481 z. -/
def route254 : Chain :=
  ⟨⟨32304690654994, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32304690654994 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 3423460 (mod 8388608): B = 32307823800082 (mod 79164837199872), clock 43, endpoint 38420608709 + 94143178827 z. -/
def route255 : Chain :=
  ⟨⟨32307823800082, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32307823800082 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 3423870 (mod 8388608): B = 32311693045522 (mod 79164837199872), clock 43, endpoint 115275630098 + 282429536481 z. -/
def route256 : Chain :=
  ⟨⟨32311693045522, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32311693045522 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 3423905 (mod 8388608): B = 32312023346962 (mod 79164837199872), clock 43, endpoint 115276808486 + 282429536481 z. -/
def route257 : Chain :=
  ⟨⟨32312023346962, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32312023346962 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 3423913 (mod 8388608): B = 32312098844434 (mod 79164837199872), clock 43, endpoint 38425692611 + 94143178827 z. -/
def route258 : Chain :=
  ⟨⟨32312098844434, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32312098844434 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 3424322 (mod 8388608): B = 32315958652690 (mod 79164837199872), clock 43, endpoint 12810094238 + 31381059609 z. -/
def route259 : Chain :=
  ⟨⟨32315958652690, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32315958652690 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 3424847 (mod 8388608): B = 32320913174290 (mod 79164837199872), clock 43, endpoint 12812058218 + 31381059609 z. -/
def route260 : Chain :=
  ⟨⟨32320913174290, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32320913174290 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 3425059 (mod 8388608): B = 32322913857298 (mod 79164837199872), clock 43, endpoint 345946984850 + 847288609443 z. -/
def route261 : Chain :=
  ⟨⟨32322913857298, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32322913857298 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 3425136 (mod 8388608): B = 32323640520466 (mod 79164837199872), clock 43, endpoint 345954762209 + 847288609443 z. -/
def route262 : Chain :=
  ⟨⟨32323640520466, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32323640520466 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 3425390 (mod 8388608): B = 32326037565202 (mod 79164837199872), clock 43, endpoint 115326805799 + 282429536481 z. -/
def route263 : Chain :=
  ⟨⟨32326037565202, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32326037565202 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 3425444 (mod 8388608): B = 32326547173138 (mod 79164837199872), clock 43, endpoint 38442874628 + 94143178827 z. -/
def route264 : Chain :=
  ⟨⟨32326547173138, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32326547173138 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 3425543 (mod 8388608): B = 32327481454354 (mod 79164837199872), clock 43, endpoint 4271553965 + 10460353203 z. -/
def route265 : Chain :=
  ⟨⟨32327481454354, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32327481454354 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 3425723 (mod 8388608): B = 32329180147474 (mod 79164837199872), clock 43, endpoint 38446005773 + 94143178827 z. -/
def route266 : Chain :=
  ⟨⟨32329180147474, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32329180147474 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 3425887 (mod 8388608): B = 32330727845650 (mod 79164837199872), clock 43, endpoint 4271982923 + 10460353203 z. -/
def route267 : Chain :=
  ⟨⟨32330727845650, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32330727845650 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 3426071 (mod 8388608): B = 32332464287506 (mod 79164837199872), clock 43, endpoint 38449911287 + 94143178827 z. -/
def route268 : Chain :=
  ⟨⟨32332464287506, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32332464287506 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 3426579 (mod 8388608): B = 32337258376978 (mod 79164837199872), clock 43, endpoint 346100511953 + 847288609443 z. -/
def route269 : Chain :=
  ⟨⟨32337258376978, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32337258376978 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 3426690 (mod 8388608): B = 32338305904402 (mod 79164837199872), clock 43, endpoint 12818952722 + 31381059609 z. -/
def route270 : Chain :=
  ⟨⟨32338305904402, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32338305904402 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 3426919 (mod 8388608): B = 32340467019538 (mod 79164837199872), clock 43, endpoint 38459428175 + 94143178827 z. -/
def route271 : Chain :=
  ⟨⟨32340467019538, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32340467019538 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 3427168 (mod 8388608): B = 32342816878354 (mod 79164837199872), clock 43, endpoint 115386667904 + 282429536481 z. -/
def route272 : Chain :=
  ⟨⟨32342816878354, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32342816878354 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 3427220 (mod 8388608): B = 32343307611922 (mod 79164837199872), clock 43, endpoint 38462806217 + 94143178827 z. -/
def route273 : Chain :=
  ⟨⟨32343307611922, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32343307611922 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 3427399 (mod 8388608): B = 32344996867858 (mod 79164837199872), clock 43, endpoint 346183335785 + 847288609443 z. -/
def route274 : Chain :=
  ⟨⟨32344996867858, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32344996867858 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 3427444 (mod 8388608): B = 32345421541138 (mod 79164837199872), clock 43, endpoint 115395960332 + 282429536481 z. -/
def route275 : Chain :=
  ⟨⟨32345421541138, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32345421541138 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 3427707 (mod 8388608): B = 32347903520530 (mod 79164837199872), clock 43, endpoint 38468271692 + 94143178827 z. -/
def route276 : Chain :=
  ⟨⟨32347903520530, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32347903520530 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 3427844 (mod 8388608): B = 32349196414738 (mod 79164837199872), clock 43, endpoint 346228282865 + 847288609443 z. -/
def route277 : Chain :=
  ⟨⟨32349196414738, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32349196414738 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 3428427 (mod 8388608): B = 32354698293010 (mod 79164837199872), clock 43, endpoint 4275150230 + 10460353203 z. -/
def route278 : Chain :=
  ⟨⟨32354698293010, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32354698293010 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 3428459 (mod 8388608): B = 32355000282898 (mod 79164837199872), clock 43, endpoint 346290400739 + 847288609443 z. -/
def route279 : Chain :=
  ⟨⟨32355000282898, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32355000282898 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 3428715 (mod 8388608): B = 32357416202002 (mod 79164837199872), clock 43, endpoint 346316257937 + 847288609443 z. -/
def route280 : Chain :=
  ⟨⟨32357416202002, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32357416202002 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 3428772 (mod 8388608): B = 32357954121490 (mod 79164837199872), clock 43, endpoint 346322015201 + 847288609443 z. -/
def route281 : Chain :=
  ⟨⟨32357954121490, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32357954121490 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 3428902 (mod 8388608): B = 32359180955410 (mod 79164837199872), clock 43, endpoint 38481682868 + 94143178827 z. -/
def route282 : Chain :=
  ⟨⟨32359180955410, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32359180955410 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 3429521 (mod 8388608): B = 32365022572306 (mod 79164837199872), clock 43, endpoint 115465889234 + 282429536481 z. -/
def route283 : Chain :=
  ⟨⟨32365022572306, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32365022572306 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 3429552 (mod 8388608): B = 32365315125010 (mod 79164837199872), clock 43, endpoint 38488977650 + 94143178827 z. -/
def route284 : Chain :=
  ⟨⟨32365315125010, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32365315125010 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 3429590 (mod 8388608): B = 32365673738002 (mod 79164837199872), clock 43, endpoint 1039213911071 + 2541865828329 z. -/
def route285 : Chain :=
  ⟨⟨32365673738002, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32365673738002 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 3430077 (mod 8388608): B = 32370269646610 (mod 79164837199872), clock 43, endpoint 38494869590 + 94143178827 z. -/
def route286 : Chain :=
  ⟨⟨32370269646610, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32370269646610 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 3430241 (mod 8388608): B = 32371817344786 (mod 79164837199872), clock 43, endpoint 115490130356 + 282429536481 z. -/
def route287 : Chain :=
  ⟨⟨32371817344786, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32371817344786 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 3430369 (mod 8388608): B = 32373025304338 (mod 79164837199872), clock 43, endpoint 115494439889 + 282429536481 z. -/
def route288 : Chain :=
  ⟨⟨32373025304338, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32373025304338 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 3430446 (mod 8388608): B = 32373751967506 (mod 79164837199872), clock 43, endpoint 12833003594 + 31381059609 z. -/
def route289 : Chain :=
  ⟨⟨32373751967506, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32373751967506 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 3430562 (mod 8388608): B = 32374846680850 (mod 79164837199872), clock 43, endpoint 38500312619 + 94143178827 z. -/
def route290 : Chain :=
  ⟨⟨32374846680850, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32374846680850 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 3431143 (mod 8388608): B = 32380329684754 (mod 79164837199872), clock 43, endpoint 12835611011 + 31381059609 z. -/
def route291 : Chain :=
  ⟨⟨32380329684754, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32380329684754 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 3431154 (mod 8388608): B = 32380433493778 (mod 79164837199872), clock 43, endpoint 38506956482 + 94143178827 z. -/
def route292 : Chain :=
  ⟨⟨32380433493778, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32380433493778 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 3431745 (mod 8388608): B = 32386010869522 (mod 79164837199872), clock 43, endpoint 38513589122 + 94143178827 z. -/
def route293 : Chain :=
  ⟨⟨32386010869522, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32386010869522 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 3431769 (mod 8388608): B = 32386237361938 (mod 79164837199872), clock 43, endpoint 4279317608 + 10460353203 z. -/
def route294 : Chain :=
  ⟨⟨32386237361938, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32386237361938 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 3432722 (mod 8388608): B = 32395230998290 (mod 79164837199872), clock 43, endpoint 38524553741 + 94143178827 z. -/
def route295 : Chain :=
  ⟨⟨32395230998290, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32395230998290 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 3432840 (mod 8388608): B = 32396344586002 (mod 79164837199872), clock 43, endpoint 115577634071 + 282429536481 z. -/
def route296 : Chain :=
  ⟨⟨32396344586002, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32396344586002 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 3432887 (mod 8388608): B = 32396788133650 (mod 79164837199872), clock 43, endpoint 12842135165 + 31381059609 z. -/
def route297 : Chain :=
  ⟨⟨32396788133650, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32396788133650 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 3433486 (mod 8388608): B = 32402441006866 (mod 79164837199872), clock 43, endpoint 38533127915 + 94143178827 z. -/
def route298 : Chain :=
  ⟨⟨32402441006866, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32402441006866 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 3433575 (mod 8388608): B = 32403280916242 (mod 79164837199872), clock 43, endpoint 115602380219 + 282429536481 z. -/
def route299 : Chain :=
  ⟨⟨32403280916242, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32403280916242 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 3433683 (mod 8388608): B = 32404300132114 (mod 79164837199872), clock 43, endpoint 12845112932 + 31381059609 z. -/
def route300 : Chain :=
  ⟨⟨32404300132114, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32404300132114 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 3433906 (mod 8388608): B = 32406404624146 (mod 79164837199872), clock 43, endpoint 38537841467 + 94143178827 z. -/
def route301 : Chain :=
  ⟨⟨32406404624146, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32406404624146 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 3433936 (mod 8388608): B = 32406687739666 (mod 79164837199872), clock 43, endpoint 346843603334 + 847288609443 z. -/
def route302 : Chain :=
  ⟨⟨32406687739666, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32406687739666 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 3434289 (mod 8388608): B = 32410019065618 (mod 79164837199872), clock 43, endpoint 4282459976 + 10460353203 z. -/
def route303 : Chain :=
  ⟨⟨32410019065618, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32410019065618 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 3434461 (mod 8388608): B = 32411642261266 (mod 79164837199872), clock 43, endpoint 38544070088 + 94143178827 z. -/
def route304 : Chain :=
  ⟨⟨32411642261266, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32411642261266 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 3434697 (mod 8388608): B = 32413869436690 (mod 79164837199872), clock 43, endpoint 115640155964 + 282429536481 z. -/
def route305 : Chain :=
  ⟨⟨32413869436690, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32413869436690 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 3434729 (mod 8388608): B = 32414171426578 (mod 79164837199872), clock 43, endpoint 4283008643 + 10460353203 z. -/
def route306 : Chain :=
  ⟨⟨32414171426578, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32414171426578 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 3434771 (mod 8388608): B = 32414567788306 (mod 79164837199872), clock 43, endpoint 3122351480117 + 7625597484987 z. -/
def route307 : Chain :=
  ⟨⟨32414567788306, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32414567788306 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 3434845 (mod 8388608): B = 32415266139922 (mod 79164837199872), clock 43, endpoint 38548379621 + 94143178827 z. -/
def route308 : Chain :=
  ⟨⟨32415266139922, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32415266139922 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 3434864 (mod 8388608): B = 32415445446418 (mod 79164837199872), clock 43, endpoint 346937335670 + 847288609443 z. -/
def route309 : Chain :=
  ⟨⟨32415445446418, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32415445446418 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 3434940 (mod 8388608): B = 32416162672402 (mod 79164837199872), clock 43, endpoint 115648337342 + 282429536481 z. -/
def route310 : Chain :=
  ⟨⟨32416162672402, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32416162672402 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 3435034 (mod 8388608): B = 32417049767698 (mod 79164837199872), clock 43, endpoint 115651502156 + 282429536481 z. -/
def route311 : Chain :=
  ⟨⟨32417049767698, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32417049767698 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 3436014 (mod 8388608): B = 32426298208018 (mod 79164837199872), clock 43, endpoint 347053491044 + 847288609443 z. -/
def route312 : Chain :=
  ⟨⟨32426298208018, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32426298208018 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 3436654 (mod 8388608): B = 32432338005778 (mod 79164837199872), clock 43, endpoint 38568681560 + 94143178827 z. -/
def route313 : Chain :=
  ⟨⟨32432338005778, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32432338005778 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 3437156 (mod 8388608): B = 32437075472146 (mod 79164837199872), clock 43, endpoint 1041506515145 + 2541865828329 z. -/
def route314 : Chain :=
  ⟨⟨32437075472146, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32437075472146 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 3437934 (mod 8388608): B = 32444417601298 (mod 79164837199872), clock 43, endpoint 115749140006 + 282429536481 z. -/
def route315 : Chain :=
  ⟨⟨32444417601298, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32444417601298 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 3438062 (mod 8388608): B = 32445625560850 (mod 79164837199872), clock 43, endpoint 115753449539 + 282429536481 z. -/
def route316 : Chain :=
  ⟨⟨32445625560850, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32445625560850 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 3438079 (mod 8388608): B = 32445785992978 (mod 79164837199872), clock 43, endpoint 347262065696 + 847288609443 z. -/
def route317 : Chain :=
  ⟨⟨32445785992978, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32445785992978 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 3438187 (mod 8388608): B = 32446805208850 (mod 79164837199872), clock 43, endpoint 38585886023 + 94143178827 z. -/
def route318 : Chain :=
  ⟨⟨32446805208850, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32446805208850 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 3438290 (mod 8388608): B = 32447777238802 (mod 79164837199872), clock 43, endpoint 38587041965 + 94143178827 z. -/
def route319 : Chain :=
  ⟨⟨32447777238802, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32447777238802 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 3438873 (mod 8388608): B = 32453279117074 (mod 79164837199872), clock 43, endpoint 4288176092 + 10460353203 z. -/
def route320 : Chain :=
  ⟨⟨32453279117074, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32453279117074 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 3439930 (mod 8388608): B = 32463254220562 (mod 79164837199872), clock 43, endpoint 115816341782 + 282429536481 z. -/
def route321 : Chain :=
  ⟨⟨32463254220562, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32463254220562 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 3440882 (mod 8388608): B = 32472238419730 (mod 79164837199872), clock 43, endpoint 115848393932 + 282429536481 z. -/
def route322 : Chain :=
  ⟨⟨32472238419730, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32472238419730 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 3442082 (mod 8388608): B = 32483563040530 (mod 79164837199872), clock 43, endpoint 347666387402 + 847288609443 z. -/
def route323 : Chain :=
  ⟨⟨32483563040530, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32483563040530 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 3442244 (mod 8388608): B = 32485091864338 (mod 79164837199872), clock 43, endpoint 347682750158 + 847288609443 z. -/
def route324 : Chain :=
  ⟨⟨32485091864338, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32485091864338 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 3442494 (mod 8388608): B = 32487451160338 (mod 79164837199872), clock 43, endpoint 115902667109 + 282429536481 z. -/
def route325 : Chain :=
  ⟨⟨32487451160338, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32487451160338 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 3443130 (mod 8388608): B = 32493453209362 (mod 79164837199872), clock 43, endpoint 38641360034 + 94143178827 z. -/
def route326 : Chain :=
  ⟨⟨32493453209362, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32493453209362 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 3443198 (mod 8388608): B = 32494094937874 (mod 79164837199872), clock 43, endpoint 38642123180 + 94143178827 z. -/
def route327 : Chain :=
  ⟨⟨32494094937874, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32494094937874 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 3443219 (mod 8388608): B = 32494293118738 (mod 79164837199872), clock 43, endpoint 347781229715 + 847288609443 z. -/
def route328 : Chain :=
  ⟨⟨32494293118738, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32494293118738 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 3443725 (mod 8388608): B = 32499068333842 (mod 79164837199872), clock 43, endpoint 38648037566 + 94143178827 z. -/
def route329 : Chain :=
  ⟨⟨32499068333842, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32499068333842 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 3443887 (mod 8388608): B = 32500597157650 (mod 79164837199872), clock 43, endpoint 12883285217 + 31381059609 z. -/
def route330 : Chain :=
  ⟨⟨32500597157650, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32500597157650 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 3444193 (mod 8388608): B = 32503484935954 (mod 79164837199872), clock 43, endpoint 115959869426 + 282429536481 z. -/
def route331 : Chain :=
  ⟨⟨32503484935954, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32503484935954 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 3444240 (mod 8388608): B = 32503928483602 (mod 79164837199872), clock 43, endpoint 347884355486 + 847288609443 z. -/
def route332 : Chain :=
  ⟨⟨32503928483602, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32503928483602 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 3444432 (mod 8388608): B = 32505740422930 (mod 79164837199872), clock 43, endpoint 1043711245154 + 2541865828329 z. -/
def route333 : Chain :=
  ⟨⟨32505740422930, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32505740422930 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 3444532 (mod 8388608): B = 32506684141330 (mod 79164837199872), clock 43, endpoint 1043741546549 + 2541865828329 z. -/
def route334 : Chain :=
  ⟨⟨32506684141330, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32506684141330 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 3445291 (mod 8388608): B = 32513846963986 (mod 79164837199872), clock 43, endpoint 38665612379 + 94143178827 z. -/
def route335 : Chain :=
  ⟨⟨32513846963986, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32513846963986 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 3445635 (mod 8388608): B = 32517093355282 (mod 79164837199872), clock 43, endpoint 38669473001 + 94143178827 z. -/
def route336 : Chain :=
  ⟨⟨32517093355282, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32517093355282 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 3445790 (mod 8388608): B = 32518556118802 (mod 79164837199872), clock 43, endpoint 116013637577 + 282429536481 z. -/
def route337 : Chain :=
  ⟨⟨32518556118802, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32518556118802 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 3445931 (mod 8388608): B = 32519886761746 (mod 79164837199872), clock 43, endpoint 116018384798 + 282429536481 z. -/
def route338 : Chain :=
  ⟨⟨32519886761746, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32519886761746 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 3445985 (mod 8388608): B = 32520396369682 (mod 79164837199872), clock 43, endpoint 38673400961 + 94143178827 z. -/
def route339 : Chain :=
  ⟨⟨32520396369682, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32520396369682 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 3446347 (mod 8388608): B = 32523812630290 (mod 79164837199872), clock 43, endpoint 116032390778 + 282429536481 z. -/
def route340 : Chain :=
  ⟨⟨32523812630290, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32523812630290 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 3446696 (mod 8388608): B = 32527106207506 (mod 79164837199872), clock 43, endpoint 348132422963 + 847288609443 z. -/
def route341 : Chain :=
  ⟨⟨32527106207506, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32527106207506 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 3446750 (mod 8388608): B = 32527615815442 (mod 79164837199872), clock 43, endpoint 348137877215 + 847288609443 z. -/
def route342 : Chain :=
  ⟨⟨32527615815442, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32527615815442 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 3447159 (mod 8388608): B = 32531475623698 (mod 79164837199872), clock 43, endpoint 116059729376 + 282429536481 z. -/
def route343 : Chain :=
  ⟨⟨32531475623698, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32531475623698 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 3448420 (mod 8388608): B = 32543375912722 (mod 79164837199872), clock 43, endpoint 38700728336 + 94143178827 z. -/
def route344 : Chain :=
  ⟨⟨32543375912722, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32543375912722 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 3448687 (mod 8388608): B = 32545895640850 (mod 79164837199872), clock 43, endpoint 4300413869 + 10460353203 z. -/
def route345 : Chain :=
  ⟨⟨32545895640850, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32545895640850 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 3448956 (mod 8388608): B = 32548434243346 (mod 79164837199872), clock 43, endpoint 348360693524 + 847288609443 z. -/
def route346 : Chain :=
  ⟨⟨32548434243346, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32548434243346 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 3449037 (mod 8388608): B = 32549198655250 (mod 79164837199872), clock 43, endpoint 12902550923 + 31381059609 z. -/
def route347 : Chain :=
  ⟨⟨32549198655250, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32549198655250 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 3449276 (mod 8388608): B = 32551454142226 (mod 79164837199872), clock 43, endpoint 348393015020 + 847288609443 z. -/
def route348 : Chain :=
  ⟨⟨32551454142226, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32551454142226 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 3449386 (mod 8388608): B = 32552492232466 (mod 79164837199872), clock 43, endpoint 4301285501 + 10460353203 z. -/
def route349 : Chain :=
  ⟨⟨32552492232466, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32552492232466 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 3449654 (mod 8388608): B = 32555021397778 (mod 79164837199872), clock 43, endpoint 116143731596 + 282429536481 z. -/
def route350 : Chain :=
  ⟨⟨32555021397778, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32555021397778 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 3449735 (mod 8388608): B = 32555785809682 (mod 79164837199872), clock 43, endpoint 116146458722 + 282429536481 z. -/
def route351 : Chain :=
  ⟨⟨32555785809682, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32555785809682 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 3449984 (mod 8388608): B = 32558135668498 (mod 79164837199872), clock 43, endpoint 348464526329 + 847288609443 z. -/
def route352 : Chain :=
  ⟨⟨32558135668498, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32558135668498 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 3450571 (mod 8388608): B = 32563675295506 (mod 79164837199872), clock 43, endpoint 12908289485 + 31381059609 z. -/
def route353 : Chain :=
  ⟨⟨32563675295506, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32563675295506 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 3450603 (mod 8388608): B = 32563977285394 (mod 79164837199872), clock 43, endpoint 12908409194 + 31381059609 z. -/
def route354 : Chain :=
  ⟨⟨32563977285394, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32563977285394 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 3450813 (mod 8388608): B = 32565959094034 (mod 79164837199872), clock 43, endpoint 12909194786 + 31381059609 z. -/
def route355 : Chain :=
  ⟨⟨32565959094034, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32565959094034 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 3451011 (mod 8388608): B = 32567827656466 (mod 79164837199872), clock 43, endpoint 1045704774386 + 2541865828329 z. -/
def route356 : Chain :=
  ⟨⟨32567827656466, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32567827656466 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 3451241 (mod 8388608): B = 32569998208786 (mod 79164837199872), clock 43, endpoint 38732387690 + 94143178827 z. -/
def route357 : Chain :=
  ⟨⟨32569998208786, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32569998208786 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 3451360 (mod 8388608): B = 32571121233682 (mod 79164837199872), clock 43, endpoint 116201169587 + 282429536481 z. -/
def route358 : Chain :=
  ⟨⟨32571121233682, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32571121233682 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 3451367 (mod 8388608): B = 32571187293970 (mod 79164837199872), clock 43, endpoint 12911267252 + 31381059609 z. -/
def route359 : Chain :=
  ⟨⟨32571187293970, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32571187293970 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 3451623 (mod 8388608): B = 32573603213074 (mod 79164837199872), clock 43, endpoint 38736674777 + 94143178827 z. -/
def route360 : Chain :=
  ⟨⟨32573603213074, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32573603213074 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 3452242 (mod 8388608): B = 32579444829970 (mod 79164837199872), clock 43, endpoint 12914540552 + 31381059609 z. -/
def route361 : Chain :=
  ⟨⟨32579444829970, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32579444829970 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 3452737 (mod 8388608): B = 32584116236050 (mod 79164837199872), clock 43, endpoint 38749176911 + 94143178827 z. -/
def route362 : Chain :=
  ⟨⟨32584116236050, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32584116236050 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 3452784 (mod 8388608): B = 32584559783698 (mod 79164837199872), clock 43, endpoint 348747339413 + 847288609443 z. -/
def route363 : Chain :=
  ⟨⟨32584559783698, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32584559783698 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 3453149 (mod 8388608): B = 32588004355858 (mod 79164837199872), clock 43, endpoint 12917933561 + 31381059609 z. -/
def route364 : Chain :=
  ⟨⟨32588004355858, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32588004355858 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 3453248 (mod 8388608): B = 32588938637074 (mod 79164837199872), clock 43, endpoint 12918303911 + 31381059609 z. -/
def route365 : Chain :=
  ⟨⟨32588938637074, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32588938637074 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 3453936 (mod 8388608): B = 32595431419666 (mod 79164837199872), clock 43, endpoint 116287898933 + 282429536481 z. -/
def route366 : Chain :=
  ⟨⟨32595431419666, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32595431419666 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 3454678 (mod 8388608): B = 32602433810194 (mod 79164837199872), clock 43, endpoint 116312880755 + 282429536481 z. -/
def route367 : Chain :=
  ⟨⟨32602433810194, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32602433810194 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 3455104 (mod 8388608): B = 32606454050578 (mod 79164837199872), clock 43, endpoint 38775741140 + 94143178827 z. -/
def route368 : Chain :=
  ⟨⟨32606454050578, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32606454050578 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 3455696 (mod 8388608): B = 32612040863506 (mod 79164837199872), clock 43, endpoint 38782385003 + 94143178827 z. -/
def route369 : Chain :=
  ⟨⟨32612040863506, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32612040863506 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 3455763 (mod 8388608): B = 32612673154834 (mod 79164837199872), clock 43, endpoint 349048232336 + 847288609443 z. -/
def route370 : Chain :=
  ⟨⟨32612673154834, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32612673154834 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 3455851 (mod 8388608): B = 32613503627026 (mod 79164837199872), clock 43, endpoint 116352373583 + 282429536481 z. -/
def route371 : Chain :=
  ⟨⟨32613503627026, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32613503627026 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 3456011 (mod 8388608): B = 32615013576466 (mod 79164837199872), clock 43, endpoint 38785920167 + 94143178827 z. -/
def route372 : Chain :=
  ⟨⟨32615013576466, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32615013576466 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 3456140 (mod 8388608): B = 32616230973202 (mod 79164837199872), clock 43, endpoint 116362103699 + 282429536481 z. -/
def route373 : Chain :=
  ⟨⟨32616230973202, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32616230973202 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 3456372 (mod 8388608): B = 32618420399890 (mod 79164837199872), clock 43, endpoint 116369914727 + 282429536481 z. -/
def route374 : Chain :=
  ⟨⟨32618420399890, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32618420399890 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 3456393 (mod 8388608): B = 32618618580754 (mod 79164837199872), clock 43, endpoint 38790207254 + 94143178827 z. -/
def route375 : Chain :=
  ⟨⟨32618618580754, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32618618580754 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 3456656 (mod 8388608): B = 32621100560146 (mod 79164837199872), clock 43, endpoint 349138429508 + 847288609443 z. -/
def route376 : Chain :=
  ⟨⟨32621100560146, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32621100560146 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 3456950 (mod 8388608): B = 32623875092242 (mod 79164837199872), clock 43, endpoint 38796458321 + 94143178827 z. -/
def route377 : Chain :=
  ⟨⟨32623875092242, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32623875092242 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 3457074 (mod 8388608): B = 32625045303058 (mod 79164837199872), clock 43, endpoint 349180649462 + 847288609443 z. -/
def route378 : Chain :=
  ⟨⟨32625045303058, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32625045303058 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 3457262 (mod 8388608): B = 32626819493650 (mod 79164837199872), clock 43, endpoint 38799959816 + 94143178827 z. -/
def route379 : Chain :=
  ⟨⟨32626819493650, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32626819493650 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 3457609 (mod 8388608): B = 32630094196498 (mod 79164837199872), clock 43, endpoint 349234686965 + 847288609443 z. -/
def route380 : Chain :=
  ⟨⟨32630094196498, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32630094196498 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 3457811 (mod 8388608): B = 32632000507666 (mod 79164837199872), clock 43, endpoint 116418363302 + 282429536481 z. -/
def route381 : Chain :=
  ⟨⟨32632000507666, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32632000507666 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 3457997 (mod 8388608): B = 32633755823890 (mod 79164837199872), clock 43, endpoint 38808208532 + 94143178827 z. -/
def route382 : Chain :=
  ⟨⟨32633755823890, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32633755823890 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 3458392 (mod 8388608): B = 32637483511570 (mod 79164837199872), clock 43, endpoint 116437924541 + 282429536481 z. -/
def route383 : Chain :=
  ⟨⟨32637483511570, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32637483511570 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 3459700 (mod 8388608): B = 32649827348242 (mod 79164837199872), clock 43, endpoint 38827320860 + 94143178827 z. -/
def route384 : Chain :=
  ⟨⟨32649827348242, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32649827348242 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 3459784 (mod 8388608): B = 32650620071698 (mod 79164837199872), clock 43, endpoint 116484790709 + 282429536481 z. -/
def route385 : Chain :=
  ⟨⟨32650620071698, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32650620071698 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 3459799 (mod 8388608): B = 32650761629458 (mod 79164837199872), clock 43, endpoint 116485295732 + 282429536481 z. -/
def route386 : Chain :=
  ⟨⟨32650761629458, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32650761629458 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 3459838 (mod 8388608): B = 32651129679634 (mod 79164837199872), clock 43, endpoint 38828869598 + 94143178827 z. -/
def route387 : Chain :=
  ⟨⟨32651129679634, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32651129679634 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 3460087 (mod 8388608): B = 32653479538450 (mod 79164837199872), clock 43, endpoint 349484976542 + 847288609443 z. -/
def route388 : Chain :=
  ⟨⟨32653479538450, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32653479538450 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 3460430 (mod 8388608): B = 32656716492562 (mod 79164837199872), clock 43, endpoint 38835513461 + 94143178827 z. -/
def route389 : Chain :=
  ⟨⟨32656716492562, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32656716492562 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 3460759 (mod 8388608): B = 32659821326098 (mod 79164837199872), clock 43, endpoint 116517617228 + 282429536481 z. -/
def route390 : Chain :=
  ⟨⟨32659821326098, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32659821326098 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 3460906 (mod 8388608): B = 32661208592146 (mod 79164837199872), clock 43, endpoint 12946951829 + 31381059609 z. -/
def route391 : Chain :=
  ⟨⟨32661208592146, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32661208592146 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 3460919 (mod 8388608): B = 32661331275538 (mod 79164837199872), clock 43, endpoint 38841001382 + 94143178827 z. -/
def route392 : Chain :=
  ⟨⟨32661331275538, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32661331275538 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 3460983 (mod 8388608): B = 32661935255314 (mod 79164837199872), clock 43, endpoint 116525158910 + 282429536481 z. -/
def route393 : Chain :=
  ⟨⟨32661935255314, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32661935255314 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 3461104 (mod 8388608): B = 32663077154578 (mod 79164837199872), clock 43, endpoint 349587698294 + 847288609443 z. -/
def route394 : Chain :=
  ⟨⟨32663077154578, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32663077154578 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 3461140 (mod 8388608): B = 32663416893202 (mod 79164837199872), clock 43, endpoint 349591334462 + 847288609443 z. -/
def route395 : Chain :=
  ⟨⟨32663416893202, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32663416893202 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 3461153 (mod 8388608): B = 32663539576594 (mod 79164837199872), clock 43, endpoint 116530882508 + 282429536481 z. -/
def route396 : Chain :=
  ⟨⟨32663539576594, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32663539576594 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 3461266 (mod 8388608): B = 32664605978386 (mod 79164837199872), clock 43, endpoint 349604061059 + 847288609443 z. -/
def route397 : Chain :=
  ⟨⟨32664605978386, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32664605978386 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 3461470 (mod 8388608): B = 32666531163922 (mod 79164837199872), clock 43, endpoint 116541555335 + 282429536481 z. -/
def route398 : Chain :=
  ⟨⟨32666531163922, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32666531163922 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 3461791 (mod 8388608): B = 32669560499986 (mod 79164837199872), clock 43, endpoint 38850787613 + 94143178827 z. -/
def route399 : Chain :=
  ⟨⟨32669560499986, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32669560499986 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 3462057 (mod 8388608): B = 32672070790930 (mod 79164837199872), clock 43, endpoint 4317085874 + 10460353203 z. -/
def route400 : Chain :=
  ⟨⟨32672070790930, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32672070790930 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 3462588 (mod 8388608): B = 32677081935634 (mod 79164837199872), clock 43, endpoint 38859732137 + 94143178827 z. -/
def route401 : Chain :=
  ⟨⟨32677081935634, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32677081935634 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 3462763 (mod 8388608): B = 32678733442834 (mod 79164837199872), clock 43, endpoint 38861696117 + 94143178827 z. -/
def route402 : Chain :=
  ⟨⟨32678733442834, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32678733442834 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 3463856 (mod 8388608): B = 32689048284946 (mod 79164837199872), clock 43, endpoint 1049596989464 + 2541865828329 z. -/
def route403 : Chain :=
  ⟨⟨32689048284946, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32689048284946 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 3464178 (mod 8388608): B = 32692087058194 (mod 79164837199872), clock 43, endpoint 12959192099 + 31381059609 z. -/
def route404 : Chain :=
  ⟨⟨32692087058194, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32692087058194 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 3464226 (mod 8388608): B = 32692540043026 (mod 79164837199872), clock 43, endpoint 38878114988 + 94143178827 z. -/
def route405 : Chain :=
  ⟨⟨32692540043026, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32692540043026 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 3464329 (mod 8388608): B = 32693512072978 (mod 79164837199872), clock 43, endpoint 38879270930 + 94143178827 z. -/
def route406 : Chain :=
  ⟨⟨32693512072978, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32693512072978 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 3464414 (mod 8388608): B = 32694314233618 (mod 79164837199872), clock 43, endpoint 116640674588 + 282429536481 z. -/
def route407 : Chain :=
  ⟨⟨32694314233618, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32694314233618 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 3464851 (mod 8388608): B = 32698438283026 (mod 79164837199872), clock 43, endpoint 38885129201 + 94143178827 z. -/
def route408 : Chain :=
  ⟨⟨32698438283026, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32698438283026 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 3464918 (mod 8388608): B = 32699070574354 (mod 79164837199872), clock 43, endpoint 349972930118 + 847288609443 z. -/
def route409 : Chain :=
  ⟨⟨32699070574354, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32699070574354 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 3465362 (mod 8388608): B = 32703260684050 (mod 79164837199872), clock 43, endpoint 12963621341 + 31381059609 z. -/
def route410 : Chain :=
  ⟨⟨32703260684050, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32703260684050 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 3466456 (mod 8388608): B = 32713584963346 (mod 79164837199872), clock 43, endpoint 116709425102 + 282429536481 z. -/
def route411 : Chain :=
  ⟨⟨32713584963346, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32713584963346 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 3466545 (mod 8388608): B = 32714424872722 (mod 79164837199872), clock 43, endpoint 4322682281 + 10460353203 z. -/
def route412 : Chain :=
  ⟨⟨32714424872722, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32714424872722 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 3466817 (mod 8388608): B = 32716991786770 (mod 79164837199872), clock 43, endpoint 116721579332 + 282429536481 z. -/
def route413 : Chain :=
  ⟨⟨32716991786770, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32716991786770 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 3467137 (mod 8388608): B = 32720011685650 (mod 79164837199872), clock 43, endpoint 4323420488 + 10460353203 z. -/
def route414 : Chain :=
  ⟨⟨32720011685650, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32720011685650 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 3467164 (mod 8388608): B = 32720266489618 (mod 79164837199872), clock 43, endpoint 116733262205 + 282429536481 z. -/
def route415 : Chain :=
  ⟨⟨32720266489618, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32720266489618 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 3467175 (mod 8388608): B = 32720370298642 (mod 79164837199872), clock 43, endpoint 4323467873 + 10460353203 z. -/
def route416 : Chain :=
  ⟨⟨32720370298642, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32720370298642 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 3467454 (mod 8388608): B = 32723003272978 (mod 79164837199872), clock 43, endpoint 116743025990 + 282429536481 z. -/
def route417 : Chain :=
  ⟨⟨32723003272978, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32723003272978 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 3467625 (mod 8388608): B = 32724617031442 (mod 79164837199872), clock 43, endpoint 12972087029 + 31381059609 z. -/
def route418 : Chain :=
  ⟨⟨32724617031442, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32724617031442 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 3468001 (mod 8388608): B = 32728165412626 (mod 79164837199872), clock 43, endpoint 116761442510 + 282429536481 z. -/
def route419 : Chain :=
  ⟨⟨32728165412626, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32728165412626 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 3468011 (mod 8388608): B = 32728259784466 (mod 79164837199872), clock 43, endpoint 116761779191 + 282429536481 z. -/
def route420 : Chain :=
  ⟨⟨32728259784466, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32728259784466 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 3468402 (mod 8388608): B = 32731949723410 (mod 79164837199872), clock 43, endpoint 38924981156 + 94143178827 z. -/
def route421 : Chain :=
  ⟨⟨32731949723410, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32731949723410 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 3468680 (mod 8388608): B = 32734573260562 (mod 79164837199872), clock 43, endpoint 38928101078 + 94143178827 z. -/
def route422 : Chain :=
  ⟨⟨32734573260562, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32734573260562 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 3469261 (mod 8388608): B = 32740056264466 (mod 79164837199872), clock 43, endpoint 12978207164 + 31381059609 z. -/
def route423 : Chain :=
  ⟨⟨32740056264466, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32740056264466 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 3469272 (mod 8388608): B = 32740160073490 (mod 79164837199872), clock 43, endpoint 38934744941 + 94143178827 z. -/
def route424 : Chain :=
  ⟨⟨32740160073490, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32740160073490 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 3469309 (mod 8388608): B = 32740509249298 (mod 79164837199872), clock 43, endpoint 38935160183 + 94143178827 z. -/
def route425 : Chain :=
  ⟨⟨32740509249298, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32740509249298 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 3469438 (mod 8388608): B = 32741726646034 (mod 79164837199872), clock 43, endpoint 116809823747 + 282429536481 z. -/
def route426 : Chain :=
  ⟨⟨32741726646034, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32741726646034 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 3469567 (mod 8388608): B = 32742944042770 (mod 79164837199872), clock 43, endpoint 116814166949 + 282429536481 z. -/
def route427 : Chain :=
  ⟨⟨32742944042770, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32742944042770 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 3469792 (mod 8388608): B = 32745067409170 (mod 79164837199872), clock 43, endpoint 350465226896 + 847288609443 z. -/
def route428 : Chain :=
  ⟨⟨32745067409170, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32745067409170 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 3470159 (mod 8388608): B = 32748530855698 (mod 79164837199872), clock 43, endpoint 116834098538 + 282429536481 z. -/
def route429 : Chain :=
  ⟨⟨32748530855698, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32748530855698 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 3470646 (mod 8388608): B = 32753126764306 (mod 79164837199872), clock 43, endpoint 116850494963 + 282429536481 z. -/
def route430 : Chain :=
  ⟨⟨32753126764306, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32753126764306 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 3470680 (mod 8388608): B = 32753447628562 (mod 79164837199872), clock 43, endpoint 116851639682 + 282429536481 z. -/
def route431 : Chain :=
  ⟨⟨32753447628562, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32753447628562 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 3470827 (mod 8388608): B = 32754834894610 (mod 79164837199872), clock 43, endpoint 12984065435 + 31381059609 z. -/
def route432 : Chain :=
  ⟨⟨32754834894610, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32754834894610 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 3471283 (mod 8388608): B = 32759138250514 (mod 79164837199872), clock 43, endpoint 116871941621 + 282429536481 z. -/
def route433 : Chain :=
  ⟨⟨32759138250514, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32759138250514 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 3471318 (mod 8388608): B = 32759468551954 (mod 79164837199872), clock 43, endpoint 116873120009 + 282429536481 z. -/
def route434 : Chain :=
  ⟨⟨32759468551954, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32759468551954 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 3471330 (mod 8388608): B = 32759581798162 (mod 79164837199872), clock 43, endpoint 38957841344 + 94143178827 z. -/
def route435 : Chain :=
  ⟨⟨32759581798162, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32759581798162 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 3471593 (mod 8388608): B = 32762063777554 (mod 79164837199872), clock 43, endpoint 1442992331 + 3486784401 z. -/
def route436 : Chain :=
  ⟨⟨32762063777554, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32762063777554 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 3471760 (mod 8388608): B = 32763639787282 (mod 79164837199872), clock 43, endpoint 116888001365 + 282429536481 z. -/
def route437 : Chain :=
  ⟨⟨32763639787282, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32763639787282 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 3471817 (mod 8388608): B = 32764177706770 (mod 79164837199872), clock 43, endpoint 38963306819 + 94143178827 z. -/
def route438 : Chain :=
  ⟨⟨32764177706770, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32764177706770 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 3472606 (mod 8388608): B = 32771623644946 (mod 79164837199872), clock 43, endpoint 116916484682 + 282429536481 z. -/
def route439 : Chain :=
  ⟨⟨32771623644946, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32771623644946 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 3472617 (mod 8388608): B = 32771727453970 (mod 79164837199872), clock 43, endpoint 4330253891 + 10460353203 z. -/
def route440 : Chain :=
  ⟨⟨32771727453970, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32771727453970 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 3473171 (mod 8388608): B = 32776955653906 (mod 79164837199872), clock 43, endpoint 38978502410 + 94143178827 z. -/
def route441 : Chain :=
  ⟨⟨32776955653906, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32776955653906 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 3473430 (mod 8388608): B = 32779399884562 (mod 79164837199872), clock 43, endpoint 116944227299 + 282429536481 z. -/
def route442 : Chain :=
  ⟨⟨32779399884562, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32779399884562 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 3473654 (mod 8388608): B = 32781513813778 (mod 79164837199872), clock 43, endpoint 116951768981 + 282429536481 z. -/
def route443 : Chain :=
  ⟨⟨32781513813778, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32781513813778 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 3474039 (mod 8388608): B = 32785147129618 (mod 79164837199872), clock 43, endpoint 350894193743 + 847288609443 z. -/
def route444 : Chain :=
  ⟨⟨32785147129618, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32785147129618 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 3474451 (mod 8388608): B = 32789035249426 (mod 79164837199872), clock 43, endpoint 116978602556 + 282429536481 z. -/
def route445 : Chain :=
  ⟨⟨32789035249426, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32789035249426 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 3474529 (mod 8388608): B = 32789771349778 (mod 79164837199872), clock 43, endpoint 350943686039 + 847288609443 z. -/
def route446 : Chain :=
  ⟨⟨32789771349778, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32789771349778 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 3474619 (mod 8388608): B = 32790620696338 (mod 79164837199872), clock 43, endpoint 350952776453 + 847288609443 z. -/
def route447 : Chain :=
  ⟨⟨32790620696338, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32790620696338 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 3474767 (mod 8388608): B = 32792017399570 (mod 79164837199872), clock 43, endpoint 12998804636 + 31381059609 z. -/
def route448 : Chain :=
  ⟨⟨32792017399570, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32792017399570 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 3474864 (mod 8388608): B = 32792932806418 (mod 79164837199872), clock 43, endpoint 1052932567790 + 2541865828329 z. -/
def route449 : Chain :=
  ⟨⟨32792932806418, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32792932806418 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 3475293 (mod 8388608): B = 32796981358354 (mod 79164837199872), clock 43, endpoint 351020853605 + 847288609443 z. -/
def route450 : Chain :=
  ⟨⟨32796981358354, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32796981358354 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 3475468 (mod 8388608): B = 32798632865554 (mod 79164837199872), clock 43, endpoint 39004281047 + 94143178827 z. -/
def route451 : Chain :=
  ⟨⟨32798632865554, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32798632865554 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 3475588 (mod 8388608): B = 32799765327634 (mod 79164837199872), clock 43, endpoint 117016883327 + 282429536481 z. -/
def route452 : Chain :=
  ⟨⟨32799765327634, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32799765327634 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 3475789 (mod 8388608): B = 32801662201618 (mod 79164837199872), clock 43, endpoint 39007883549 + 94143178827 z. -/
def route453 : Chain :=
  ⟨⟨32801662201618, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32801662201618 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 3476212 (mod 8388608): B = 32805654130450 (mod 79164837199872), clock 43, endpoint 351113676896 + 847288609443 z. -/
def route454 : Chain :=
  ⟨⟨32805654130450, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32805654130450 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 3476467 (mod 8388608): B = 32808060612370 (mod 79164837199872), clock 43, endpoint 13005164189 + 31381059609 z. -/
def route455 : Chain :=
  ⟨⟨32808060612370, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32808060612370 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 3476470 (mod 8388608): B = 32808088923922 (mod 79164837199872), clock 43, endpoint 117046578701 + 282429536481 z. -/
def route456 : Chain :=
  ⟨⟨32808088923922, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32808088923922 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 3476537 (mod 8388608): B = 32808721215250 (mod 79164837199872), clock 43, endpoint 13005426053 + 31381059609 z. -/
def route457 : Chain :=
  ⟨⟨32808721215250, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32808721215250 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 3476772 (mod 8388608): B = 32810938953490 (mod 79164837199872), clock 43, endpoint 117056746505 + 282429536481 z. -/
def route458 : Chain :=
  ⟨⟨32810938953490, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32810938953490 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 3476807 (mod 8388608): B = 32811269254930 (mod 79164837199872), clock 43, endpoint 117057924893 + 282429536481 z. -/
def route459 : Chain :=
  ⟨⟨32811269254930, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32811269254930 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 3476843 (mod 8388608): B = 32811608993554 (mod 79164837199872), clock 43, endpoint 117059136950 + 282429536481 z. -/
def route460 : Chain :=
  ⟨⟨32811608993554, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32811608993554 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 3477469 (mod 8388608): B = 32817516670738 (mod 79164837199872), clock 43, endpoint 117080213258 + 282429536481 z. -/
def route461 : Chain :=
  ⟨⟨32817516670738, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32817516670738 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 3477627 (mod 8388608): B = 32819007745810 (mod 79164837199872), clock 43, endpoint 39028510946 + 94143178827 z. -/
def route462 : Chain :=
  ⟨⟨32819007745810, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32819007745810 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 3478153 (mod 8388608): B = 32823971704594 (mod 79164837199872), clock 43, endpoint 117103242323 + 282429536481 z. -/
def route463 : Chain :=
  ⟨⟨32823971704594, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32823971704594 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 3478251 (mod 8388608): B = 32824896548626 (mod 79164837199872), clock 43, endpoint 351319625426 + 847288609443 z. -/
def route464 : Chain :=
  ⟨⟨32824896548626, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32824896548626 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 3478281 (mod 8388608): B = 32825179664146 (mod 79164837199872), clock 43, endpoint 13011950207 + 31381059609 z. -/
def route465 : Chain :=
  ⟨⟨32825179664146, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32825179664146 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 3478514 (mod 8388608): B = 32827378528018 (mod 79164837199872), clock 43, endpoint 117115396553 + 282429536481 z. -/
def route466 : Chain :=
  ⟨⟨32827378528018, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32827378528018 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 3478625 (mod 8388608): B = 32828426055442 (mod 79164837199872), clock 43, endpoint 13013237081 + 31381059609 z. -/
def route467 : Chain :=
  ⟨⟨32828426055442, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32828426055442 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 3478695 (mod 8388608): B = 32829086658322 (mod 79164837199872), clock 43, endpoint 13013498945 + 31381059609 z. -/
def route468 : Chain :=
  ⟨⟨32829086658322, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32829086658322 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 3478759 (mod 8388608): B = 32829690638098 (mod 79164837199872), clock 43, endpoint 117123645269 + 282429536481 z. -/
def route469 : Chain :=
  ⟨⟨32829690638098, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32829690638098 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 3478872 (mod 8388608): B = 32830757039890 (mod 79164837199872), clock 43, endpoint 117127449776 + 282429536481 z. -/
def route470 : Chain :=
  ⟨⟨32830757039890, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32830757039890 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 3479392 (mod 8388608): B = 32835664375570 (mod 79164837199872), clock 43, endpoint 13016106362 + 31381059609 z. -/
def route471 : Chain :=
  ⟨⟨32835664375570, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32835664375570 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 3479964 (mod 8388608): B = 32841062444818 (mod 79164837199872), clock 43, endpoint 351492646430 + 847288609443 z. -/
def route472 : Chain :=
  ⟨⟨32841062444818, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32841062444818 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 3480116 (mod 8388608): B = 32842496896786 (mod 79164837199872), clock 43, endpoint 351507999140 + 847288609443 z. -/
def route473 : Chain :=
  ⟨⟨32842496896786, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32842496896786 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 3480567 (mod 8388608): B = 32846753066770 (mod 79164837199872), clock 43, endpoint 117184517417 + 282429536481 z. -/
def route474 : Chain :=
  ⟨⟨32846753066770, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32846753066770 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 3480687 (mod 8388608): B = 32847885528850 (mod 79164837199872), clock 43, endpoint 13020950846 + 31381059609 z. -/
def route475 : Chain :=
  ⟨⟨32847885528850, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32847885528850 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 3480887 (mod 8388608): B = 32849772965650 (mod 79164837199872), clock 43, endpoint 4340566343 + 10460353203 z. -/
def route476 : Chain :=
  ⟨⟨32849772965650, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32849772965650 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 3481198 (mod 8388608): B = 32852707929874 (mod 79164837199872), clock 43, endpoint 351617286197 + 847288609443 z. -/
def route477 : Chain :=
  ⟨⟨32852707929874, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32852707929874 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 3481228 (mod 8388608): B = 32852991045394 (mod 79164837199872), clock 43, endpoint 117206772113 + 282429536481 z. -/
def route478 : Chain :=
  ⟨⟨32852991045394, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32852991045394 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 3481298 (mod 8388608): B = 32853651648274 (mod 79164837199872), clock 43, endpoint 117209128889 + 282429536481 z. -/
def route479 : Chain :=
  ⟨⟨32853651648274, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32853651648274 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 3481385 (mod 8388608): B = 32854472683282 (mod 79164837199872), clock 43, endpoint 351636174074 + 847288609443 z. -/
def route480 : Chain :=
  ⟨⟨32854472683282, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32854472683282 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 3481526 (mod 8388608): B = 32855803326226 (mod 79164837199872), clock 43, endpoint 39072268415 + 94143178827 z. -/
def route481 : Chain :=
  ⟨⟨32855803326226, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32855803326226 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 3481796 (mod 8388608): B = 32858351365906 (mod 79164837199872), clock 43, endpoint 117225895664 + 282429536481 z. -/
def route482 : Chain :=
  ⟨⟨32858351365906, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32858351365906 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 3481892 (mod 8388608): B = 32859257335570 (mod 79164837199872), clock 43, endpoint 1055062150319 + 2541865828329 z. -/
def route483 : Chain :=
  ⟨⟨32859257335570, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32859257335570 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 3481943 (mod 8388608): B = 32859738631954 (mod 79164837199872), clock 43, endpoint 39076948298 + 94143178827 z. -/
def route484 : Chain :=
  ⟨⟨32859738631954, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32859738631954 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 3482273 (mod 8388608): B = 32862852902674 (mod 79164837199872), clock 43, endpoint 117241955408 + 282429536481 z. -/
def route485 : Chain :=
  ⟨⟨32862852902674, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32862852902674 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 3482574 (mod 8388608): B = 32865693495058 (mod 79164837199872), clock 43, endpoint 117252089543 + 282429536481 z. -/
def route486 : Chain :=
  ⟨⟨32865693495058, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32865693495058 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 3482910 (mod 8388608): B = 32868864388882 (mod 79164837199872), clock 43, endpoint 117263402066 + 282429536481 z. -/
def route487 : Chain :=
  ⟨⟨32868864388882, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32868864388882 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 3483024 (mod 8388608): B = 32869940227858 (mod 79164837199872), clock 43, endpoint 39089080082 + 94143178827 z. -/
def route488 : Chain :=
  ⟨⟨32869940227858, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32869940227858 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 3483293 (mod 8388608): B = 32872478830354 (mod 79164837199872), clock 43, endpoint 4343566556 + 10460353203 z. -/
def route489 : Chain :=
  ⟨⟨32872478830354, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32872478830354 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 3483600 (mod 8388608): B = 32875376045842 (mod 79164837199872), clock 43, endpoint 351859899422 + 847288609443 z. -/
def route490 : Chain :=
  ⟨⟨32875376045842, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32875376045842 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 3483788 (mod 8388608): B = 32877150236434 (mod 79164837199872), clock 43, endpoint 39097654256 + 94143178827 z. -/
def route491 : Chain :=
  ⟨⟨32877150236434, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32877150236434 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 3483858 (mod 8388608): B = 32877810839314 (mod 79164837199872), clock 43, endpoint 39098439848 + 94143178827 z. -/
def route492 : Chain :=
  ⟨⟨32877810839314, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32877810839314 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 3483863 (mod 8388608): B = 32877858025234 (mod 79164837199872), clock 43, endpoint 351886463651 + 847288609443 z. -/
def route493 : Chain :=
  ⟨⟨32877858025234, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32877858025234 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 3484090 (mod 8388608): B = 32880000266002 (mod 79164837199872), clock 43, endpoint 13033681175 + 31381059609 z. -/
def route494 : Chain :=
  ⟨⟨32880000266002, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32880000266002 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 3485182 (mod 8388608): B = 32890305670930 (mod 79164837199872), clock 43, endpoint 39113298758 + 94143178827 z. -/
def route495 : Chain :=
  ⟨⟨32890305670930, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32890305670930 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 3485684 (mod 8388608): B = 32895043137298 (mod 79164837199872), clock 43, endpoint 117356797721 + 282429536481 z. -/
def route496 : Chain :=
  ⟨⟨32895043137298, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32895043137298 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 3485730 (mod 8388608): B = 32895477247762 (mod 79164837199872), clock 43, endpoint 117358346459 + 282429536481 z. -/
def route497 : Chain :=
  ⟨⟨32895477247762, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32895477247762 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 3485820 (mod 8388608): B = 32896326594322 (mod 79164837199872), clock 43, endpoint 352084129796 + 847288609443 z. -/
def route498 : Chain :=
  ⟨⟨32896326594322, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32896326594322 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 3486111 (mod 8388608): B = 32899072814866 (mod 79164837199872), clock 43, endpoint 117371174060 + 282429536481 z. -/
def route499 : Chain :=
  ⟨⟨32899072814866, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32899072814866 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 3486493 (mod 8388608): B = 32902677819154 (mod 79164837199872), clock 43, endpoint 13042670591 + 31381059609 z. -/
def route500 : Chain :=
  ⟨⟨32902677819154, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32902677819154 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 3487050 (mod 8388608): B = 32907934330642 (mod 79164837199872), clock 43, endpoint 13044754280 + 31381059609 z. -/
def route501 : Chain :=
  ⟨⟨32907934330642, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32907934330642 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 3487342 (mod 8388608): B = 32910689988370 (mod 79164837199872), clock 43, endpoint 1056713576726 + 2541865828329 z. -/
def route502 : Chain :=
  ⟨⟨32910689988370, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32910689988370 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 3487447 (mod 8388608): B = 32911680892690 (mod 79164837199872), clock 43, endpoint 117416154800 + 282429536481 z. -/
def route503 : Chain :=
  ⟨⟨32911680892690, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32911680892690 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 3487583 (mod 8388608): B = 32912964349714 (mod 79164837199872), clock 43, endpoint 39140244560 + 94143178827 z. -/
def route504 : Chain :=
  ⟨⟨32912964349714, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32912964349714 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 3487652 (mod 8388608): B = 32913615515410 (mod 79164837199872), clock 43, endpoint 39141018929 + 94143178827 z. -/
def route505 : Chain :=
  ⟨⟨32913615515410, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32913615515410 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 3488234 (mod 8388608): B = 32919107956498 (mod 79164837199872), clock 43, endpoint 13049183522 + 31381059609 z. -/
def route506 : Chain :=
  ⟨⟨32919107956498, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32919107956498 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 3488861 (mod 8388608): B = 32925025070866 (mod 79164837199872), clock 43, endpoint 13051529075 + 31381059609 z. -/
def route507 : Chain :=
  ⟨⟨32925025070866, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32925025070866 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 3489138 (mod 8388608): B = 32927639170834 (mod 79164837199872), clock 43, endpoint 13052565308 + 31381059609 z. -/
def route508 : Chain :=
  ⟨⟨32927639170834, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32927639170834 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 3489811 (mod 8388608): B = 32933990395666 (mod 79164837199872), clock 43, endpoint 39165248828 + 94143178827 z. -/
def route509 : Chain :=
  ⟨⟨32933990395666, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32933990395666 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 3490427 (mod 8388608): B = 32939803701010 (mod 79164837199872), clock 43, endpoint 352549458326 + 847288609443 z. -/
def route510 : Chain :=
  ⟨⟨32939803701010, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32939803701010 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 3490602 (mod 8388608): B = 32941455208210 (mod 79164837199872), clock 43, endpoint 13058042006 + 31381059609 z. -/
def route511 : Chain :=
  ⟨⟨32941455208210, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32941455208210 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 3490962 (mod 8388608): B = 32944852594450 (mod 79164837199872), clock 43, endpoint 39178166204 + 94143178827 z. -/
def route512 : Chain :=
  ⟨⟨32944852594450, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32944852594450 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 3491168 (mod 8388608): B = 32946796654354 (mod 79164837199872), clock 43, endpoint 39180478088 + 94143178827 z. -/
def route513 : Chain :=
  ⟨⟨32946796654354, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32946796654354 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 3491219 (mod 8388608): B = 32947277950738 (mod 79164837199872), clock 43, endpoint 117543151343 + 282429536481 z. -/
def route514 : Chain :=
  ⟨⟨32947277950738, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32947277950738 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 3491600 (mod 8388608): B = 32950873517842 (mod 79164837199872), clock 43, endpoint 352667936807 + 847288609443 z. -/
def route515 : Chain :=
  ⟨⟨32950873517842, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32950873517842 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 3491930 (mod 8388608): B = 32953987788562 (mod 79164837199872), clock 43, endpoint 117567089450 + 282429536481 z. -/
def route516 : Chain :=
  ⟨⟨32953987788562, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32953987788562 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 3492129 (mod 8388608): B = 32955865788178 (mod 79164837199872), clock 43, endpoint 352721368280 + 847288609443 z. -/
def route517 : Chain :=
  ⟨⟨32955865788178, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32955865788178 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 3492264 (mod 8388608): B = 32957139808018 (mod 79164837199872), clock 43, endpoint 352735003910 + 847288609443 z. -/
def route518 : Chain :=
  ⟨⟨32957139808018, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32957139808018 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 3492385 (mod 8388608): B = 32958281707282 (mod 79164837199872), clock 43, endpoint 352747225478 + 847288609443 z. -/
def route519 : Chain :=
  ⟨⟨32958281707282, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32958281707282 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 3492433 (mod 8388608): B = 32958734692114 (mod 79164837199872), clock 43, endpoint 39194674856 + 94143178827 z. -/
def route520 : Chain :=
  ⟨⟨32958734692114, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32958734692114 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 3492458 (mod 8388608): B = 32958970621714 (mod 79164837199872), clock 43, endpoint 39194955425 + 94143178827 z. -/
def route521 : Chain :=
  ⟨⟨32958970621714, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32958970621714 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 3492715 (mod 8388608): B = 32961395978002 (mod 79164837199872), clock 43, endpoint 1058341671056 + 2541865828329 z. -/
def route522 : Chain :=
  ⟨⟨32961395978002, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32961395978002 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 3492843 (mod 8388608): B = 32962603937554 (mod 79164837199872), clock 43, endpoint 39199276181 + 94143178827 z. -/
def route523 : Chain :=
  ⟨⟨32962603937554, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32962603937554 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 3492877 (mod 8388608): B = 32962924801810 (mod 79164837199872), clock 43, endpoint 39199657754 + 94143178827 z. -/
def route524 : Chain :=
  ⟨⟨32962924801810, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32962924801810 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 3493053 (mod 8388608): B = 32964585746194 (mod 79164837199872), clock 43, endpoint 39201632957 + 94143178827 z. -/
def route525 : Chain :=
  ⟨⟨32964585746194, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32964585746194 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 3493574 (mod 8388608): B = 32969502519058 (mod 79164837199872), clock 43, endpoint 117622440011 + 282429536481 z. -/
def route526 : Chain :=
  ⟨⟨32969502519058, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32969502519058 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 3493618 (mod 8388608): B = 32969917755154 (mod 79164837199872), clock 43, endpoint 352871764238 + 847288609443 z. -/
def route527 : Chain :=
  ⟨⟨32969917755154, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32969917755154 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 3493632 (mod 8388608): B = 32970049875730 (mod 79164837199872), clock 43, endpoint 117624392768 + 282429536481 z. -/
def route528 : Chain :=
  ⟨⟨32970049875730, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32970049875730 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 3493673 (mod 8388608): B = 32970436800274 (mod 79164837199872), clock 43, endpoint 352877319497 + 847288609443 z. -/
def route529 : Chain :=
  ⟨⟨32970436800274, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32970436800274 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 3493974 (mod 8388608): B = 32973277392658 (mod 79164837199872), clock 43, endpoint 352907721902 + 847288609443 z. -/
def route530 : Chain :=
  ⟨⟨32973277392658, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32973277392658 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 3494076 (mod 8388608): B = 32974239985426 (mod 79164837199872), clock 43, endpoint 1058754073133 + 2541865828329 z. -/
def route531 : Chain :=
  ⟨⟨32974239985426, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32974239985426 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 3494224 (mod 8388608): B = 32975636688658 (mod 79164837199872), clock 43, endpoint 117644324357 + 282429536481 z. -/
def route532 : Chain :=
  ⟨⟨32975636688658, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32975636688658 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 3494232 (mod 8388608): B = 32975712186130 (mod 79164837199872), clock 43, endpoint 39214864568 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨32975712186130, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32975712186130 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 3494561 (mod 8388608): B = 32978817019666 (mod 79164837199872), clock 43, endpoint 117655670549 + 282429536481 z. -/
def route534 : Chain :=
  ⟨⟨32978817019666, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32978817019666 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 3494584 (mod 8388608): B = 32979034074898 (mod 79164837199872), clock 43, endpoint 117656444918 + 282429536481 z. -/
def route535 : Chain :=
  ⟨⟨32979034074898, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32979034074898 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 3494746 (mod 8388608): B = 32980562898706 (mod 79164837199872), clock 43, endpoint 117661899170 + 282429536481 z. -/
def route536 : Chain :=
  ⟨⟨32980562898706, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32980562898706 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 3494813 (mod 8388608): B = 32981195190034 (mod 79164837199872), clock 43, endpoint 13073794994 + 31381059609 z. -/
def route537 : Chain :=
  ⟨⟨32981195190034, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32981195190034 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 3494844 (mod 8388608): B = 32981487742738 (mod 79164837199872), clock 43, endpoint 352995595967 + 847288609443 z. -/
def route538 : Chain :=
  ⟨⟨32981487742738, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32981487742738 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 3495335 (mod 8388608): B = 32986121400082 (mod 79164837199872), clock 43, endpoint 13075747751 + 31381059609 z. -/
def route539 : Chain :=
  ⟨⟨32986121400082, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32986121400082 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 3495439 (mod 8388608): B = 32987102867218 (mod 79164837199872), clock 43, endpoint 4358712269 + 10460353203 z. -/
def route540 : Chain :=
  ⟨⟨32987102867218, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32987102867218 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 3495459 (mod 8388608): B = 32987291610898 (mod 79164837199872), clock 43, endpoint 353057713841 + 847288609443 z. -/
def route541 : Chain :=
  ⟨⟨32987291610898, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32987291610898 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 3496243 (mod 8388608): B = 32994690363154 (mod 79164837199872), clock 43, endpoint 117712300502 + 282429536481 z. -/
def route542 : Chain :=
  ⟨⟨32994690363154, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32994690363154 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 3496974 (mod 8388608): B = 33001588944658 (mod 79164837199872), clock 43, endpoint 117736911974 + 282429536481 z. -/
def route543 : Chain :=
  ⟨⟨33001588944658, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33001588944658 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 3497188 (mod 8388608): B = 33003608502034 (mod 79164837199872), clock 43, endpoint 3179091158291 + 7625597484987 z. -/
def route544 : Chain :=
  ⟨⟨33003608502034, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33003608502034 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 3497245 (mod 8388608): B = 33004146421522 (mod 79164837199872), clock 43, endpoint 117746036066 + 282429536481 z. -/
def route545 : Chain :=
  ⟨⟨33004146421522, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33004146421522 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 3498050 (mod 8388608): B = 33011743354642 (mod 79164837199872), clock 43, endpoint 13085904332 + 31381059609 z. -/
def route546 : Chain :=
  ⟨⟨33011743354642, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33011743354642 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 3498399 (mod 8388608): B = 33015036931858 (mod 79164837199872), clock 43, endpoint 4362403304 + 10460353203 z. -/
def route547 : Chain :=
  ⟨⟨33015036931858, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33015036931858 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 3498410 (mod 8388608): B = 33015140740882 (mod 79164837199872), clock 43, endpoint 353355778640 + 847288609443 z. -/
def route548 : Chain :=
  ⟨⟨33015140740882, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33015140740882 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 3498537 (mod 8388608): B = 33016339263250 (mod 79164837199872), clock 43, endpoint 13087726157 + 31381059609 z. -/
def route549 : Chain :=
  ⟨⟨33016339263250, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33016339263250 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 3498614 (mod 8388608): B = 33017065926418 (mod 79164837199872), clock 43, endpoint 117792127862 + 282429536481 z. -/
def route550 : Chain :=
  ⟨⟨33017065926418, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33017065926418 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 3498832 (mod 8388608): B = 33019123232530 (mod 79164837199872), clock 43, endpoint 353398402604 + 847288609443 z. -/
def route551 : Chain :=
  ⟨⟨33019123232530, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33019123232530 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 3498957 (mod 8388608): B = 33020302880530 (mod 79164837199872), clock 43, endpoint 13089297341 + 31381059609 z. -/
def route552 : Chain :=
  ⟨⟨33020302880530, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33020302880530 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 3499088 (mod 8388608): B = 33021539151634 (mod 79164837199872), clock 43, endpoint 117808086602 + 282429536481 z. -/
def route553 : Chain :=
  ⟨⟨33021539151634, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33021539151634 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 3499486 (mod 8388608): B = 33025295150866 (mod 79164837199872), clock 43, endpoint 353464459661 + 847288609443 z. -/
def route554 : Chain :=
  ⟨⟨33025295150866, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33025295150866 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 3499539 (mod 8388608): B = 33025795321618 (mod 79164837199872), clock 43, endpoint 117823270970 + 282429536481 z. -/
def route555 : Chain :=
  ⟨⟨33025795321618, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33025795321618 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 3500983 (mod 8388608): B = 33039422615314 (mod 79164837199872), clock 43, endpoint 353615663657 + 847288609443 z. -/
def route556 : Chain :=
  ⟨⟨33039422615314, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33039422615314 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 3501010 (mod 8388608): B = 33039677419282 (mod 79164837199872), clock 43, endpoint 13096977437 + 31381059609 z. -/
def route557 : Chain :=
  ⟨⟨33039677419282, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33039677419282 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 3501767 (mod 8388608): B = 33046821367570 (mod 79164837199872), clock 43, endpoint 117898283774 + 282429536481 z. -/
def route558 : Chain :=
  ⟨⟨33046821367570, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33046821367570 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 3501778 (mod 8388608): B = 33046925176594 (mod 79164837199872), clock 43, endpoint 117898654124 + 282429536481 z. -/
def route559 : Chain :=
  ⟨⟨33046925176594, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33046925176594 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 3502046 (mod 8388608): B = 33049454341906 (mod 79164837199872), clock 43, endpoint 353723031623 + 847288609443 z. -/
def route560 : Chain :=
  ⟨⟨33049454341906, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33049454341906 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 3502077 (mod 8388608): B = 33049746894610 (mod 79164837199872), clock 43, endpoint 39302906975 + 94143178827 z. -/
def route561 : Chain :=
  ⟨⟨33049746894610, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33049746894610 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 3502543 (mod 8388608): B = 33054144622354 (mod 79164837199872), clock 43, endpoint 4367570753 + 10460353203 z. -/
def route562 : Chain :=
  ⟨⟨33054144622354, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33054144622354 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 3503273 (mod 8388608): B = 33061033766674 (mod 79164837199872), clock 43, endpoint 13105443125 + 31381059609 z. -/
def route563 : Chain :=
  ⟨⟨33061033766674, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33061033766674 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 3503418 (mod 8388608): B = 33062402158354 (mod 79164837199872), clock 43, endpoint 117953870012 + 282429536481 z. -/
def route564 : Chain :=
  ⟨⟨33062402158354, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33062402158354 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 3503585 (mod 8388608): B = 33063978168082 (mod 79164837199872), clock 43, endpoint 13106610290 + 31381059609 z. -/
def route565 : Chain :=
  ⟨⟨33063978168082, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33063978168082 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 3503742 (mod 8388608): B = 33065459805970 (mod 79164837199872), clock 43, endpoint 1061683006646 + 2541865828329 z. -/
def route566 : Chain :=
  ⟨⟨33065459805970, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33065459805970 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 3504087 (mod 8388608): B = 33068715634450 (mod 79164837199872), clock 43, endpoint 117976394054 + 282429536481 z. -/
def route567 : Chain :=
  ⟨⟨33068715634450, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33068715634450 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 3504225 (mod 8388608): B = 33070017965842 (mod 79164837199872), clock 43, endpoint 39327013424 + 94143178827 z. -/
def route568 : Chain :=
  ⟨⟨33070017965842, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33070017965842 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 3504946 (mod 8388608): B = 33076822175506 (mod 79164837199872), clock 43, endpoint 118005315059 + 282429536481 z. -/
def route569 : Chain :=
  ⟨⟨33076822175506, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33076822175506 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 3505212 (mod 8388608): B = 33079332466450 (mod 79164837199872), clock 43, endpoint 1062128437256 + 2541865828329 z. -/
def route570 : Chain :=
  ⟨⟨33079332466450, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33079332466450 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 3505686 (mod 8388608): B = 33083805691666 (mod 79164837199872), clock 43, endpoint 39343409849 + 94143178827 z. -/
def route571 : Chain :=
  ⟨⟨33083805691666, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33083805691666 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 3505824 (mod 8388608): B = 33085108023058 (mod 79164837199872), clock 43, endpoint 39344958587 + 94143178827 z. -/
def route572 : Chain :=
  ⟨⟨33085108023058, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33085108023058 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 3505931 (mod 8388608): B = 33086117801746 (mod 79164837199872), clock 43, endpoint 39346159421 + 94143178827 z. -/
def route573 : Chain :=
  ⟨⟨33086117801746, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33086117801746 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 3506103 (mod 8388608): B = 33087740997394 (mod 79164837199872), clock 43, endpoint 39348089732 + 94143178827 z. -/
def route574 : Chain :=
  ⟨⟨33087740997394, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33087740997394 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 3506106 (mod 8388608): B = 33087769308946 (mod 79164837199872), clock 43, endpoint 39348123401 + 94143178827 z. -/
def route575 : Chain :=
  ⟨⟨33087769308946, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33087769308946 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 3506305 (mod 8388608): B = 33089647308562 (mod 79164837199872), clock 43, endpoint 4372261859 + 10460353203 z. -/
def route576 : Chain :=
  ⟨⟨33089647308562, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33089647308562 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 3507279 (mod 8388608): B = 33098839125778 (mod 79164837199872), clock 43, endpoint 118083863027 + 282429536481 z. -/
def route577 : Chain :=
  ⟨⟨33098839125778, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33098839125778 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 3507337 (mod 8388608): B = 33099386482450 (mod 79164837199872), clock 43, endpoint 118085815784 + 282429536481 z. -/
def route578 : Chain :=
  ⟨⟨33099386482450, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33099386482450 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 3507440 (mod 8388608): B = 33100358512402 (mod 79164837199872), clock 43, endpoint 1062803552492 + 2541865828329 z. -/
def route579 : Chain :=
  ⟨⟨33100358512402, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33100358512402 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 3507662 (mod 8388608): B = 33102453567250 (mod 79164837199872), clock 43, endpoint 13121861996 + 31381059609 z. -/
def route580 : Chain :=
  ⟨⟨33102453567250, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33102453567250 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 3507806 (mod 8388608): B = 33103812521746 (mod 79164837199872), clock 43, endpoint 354304818542 + 847288609443 z. -/
def route581 : Chain :=
  ⟨⟨33103812521746, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33103812521746 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 3507847 (mod 8388608): B = 33104199446290 (mod 79164837199872), clock 43, endpoint 118102986578 + 282429536481 z. -/
def route582 : Chain :=
  ⟨⟨33104199446290, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33104199446290 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 3508200 (mod 8388608): B = 33107530772242 (mod 79164837199872), clock 43, endpoint 354344614382 + 847288609443 z. -/
def route583 : Chain :=
  ⟨⟨33107530772242, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33107530772242 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 3509063 (mod 8388608): B = 33115675062034 (mod 79164837199872), clock 43, endpoint 39381309047 + 94143178827 z. -/
def route584 : Chain :=
  ⟨⟨33115675062034, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33115675062034 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 3509553 (mod 8388608): B = 33120299282194 (mod 79164837199872), clock 43, endpoint 39386808191 + 94143178827 z. -/
def route585 : Chain :=
  ⟨⟨33120299282194, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33120299282194 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 3509582 (mod 8388608): B = 33120572960530 (mod 79164837199872), clock 43, endpoint 354484202843 + 847288609443 z. -/
def route586 : Chain :=
  ⟨⟨33120572960530, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33120572960530 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 3509609 (mod 8388608): B = 33120827764498 (mod 79164837199872), clock 43, endpoint 4376381852 + 10460353203 z. -/
def route587 : Chain :=
  ⟨⟨33120827764498, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33120827764498 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 3509649 (mod 8388608): B = 33121205251858 (mod 79164837199872), clock 43, endpoint 118163656718 + 282429536481 z. -/
def route588 : Chain :=
  ⟨⟨33121205251858, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33121205251858 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 3510017 (mod 8388608): B = 33124678135570 (mod 79164837199872), clock 43, endpoint 118176046625 + 282429536481 z. -/
def route589 : Chain :=
  ⟨⟨33124678135570, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33124678135570 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 3510272 (mod 8388608): B = 33127084617490 (mod 79164837199872), clock 43, endpoint 118184632022 + 282429536481 z. -/
def route590 : Chain :=
  ⟨⟨33127084617490, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33127084617490 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 3510366 (mod 8388608): B = 33127971712786 (mod 79164837199872), clock 43, endpoint 354563390504 + 847288609443 z. -/
def route591 : Chain :=
  ⟨⟨33127971712786, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33127971712786 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 3510430 (mod 8388608): B = 33128575692562 (mod 79164837199872), clock 43, endpoint 1063709564408 + 2541865828329 z. -/
def route592 : Chain :=
  ⟨⟨33128575692562, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33128575692562 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 3510651 (mod 8388608): B = 33130661310226 (mod 79164837199872), clock 43, endpoint 13133043587 + 31381059609 z. -/
def route593 : Chain :=
  ⟨⟨33130661310226, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33130661310226 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 3511038 (mod 8388608): B = 33134313500434 (mod 79164837199872), clock 43, endpoint 118210421882 + 282429536481 z. -/
def route594 : Chain :=
  ⟨⟨33134313500434, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33134313500434 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 3511310 (mod 8388608): B = 33136880414482 (mod 79164837199872), clock 43, endpoint 354658738916 + 847288609443 z. -/
def route595 : Chain :=
  ⟨⟨33136880414482, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33136880414482 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 3511536 (mod 8388608): B = 33139013218066 (mod 79164837199872), clock 43, endpoint 1064044697915 + 2541865828329 z. -/
def route596 : Chain :=
  ⟨⟨33139013218066, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33139013218066 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 3511743 (mod 8388608): B = 33140966715154 (mod 79164837199872), clock 43, endpoint 39411385994 + 94143178827 z. -/
def route597 : Chain :=
  ⟨⟨33140966715154, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33140966715154 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 3511778 (mod 8388608): B = 33141297016594 (mod 79164837199872), clock 43, endpoint 39411778790 + 94143178827 z. -/
def route598 : Chain :=
  ⟨⟨33141297016594, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33141297016594 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 3511905 (mod 8388608): B = 33142495538962 (mod 79164837199872), clock 43, endpoint 13137734693 + 31381059609 z. -/
def route599 : Chain :=
  ⟨⟨33142495538962, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33142495538962 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 3511911 (mod 8388608): B = 33142552162066 (mod 79164837199872), clock 43, endpoint 13137757139 + 31381059609 z. -/
def route600 : Chain :=
  ⟨⟨33142552162066, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33142552162066 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 3512211 (mod 8388608): B = 33145383317266 (mod 79164837199872), clock 43, endpoint 118249914710 + 282429536481 z. -/
def route601 : Chain :=
  ⟨⟨33145383317266, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33145383317266 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 3513993 (mod 8388608): B = 33162200379154 (mod 79164837199872), clock 43, endpoint 13145545721 + 31381059609 z. -/
def route602 : Chain :=
  ⟨⟨33162200379154, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33162200379154 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 3514003 (mod 8388608): B = 33162294750994 (mod 79164837199872), clock 43, endpoint 354930744503 + 847288609443 z. -/
def route603 : Chain :=
  ⟨⟨33162294750994, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33162294750994 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 3514403 (mod 8388608): B = 33166069624594 (mod 79164837199872), clock 43, endpoint 118323715457 + 282429536481 z. -/
def route604 : Chain :=
  ⟨⟨33166069624594, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33166069624594 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 3514945 (mod 8388608): B = 33171184578322 (mod 79164837199872), clock 43, endpoint 39447321212 + 94143178827 z. -/
def route605 : Chain :=
  ⟨⟨33171184578322, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33171184578322 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 3515293 (mod 8388608): B = 33174468718354 (mod 79164837199872), clock 43, endpoint 39451226726 + 94143178827 z. -/
def route606 : Chain :=
  ⟨⟨33174468718354, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33174468718354 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 3515594 (mod 8388608): B = 33177309310738 (mod 79164837199872), clock 43, endpoint 13151534924 + 31381059609 z. -/
def route607 : Chain :=
  ⟨⟨33177309310738, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33177309310738 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 3515693 (mod 8388608): B = 33178243591954 (mod 79164837199872), clock 43, endpoint 118367147468 + 282429536481 z. -/
def route608 : Chain :=
  ⟨⟨33178243591954, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33178243591954 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 3515722 (mod 8388608): B = 33178517270290 (mod 79164837199872), clock 43, endpoint 39456041282 + 94143178827 z. -/
def route609 : Chain :=
  ⟨⟨33178517270290, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33178517270290 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 3515978 (mod 8388608): B = 33180933189394 (mod 79164837199872), clock 43, endpoint 4384323812 + 10460353203 z. -/
def route610 : Chain :=
  ⟨⟨33180933189394, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33180933189394 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 3516404 (mod 8388608): B = 33184953429778 (mod 79164837199872), clock 43, endpoint 355173256721 + 847288609443 z. -/
def route611 : Chain :=
  ⟨⟨33184953429778, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33184953429778 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 3516495 (mod 8388608): B = 33185812213522 (mod 79164837199872), clock 43, endpoint 118394149385 + 282429536481 z. -/
def route612 : Chain :=
  ⟨⟨33185812213522, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33185812213522 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 3516890 (mod 8388608): B = 33189539901202 (mod 79164837199872), clock 43, endpoint 118407448331 + 282429536481 z. -/
def route613 : Chain :=
  ⟨⟨33189539901202, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33189539901202 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 3517060 (mod 8388608): B = 33191144222482 (mod 79164837199872), clock 43, endpoint 118413171929 + 282429536481 z. -/
def route614 : Chain :=
  ⟨⟨33191144222482, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33191144222482 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 3517571 (mod 8388608): B = 33195966623506 (mod 79164837199872), clock 43, endpoint 118430376392 + 282429536481 z. -/
def route615 : Chain :=
  ⟨⟨33195966623506, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33195966623506 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 3517803 (mod 8388608): B = 33198156050194 (mod 79164837199872), clock 43, endpoint 39479395808 + 94143178827 z. -/
def route616 : Chain :=
  ⟨⟨33198156050194, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33198156050194 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 3517885 (mod 8388608): B = 33198929899282 (mod 79164837199872), clock 43, endpoint 118440948215 + 282429536481 z. -/
def route617 : Chain :=
  ⟨⟨33198929899282, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33198929899282 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 3518414 (mod 8388608): B = 33203922169618 (mod 79164837199872), clock 43, endpoint 13162084301 + 31381059609 z. -/
def route618 : Chain :=
  ⟨⟨33203922169618, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33203922169618 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 3518580 (mod 8388608): B = 33205488742162 (mod 79164837199872), clock 43, endpoint 118464347630 + 282429536481 z. -/
def route619 : Chain :=
  ⟨⟨33205488742162, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33205488742162 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 3518660 (mod 8388608): B = 33206243716882 (mod 79164837199872), clock 43, endpoint 355401123263 + 847288609443 z. -/
def route620 : Chain :=
  ⟨⟨33206243716882, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33206243716882 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 3518702 (mod 8388608): B = 33206640078610 (mod 79164837199872), clock 43, endpoint 355405365461 + 847288609443 z. -/
def route621 : Chain :=
  ⟨⟨33206640078610, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33206640078610 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 3518739 (mod 8388608): B = 33206989254418 (mod 79164837199872), clock 43, endpoint 39489900293 + 94143178827 z. -/
def route622 : Chain :=
  ⟨⟨33206989254418, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33206989254418 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 3519035 (mod 8388608): B = 33209782660882 (mod 79164837199872), clock 43, endpoint 118479666674 + 282429536481 z. -/
def route623 : Chain :=
  ⟨⟨33209782660882, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33209782660882 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 3519538 (mod 8388608): B = 33214529564434 (mod 79164837199872), clock 43, endpoint 355489805369 + 847288609443 z. -/
def route624 : Chain :=
  ⟨⟨33214529564434, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33214529564434 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 3519774 (mod 8388608): B = 33216756739858 (mod 79164837199872), clock 43, endpoint 355513642469 + 847288609443 z. -/
def route625 : Chain :=
  ⟨⟨33216756739858, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33216756739858 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 3520063 (mod 8388608): B = 33219484086034 (mod 79164837199872), clock 43, endpoint 39504759203 + 94143178827 z. -/
def route626 : Chain :=
  ⟨⟨33219484086034, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33219484086034 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 3520079 (mod 8388608): B = 33219635080978 (mod 79164837199872), clock 43, endpoint 118514816300 + 282429536481 z. -/
def route627 : Chain :=
  ⟨⟨33219635080978, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33219635080978 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 3520630 (mod 8388608): B = 33224834969362 (mod 79164837199872), clock 43, endpoint 39511122497 + 94143178827 z. -/
def route628 : Chain :=
  ⟨⟨33224834969362, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33224834969362 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 3520957 (mod 8388608): B = 33227920928530 (mod 79164837199872), clock 43, endpoint 13171597445 + 31381059609 z. -/
def route629 : Chain :=
  ⟨⟨33227920928530, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33227920928530 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 3521142 (mod 8388608): B = 33229666807570 (mod 79164837199872), clock 43, endpoint 39516868541 + 94143178827 z. -/
def route630 : Chain :=
  ⟨⟨33229666807570, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33229666807570 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 3521279 (mod 8388608): B = 33230959701778 (mod 79164837199872), clock 43, endpoint 355665654506 + 847288609443 z. -/
def route631 : Chain :=
  ⟨⟨33230959701778, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33230959701778 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 3521734 (mod 8388608): B = 33235253620498 (mod 79164837199872), clock 43, endpoint 39523512404 + 94143178827 z. -/
def route632 : Chain :=
  ⟨⟨33235253620498, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33235253620498 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 3521737 (mod 8388608): B = 33235281932050 (mod 79164837199872), clock 43, endpoint 39523546073 + 94143178827 z. -/
def route633 : Chain :=
  ⟨⟨33235281932050, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33235281932050 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 3521775 (mod 8388608): B = 33235640545042 (mod 79164837199872), clock 43, endpoint 39523972538 + 94143178827 z. -/
def route634 : Chain :=
  ⟨⟨33235640545042, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33235640545042 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 3522051 (mod 8388608): B = 33238245207826 (mod 79164837199872), clock 43, endpoint 355743630110 + 847288609443 z. -/
def route635 : Chain :=
  ⟨⟨33238245207826, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33238245207826 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 3522062 (mod 8388608): B = 33238349016850 (mod 79164837199872), clock 43, endpoint 118581580388 + 282429536481 z. -/
def route636 : Chain :=
  ⟨⟨33238349016850, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33238349016850 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 3522081 (mod 8388608): B = 33238528323346 (mod 79164837199872), clock 43, endpoint 39527406695 + 94143178827 z. -/
def route637 : Chain :=
  ⟨⟨33238528323346, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33238528323346 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 3522363 (mod 8388608): B = 33241189609234 (mod 79164837199872), clock 43, endpoint 118591714523 + 282429536481 z. -/
def route638 : Chain :=
  ⟨⟨33241189609234, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33241189609234 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 3522418 (mod 8388608): B = 33241708654354 (mod 79164837199872), clock 43, endpoint 13177062920 + 31381059609 z. -/
def route639 : Chain :=
  ⟨⟨33241708654354, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33241708654354 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 3522548 (mod 8388608): B = 33242935488274 (mod 79164837199872), clock 43, endpoint 1067381488298 + 2541865828329 z. -/
def route640 : Chain :=
  ⟨⟨33242935488274, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33242935488274 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 3522595 (mod 8388608): B = 33243379035922 (mod 79164837199872), clock 43, endpoint 118599525551 + 282429536481 z. -/
def route641 : Chain :=
  ⟨⟨33243379035922, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33243379035922 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 3522724 (mod 8388608): B = 33244596432658 (mod 79164837199872), clock 43, endpoint 118603868753 + 282429536481 z. -/
def route642 : Chain :=
  ⟨⟨33244596432658, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33244596432658 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 3522758 (mod 8388608): B = 33244917296914 (mod 79164837199872), clock 43, endpoint 118605013472 + 282429536481 z. -/
def route643 : Chain :=
  ⟨⟨33244917296914, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33244917296914 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 3522951 (mod 8388608): B = 33246738673426 (mod 79164837199872), clock 43, endpoint 39537170480 + 94143178827 z. -/
def route644 : Chain :=
  ⟨⟨33246738673426, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33246738673426 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 3523315 (mod 8388608): B = 33250173808402 (mod 79164837199872), clock 43, endpoint 118623766673 + 282429536481 z. -/
def route645 : Chain :=
  ⟨⟨33250173808402, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33250173808402 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 3523984 (mod 8388608): B = 33256487284498 (mod 79164837199872), clock 43, endpoint 13182921191 + 31381059609 z. -/
def route646 : Chain :=
  ⟨⟨33256487284498, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33256487284498 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 3524016 (mod 8388608): B = 33256789274386 (mod 79164837199872), clock 43, endpoint 355942104293 + 847288609443 z. -/
def route647 : Chain :=
  ⟨⟨33256789274386, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33256789274386 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 3524100 (mod 8388608): B = 33257581997842 (mod 79164837199872), clock 43, endpoint 39550065410 + 94143178827 z. -/
def route648 : Chain :=
  ⟨⟨33257581997842, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33257581997842 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 3524724 (mod 8388608): B = 33263470800658 (mod 79164837199872), clock 43, endpoint 356013615602 + 847288609443 z. -/
def route649 : Chain :=
  ⟨⟨33263470800658, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33263470800658 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 3524797 (mod 8388608): B = 33264159715090 (mod 79164837199872), clock 43, endpoint 39557887661 + 94143178827 z. -/
def route650 : Chain :=
  ⟨⟨33264159715090, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33264159715090 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 3525026 (mod 8388608): B = 33266320830226 (mod 79164837199872), clock 43, endpoint 356044119014 + 847288609443 z. -/
def route651 : Chain :=
  ⟨⟨33266320830226, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33266320830226 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 3525246 (mod 8388608): B = 33268397010706 (mod 79164837199872), clock 43, endpoint 356066340041 + 847288609443 z. -/
def route652 : Chain :=
  ⟨⟨33268397010706, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33268397010706 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 3525378 (mod 8388608): B = 33269642718994 (mod 79164837199872), clock 43, endpoint 13188136025 + 31381059609 z. -/
def route653 : Chain :=
  ⟨⟨33269642718994, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33269642718994 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 3525727 (mod 8388608): B = 33272936296210 (mod 79164837199872), clock 43, endpoint 4396480535 + 10460353203 z. -/
def route654 : Chain :=
  ⟨⟨33272936296210, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33272936296210 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 3526365 (mod 8388608): B = 33278957219602 (mod 79164837199872), clock 43, endpoint 39575484920 + 94143178827 z. -/
def route655 : Chain :=
  ⟨⟨33278957219602, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33278957219602 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 3526395 (mod 8388608): B = 33279240335122 (mod 79164837199872), clock 43, endpoint 356182394411 + 847288609443 z. -/
def route656 : Chain :=
  ⟨⟨33279240335122, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33279240335122 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 3526921 (mod 8388608): B = 33284204293906 (mod 79164837199872), clock 43, endpoint 13193908256 + 31381059609 z. -/
def route657 : Chain :=
  ⟨⟨33284204293906, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33284204293906 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 3527778 (mod 8388608): B = 33292291960594 (mod 79164837199872), clock 43, endpoint 13197114218 + 31381059609 z. -/
def route658 : Chain :=
  ⟨⟨33292291960594, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33292291960594 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 3527896 (mod 8388608): B = 33293405548306 (mod 79164837199872), clock 43, endpoint 39592666937 + 94143178827 z. -/
def route659 : Chain :=
  ⟨⟨33293405548306, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33293405548306 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 3528224 (mod 8388608): B = 33296500944658 (mod 79164837199872), clock 43, endpoint 118789043987 + 282429536481 z. -/
def route660 : Chain :=
  ⟨⟨33296500944658, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33296500944658 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 3528536 (mod 8388608): B = 33299445346066 (mod 79164837199872), clock 43, endpoint 1069195936250 + 2541865828329 z. -/
def route661 : Chain :=
  ⟨⟨33299445346066, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33299445346066 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 3528626 (mod 8388608): B = 33300294692626 (mod 79164837199872), clock 43, endpoint 39600859538 + 94143178827 z. -/
def route662 : Chain :=
  ⟨⟨33300294692626, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33300294692626 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 3528722 (mod 8388608): B = 33301200662290 (mod 79164837199872), clock 43, endpoint 118805810762 + 282429536481 z. -/
def route663 : Chain :=
  ⟨⟨33301200662290, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33301200662290 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 3528896 (mod 8388608): B = 33302842732306 (mod 79164837199872), clock 43, endpoint 118811669033 + 282429536481 z. -/
def route664 : Chain :=
  ⟨⟨33302842732306, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33302842732306 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 3529026 (mod 8388608): B = 33304069566226 (mod 79164837199872), clock 43, endpoint 118816045904 + 282429536481 z. -/
def route665 : Chain :=
  ⟨⟨33304069566226, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33304069566226 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 3529070 (mod 8388608): B = 33304484802322 (mod 79164837199872), clock 43, endpoint 118817527304 + 282429536481 z. -/
def route666 : Chain :=
  ⟨⟨33304484802322, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33304484802322 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 3529952 (mod 8388608): B = 33312808398610 (mod 79164837199872), clock 43, endpoint 118847222678 + 282429536481 z. -/
def route667 : Chain :=
  ⟨⟨33312808398610, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33312808398610 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 3530194 (mod 8388608): B = 33315092197138 (mod 79164837199872), clock 43, endpoint 39618456797 + 94143178827 z. -/
def route668 : Chain :=
  ⟨⟨33315092197138, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33315092197138 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 3530215 (mod 8388608): B = 33315290378002 (mod 79164837199872), clock 43, endpoint 4402076942 + 10460353203 z. -/
def route669 : Chain :=
  ⟨⟨33315290378002, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33315290378002 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 3530262 (mod 8388608): B = 33315733925650 (mod 79164837199872), clock 43, endpoint 39619219943 + 94143178827 z. -/
def route670 : Chain :=
  ⟨⟨33315733925650, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33315733925650 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 3530286 (mod 8388608): B = 33315960418066 (mod 79164837199872), clock 43, endpoint 356575403594 + 847288609443 z. -/
def route671 : Chain :=
  ⟨⟨33315960418066, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33315960418066 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 3530366 (mod 8388608): B = 33316715392786 (mod 79164837199872), clock 43, endpoint 39620387108 + 94143178827 z. -/
def route672 : Chain :=
  ⟨⟨33316715392786, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33316715392786 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 3530416 (mod 8388608): B = 33317187251986 (mod 79164837199872), clock 43, endpoint 118862844734 + 282429536481 z. -/
def route673 : Chain :=
  ⟨⟨33317187251986, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33317187251986 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 3530675 (mod 8388608): B = 33319631482642 (mod 79164837199872), clock 43, endpoint 118871564804 + 282429536481 z. -/
def route674 : Chain :=
  ⟨⟨33319631482642, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33319631482642 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 3530726 (mod 8388608): B = 33320112779026 (mod 79164837199872), clock 43, endpoint 39624427295 + 94143178827 z. -/
def route675 : Chain :=
  ⟨⟨33320112779026, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33320112779026 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 3530845 (mod 8388608): B = 33321235803922 (mod 79164837199872), clock 43, endpoint 4402862534 + 10460353203 z. -/
def route676 : Chain :=
  ⟨⟨33321235803922, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33321235803922 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 3531017 (mod 8388608): B = 33322858999570 (mod 79164837199872), clock 43, endpoint 4403077013 + 10460353203 z. -/
def route677 : Chain :=
  ⟨⟨33322858999570, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33322858999570 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 3531396 (mod 8388608): B = 33326435692306 (mod 79164837199872), clock 43, endpoint 356687518781 + 847288609443 z. -/
def route678 : Chain :=
  ⟨⟨33326435692306, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33326435692306 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 3531650 (mod 8388608): B = 33328832737042 (mod 79164837199872), clock 43, endpoint 118904391323 + 282429536481 z. -/
def route679 : Chain :=
  ⟨⟨33328832737042, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33328832737042 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 3531681 (mod 8388608): B = 33329125289746 (mod 79164837199872), clock 43, endpoint 118905435038 + 282429536481 z. -/
def route680 : Chain :=
  ⟨⟨33329125289746, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33329125289746 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 3532367 (mod 8388608): B = 33335599197970 (mod 79164837199872), clock 43, endpoint 118928531441 + 282429536481 z. -/
def route681 : Chain :=
  ⟨⟨33335599197970, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33335599197970 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 3532510 (mod 8388608): B = 33336948715282 (mod 79164837199872), clock 43, endpoint 356800037987 + 847288609443 z. -/
def route682 : Chain :=
  ⟨⟨33336948715282, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33336948715282 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 3532942 (mod 8388608): B = 33341025578770 (mod 79164837199872), clock 43, endpoint 39649296890 + 94143178827 z. -/
def route683 : Chain :=
  ⟨⟨33341025578770, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33341025578770 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 3533108 (mod 8388608): B = 33342592151314 (mod 79164837199872), clock 43, endpoint 118953479594 + 282429536481 z. -/
def route684 : Chain :=
  ⟨⟨33342592151314, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33342592151314 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 3533482 (mod 8388608): B = 33346121658130 (mod 79164837199872), clock 43, endpoint 118966071512 + 282429536481 z. -/
def route685 : Chain :=
  ⟨⟨33346121658130, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33346121658130 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 3533638 (mod 8388608): B = 33347593858834 (mod 79164837199872), clock 43, endpoint 39657107918 + 94143178827 z. -/
def route686 : Chain :=
  ⟨⟨33347593858834, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33347593858834 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 3533684 (mod 8388608): B = 33348027969298 (mod 79164837199872), clock 43, endpoint 1070755852418 + 2541865828329 z. -/
def route687 : Chain :=
  ⟨⟨33348027969298, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33348027969298 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 3534330 (mod 8388608): B = 33354124390162 (mod 79164837199872), clock 43, endpoint 4407208229 + 10460353203 z. -/
def route688 : Chain :=
  ⟨⟨33354124390162, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33354124390162 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 3534350 (mod 8388608): B = 33354313133842 (mod 79164837199872), clock 43, endpoint 118995295529 + 282429536481 z. -/
def route689 : Chain :=
  ⟨⟨33354313133842, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33354313133842 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 3534426 (mod 8388608): B = 33355030359826 (mod 79164837199872), clock 43, endpoint 356993562941 + 847288609443 z. -/
def route690 : Chain :=
  ⟨⟨33355030359826, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33355030359826 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 3534569 (mod 8388608): B = 33356379877138 (mod 79164837199872), clock 43, endpoint 4407506255 + 10460353203 z. -/
def route691 : Chain :=
  ⟨⟨33356379877138, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33356379877138 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 3534648 (mod 8388608): B = 33357125414674 (mod 79164837199872), clock 43, endpoint 39668442887 + 94143178827 z. -/
def route692 : Chain :=
  ⟨⟨33357125414674, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33357125414674 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 3534803 (mod 8388608): B = 33358588178194 (mod 79164837199872), clock 43, endpoint 119010547235 + 282429536481 z. -/
def route693 : Chain :=
  ⟨⟨33358588178194, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33358588178194 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 3534988 (mod 8388608): B = 33360334057234 (mod 79164837199872), clock 43, endpoint 119016775856 + 282429536481 z. -/
def route694 : Chain :=
  ⟨⟨33360334057234, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33360334057234 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 3535153 (mod 8388608): B = 33361891192594 (mod 79164837199872), clock 43, endpoint 119022331115 + 282429536481 z. -/
def route695 : Chain :=
  ⟨⟨33361891192594, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33361891192594 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 3535275 (mod 8388608): B = 33363042529042 (mod 79164837199872), clock 43, endpoint 39675479546 + 94143178827 z. -/
def route696 : Chain :=
  ⟨⟨33363042529042, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33363042529042 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 3535406 (mod 8388608): B = 33364278800146 (mod 79164837199872), clock 43, endpoint 119030849174 + 282429536481 z. -/
def route697 : Chain :=
  ⟨⟨33364278800146, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33364278800146 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 3535487 (mod 8388608): B = 33365043212050 (mod 79164837199872), clock 43, endpoint 39677858768 + 94143178827 z. -/
def route698 : Chain :=
  ⟨⟨33365043212050, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33365043212050 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 3535716 (mod 8388608): B = 33367204327186 (mod 79164837199872), clock 43, endpoint 13226809592 + 31381059609 z. -/
def route699 : Chain :=
  ⟨⟨33367204327186, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33367204327186 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 3535786 (mod 8388608): B = 33367864930066 (mod 79164837199872), clock 43, endpoint 13227071456 + 31381059609 z. -/
def route700 : Chain :=
  ⟨⟨33367864930066, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33367864930066 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 3536135 (mod 8388608): B = 33371158507282 (mod 79164837199872), clock 43, endpoint 4409459012 + 10460353203 z. -/
def route701 : Chain :=
  ⟨⟨33371158507282, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33371158507282 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 3537734 (mod 8388608): B = 33386248564498 (mod 79164837199872), clock 43, endpoint 13234358756 + 31381059609 z. -/
def route702 : Chain :=
  ⟨⟨33386248564498, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33386248564498 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 3538134 (mod 8388608): B = 33390023438098 (mod 79164837199872), clock 43, endpoint 357368088269 + 847288609443 z. -/
def route703 : Chain :=
  ⟨⟨33390023438098, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33390023438098 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 3538721 (mod 8388608): B = 33395563065106 (mod 79164837199872), clock 43, endpoint 39714153113 + 94143178827 z. -/
def route704 : Chain :=
  ⟨⟨33395563065106, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33395563065106 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 3538887 (mod 8388608): B = 33397129637650 (mod 79164837199872), clock 43, endpoint 119148048263 + 282429536481 z. -/
def route705 : Chain :=
  ⟨⟨33397129637650, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33397129637650 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 3539329 (mod 8388608): B = 33401300872978 (mod 79164837199872), clock 43, endpoint 119162929619 + 282429536481 z. -/
def route706 : Chain :=
  ⟨⟨33401300872978, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33401300872978 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 3539418 (mod 8388608): B = 33402140782354 (mod 79164837199872), clock 43, endpoint 39721975364 + 94143178827 z. -/
def route707 : Chain :=
  ⟨⟨33402140782354, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33402140782354 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 3539421 (mod 8388608): B = 33402169093906 (mod 79164837199872), clock 43, endpoint 39722009033 + 94143178827 z. -/
def route708 : Chain :=
  ⟨⟨33402169093906, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33402169093906 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 3539615 (mod 8388608): B = 33403999907602 (mod 79164837199872), clock 43, endpoint 13241395415 + 31381059609 z. -/
def route709 : Chain :=
  ⟨⟨33403999907602, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33403999907602 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 3539801 (mod 8388608): B = 33405755223826 (mod 79164837199872), clock 43, endpoint 4414030409 + 10460353203 z. -/
def route710 : Chain :=
  ⟨⟨33405755223826, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33405755223826 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 3539966 (mod 8388608): B = 33407312359186 (mod 79164837199872), clock 43, endpoint 119184376277 + 282429536481 z. -/
def route711 : Chain :=
  ⟨⟨33407312359186, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33407312359186 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 3540207 (mod 8388608): B = 33409586720530 (mod 79164837199872), clock 43, endpoint 13243610036 + 31381059609 z. -/
def route712 : Chain :=
  ⟨⟨33409586720530, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33409586720530 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 3540519 (mod 8388608): B = 33412531121938 (mod 79164837199872), clock 43, endpoint 13244777201 + 31381059609 z. -/
def route713 : Chain :=
  ⟨⟨33412531121938, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33412531121938 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 3540669 (mod 8388608): B = 33413946699538 (mod 79164837199872), clock 43, endpoint 357624135119 + 847288609443 z. -/
def route714 : Chain :=
  ⟨⟨33413946699538, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33413946699538 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 3540914 (mod 8388608): B = 33416258809618 (mod 79164837199872), clock 43, endpoint 39738764585 + 94143178827 z. -/
def route715 : Chain :=
  ⟨⟨33416258809618, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33416258809618 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 3541262 (mod 8388608): B = 33419542949650 (mod 79164837199872), clock 43, endpoint 39742670099 + 94143178827 z. -/
def route716 : Chain :=
  ⟨⟨33419542949650, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33419542949650 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 3541615 (mod 8388608): B = 33422874275602 (mod 79164837199872), clock 43, endpoint 4416292415 + 10460353203 z. -/
def route717 : Chain :=
  ⟨⟨33422874275602, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33422874275602 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 3541764 (mod 8388608): B = 33424280416018 (mod 79164837199872), clock 43, endpoint 1073204205698 + 2541865828329 z. -/
def route718 : Chain :=
  ⟨⟨33424280416018, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33424280416018 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 3541823 (mod 8388608): B = 33424837209874 (mod 79164837199872), clock 43, endpoint 119246898170 + 282429536481 z. -/
def route719 : Chain :=
  ⟨⟨33424837209874, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33424837209874 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 3541921 (mod 8388608): B = 33425762053906 (mod 79164837199872), clock 43, endpoint 357750592967 + 847288609443 z. -/
def route720 : Chain :=
  ⟨⟨33425762053906, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33425762053906 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 3542391 (mod 8388608): B = 33430197530386 (mod 79164837199872), clock 43, endpoint 1073394195491 + 2541865828329 z. -/
def route721 : Chain :=
  ⟨⟨33430197530386, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33430197530386 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 3542429 (mod 8388608): B = 33430556143378 (mod 79164837199872), clock 43, endpoint 119267301116 + 282429536481 z. -/
def route722 : Chain :=
  ⟨⟨33430556143378, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33430556143378 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 3542522 (mod 8388608): B = 33431433801490 (mod 79164837199872), clock 43, endpoint 4417423418 + 10460353203 z. -/
def route723 : Chain :=
  ⟨⟨33431433801490, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33431433801490 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 3542542 (mod 8388608): B = 33431622545170 (mod 79164837199872), clock 43, endpoint 119271105623 + 282429536481 z. -/
def route724 : Chain :=
  ⟨⟨33431622545170, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33431622545170 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 3543352 (mod 8388608): B = 33439266664210 (mod 79164837199872), clock 43, endpoint 39766125629 + 94143178827 z. -/
def route725 : Chain :=
  ⟨⟨33439266664210, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33439266664210 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 3543641 (mod 8388608): B = 33441994010386 (mod 79164837199872), clock 43, endpoint 39769369004 + 94143178827 z. -/
def route726 : Chain :=
  ⟨⟨33441994010386, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33441994010386 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 3543750 (mod 8388608): B = 33443022663442 (mod 79164837199872), clock 43, endpoint 119311776839 + 282429536481 z. -/
def route727 : Chain :=
  ⟨⟨33443022663442, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33443022663442 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 3543843 (mod 8388608): B = 33443900321554 (mod 79164837199872), clock 43, endpoint 357944723948 + 847288609443 z. -/
def route728 : Chain :=
  ⟨⟨33443900321554, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33443900321554 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 3544033 (mod 8388608): B = 33445693386514 (mod 79164837199872), clock 43, endpoint 357963914837 + 847288609443 z. -/
def route729 : Chain :=
  ⟨⟨33445693386514, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33445693386514 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 3544393 (mod 8388608): B = 33449090772754 (mod 79164837199872), clock 43, endpoint 358000276520 + 847288609443 z. -/
def route730 : Chain :=
  ⟨⟨33449090772754, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33449090772754 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 3544499 (mod 8388608): B = 33450091114258 (mod 79164837199872), clock 43, endpoint 39778998113 + 94143178827 z. -/
def route731 : Chain :=
  ⟨⟨33450091114258, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33450091114258 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 3544673 (mod 8388608): B = 33451733184274 (mod 79164837199872), clock 43, endpoint 358028557832 + 847288609443 z. -/
def route732 : Chain :=
  ⟨⟨33451733184274, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33451733184274 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 3544980 (mod 8388608): B = 33454630399762 (mod 79164837199872), clock 43, endpoint 358059566261 + 847288609443 z. -/
def route733 : Chain :=
  ⟨⟨33454630399762, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33454630399762 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 3545055 (mod 8388608): B = 33455338188562 (mod 79164837199872), clock 43, endpoint 358067141615 + 847288609443 z. -/
def route734 : Chain :=
  ⟨⟨33455338188562, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33455338188562 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 3545074 (mod 8388608): B = 33455517495058 (mod 79164837199872), clock 43, endpoint 119356353569 + 282429536481 z. -/
def route735 : Chain :=
  ⟨⟨33455517495058, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33455517495058 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 3545149 (mod 8388608): B = 33456225283858 (mod 79164837199872), clock 43, endpoint 4420699211 + 10460353203 z. -/
def route736 : Chain :=
  ⟨⟨33456225283858, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33456225283858 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 3545220 (mod 8388608): B = 33456895323922 (mod 79164837199872), clock 43, endpoint 358083807383 + 847288609443 z. -/
def route737 : Chain :=
  ⟨⟨33456895323922, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33456895323922 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 3545266 (mod 8388608): B = 33457329434386 (mod 79164837199872), clock 43, endpoint 39787605956 + 94143178827 z. -/
def route738 : Chain :=
  ⟨⟨33457329434386, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33457329434386 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 3545497 (mod 8388608): B = 33459509423890 (mod 79164837199872), clock 43, endpoint 13263399470 + 31381059609 z. -/
def route739 : Chain :=
  ⟨⟨33459509423890, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33459509423890 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 3545635 (mod 8388608): B = 33460811755282 (mod 79164837199872), clock 43, endpoint 358125724322 + 847288609443 z. -/
def route740 : Chain :=
  ⟨⟨33460811755282, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33460811755282 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 3545753 (mod 8388608): B = 33461925342994 (mod 79164837199872), clock 43, endpoint 39793071431 + 94143178827 z. -/
def route741 : Chain :=
  ⟨⟨33461925342994, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33461925342994 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 3546095 (mod 8388608): B = 33465152859922 (mod 79164837199872), clock 43, endpoint 13265636537 + 31381059609 z. -/
def route742 : Chain :=
  ⟨⟨33465152859922, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33465152859922 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 3546891 (mod 8388608): B = 33472664858386 (mod 79164837199872), clock 43, endpoint 13268614304 + 31381059609 z. -/
def route743 : Chain :=
  ⟨⟨33472664858386, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33472664858386 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 3547056 (mod 8388608): B = 33474221993746 (mod 79164837199872), clock 43, endpoint 119423083988 + 282429536481 z. -/
def route744 : Chain :=
  ⟨⟨33474221993746, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33474221993746 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 3547091 (mod 8388608): B = 33474552295186 (mod 79164837199872), clock 43, endpoint 119424262376 + 282429536481 z. -/
def route745 : Chain :=
  ⟨⟨33474552295186, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33474552295186 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 3547261 (mod 8388608): B = 33476156616466 (mod 79164837199872), clock 43, endpoint 39809995325 + 94143178827 z. -/
def route746 : Chain :=
  ⟨⟨33476156616466, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33476156616466 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 3547286 (mod 8388608): B = 33476392546066 (mod 79164837199872), clock 43, endpoint 39810275894 + 94143178827 z. -/
def route747 : Chain :=
  ⟨⟨33476392546066, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33476392546066 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 3547683 (mod 8388608): B = 33480139108114 (mod 79164837199872), clock 43, endpoint 119444193965 + 282429536481 z. -/
def route748 : Chain :=
  ⟨⟨33480139108114, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33480139108114 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 3547983 (mod 8388608): B = 33482970263314 (mod 79164837199872), clock 43, endpoint 39818098145 + 94143178827 z. -/
def route749 : Chain :=
  ⟨⟨33482970263314, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33482970263314 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 3548381 (mod 8388608): B = 33486726262546 (mod 79164837199872), clock 43, endpoint 119467694387 + 282429536481 z. -/
def route750 : Chain :=
  ⟨⟨33486726262546, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33486726262546 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 3548457 (mod 8388608): B = 33487443488530 (mod 79164837199872), clock 43, endpoint 13274472575 + 31381059609 z. -/
def route751 : Chain :=
  ⟨⟨33487443488530, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33487443488530 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 3548750 (mod 8388608): B = 33490208583442 (mod 79164837199872), clock 43, endpoint 39826705988 + 94143178827 z. -/
def route752 : Chain :=
  ⟨⟨33490208583442, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33490208583442 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 3548779 (mod 8388608): B = 33490482261778 (mod 79164837199872), clock 43, endpoint 3225989547146 + 7625597484987 z. -/
def route753 : Chain :=
  ⟨⟨33490482261778, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33490482261778 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 3548893 (mod 8388608): B = 33491558100754 (mod 79164837199872), clock 43, endpoint 39828310841 + 94143178827 z. -/
def route754 : Chain :=
  ⟨⟨33491558100754, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33491558100754 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 3549060 (mod 8388608): B = 33493134110482 (mod 79164837199872), clock 43, endpoint 39830185037 + 94143178827 z. -/
def route755 : Chain :=
  ⟨⟨33493134110482, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33493134110482 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 3549400 (mod 8388608): B = 33496342753042 (mod 79164837199872), clock 43, endpoint 119502002306 + 282429536481 z. -/
def route756 : Chain :=
  ⟨⟨33496342753042, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33496342753042 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 3550793 (mod 8388608): B = 33509488750354 (mod 79164837199872), clock 43, endpoint 119548902143 + 282429536481 z. -/
def route757 : Chain :=
  ⟨⟨33509488750354, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33509488750354 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 3550990 (mod 8388608): B = 33511347875602 (mod 79164837199872), clock 43, endpoint 119555534783 + 282429536481 z. -/
def route758 : Chain :=
  ⟨⟨33511347875602, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33511347875602 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 3551032 (mod 8388608): B = 33511744237330 (mod 79164837199872), clock 43, endpoint 13284105428 + 31381059609 z. -/
def route759 : Chain :=
  ⟨⟨33511744237330, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33511744237330 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 3551218 (mod 8388608): B = 33513499553554 (mod 79164837199872), clock 43, endpoint 39854403713 + 94143178827 z. -/
def route760 : Chain :=
  ⟨⟨33513499553554, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33513499553554 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 3551385 (mod 8388608): B = 33515075563282 (mod 79164837199872), clock 43, endpoint 13285425971 + 31381059609 z. -/
def route761 : Chain :=
  ⟨⟨33515075563282, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33515075563282 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 3551790 (mod 8388608): B = 33518897622802 (mod 79164837199872), clock 43, endpoint 1076242224260 + 2541865828329 z. -/
def route762 : Chain :=
  ⟨⟨33518897622802, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33518897622802 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 3552226 (mod 8388608): B = 33523012235026 (mod 79164837199872), clock 43, endpoint 358791446126 + 847288609443 z. -/
def route763 : Chain :=
  ⟨⟨33523012235026, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33523012235026 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 3552233 (mod 8388608): B = 33523078295314 (mod 79164837199872), clock 43, endpoint 4429532756 + 10460353203 z. -/
def route764 : Chain :=
  ⟨⟨33523078295314, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33523078295314 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 3553235 (mod 8388608): B = 33532534353682 (mod 79164837199872), clock 43, endpoint 358893359840 + 847288609443 z. -/
def route765 : Chain :=
  ⟨⟨33532534353682, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33532534353682 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 3553473 (mod 8388608): B = 33534780403474 (mod 79164837199872), clock 43, endpoint 119639132984 + 282429536481 z. -/
def route766 : Chain :=
  ⟨⟨33534780403474, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33534780403474 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 3553566 (mod 8388608): B = 33535658061586 (mod 79164837199872), clock 43, endpoint 119642264129 + 282429536481 z. -/
def route767 : Chain :=
  ⟨⟨33535658061586, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33535658061586 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 3553655 (mod 8388608): B = 33536497970962 (mod 79164837199872), clock 43, endpoint 39881753534 + 94143178827 z. -/
def route768 : Chain :=
  ⟨⟨33536497970962, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33536497970962 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 3553776 (mod 8388608): B = 33537639870226 (mod 79164837199872), clock 43, endpoint 119649334457 + 282429536481 z. -/
def route769 : Chain :=
  ⟨⟨33537639870226, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33537639870226 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 3554498 (mod 8388608): B = 33544453517074 (mod 79164837199872), clock 43, endpoint 39891214307 + 94143178827 z. -/
def route770 : Chain :=
  ⟨⟨33544453517074, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33544453517074 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 3554512 (mod 8388608): B = 33544585637650 (mod 79164837199872), clock 43, endpoint 359022342806 + 847288609443 z. -/
def route771 : Chain :=
  ⟨⟨33544585637650, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33544585637650 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 3554889 (mod 8388608): B = 33548143456018 (mod 79164837199872), clock 43, endpoint 119686807190 + 282429536481 z. -/
def route772 : Chain :=
  ⟨⟨33548143456018, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33548143456018 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 3555152 (mod 8388608): B = 33550625435410 (mod 79164837199872), clock 43, endpoint 39898553978 + 94143178827 z. -/
def route773 : Chain :=
  ⟨⟨33550625435410, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33550625435410 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 3556560 (mod 8388608): B = 33563912990482 (mod 79164837199872), clock 43, endpoint 119743066793 + 282429536481 z. -/
def route774 : Chain :=
  ⟨⟨33563912990482, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33563912990482 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 3556577 (mod 8388608): B = 33564073422610 (mod 79164837199872), clock 43, endpoint 359230917458 + 847288609443 z. -/
def route775 : Chain :=
  ⟨⟨33564073422610, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33564073422610 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 3556713 (mod 8388608): B = 33565356879634 (mod 79164837199872), clock 43, endpoint 13305357560 + 31381059609 z. -/
def route776 : Chain :=
  ⟨⟨33565356879634, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33565356879634 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 3557052 (mod 8388608): B = 33568556085010 (mod 79164837199872), clock 43, endpoint 359278894676 + 847288609443 z. -/
def route777 : Chain :=
  ⟨⟨33568556085010, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33568556085010 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 3557343 (mod 8388608): B = 33571302305554 (mod 79164837199872), clock 43, endpoint 359308287038 + 847288609443 z. -/
def route778 : Chain :=
  ⟨⟨33571302305554, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33571302305554 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 3557581 (mod 8388608): B = 33573548355346 (mod 79164837199872), clock 43, endpoint 4436201558 + 10460353203 z. -/
def route779 : Chain :=
  ⟨⟨33573548355346, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33573548355346 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 3558376 (mod 8388608): B = 33581050916626 (mod 79164837199872), clock 43, endpoint 359412624863 + 847288609443 z. -/
def route780 : Chain :=
  ⟨⟨33581050916626, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33581050916626 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 3558625 (mod 8388608): B = 33583400775442 (mod 79164837199872), clock 43, endpoint 119812591676 + 282429536481 z. -/
def route781 : Chain :=
  ⟨⟨33583400775442, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33583400775442 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 3559005 (mod 8388608): B = 33586986905362 (mod 79164837199872), clock 43, endpoint 13313931734 + 31381059609 z. -/
def route782 : Chain :=
  ⟨⟨33586986905362, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33586986905362 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 3559729 (mod 8388608): B = 33593819426578 (mod 79164837199872), clock 43, endpoint 119849761397 + 282429536481 z. -/
def route783 : Chain :=
  ⟨⟨33593819426578, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33593819426578 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 3559867 (mod 8388608): B = 33595121757970 (mod 79164837199872), clock 43, endpoint 119854407611 + 282429536481 z. -/
def route784 : Chain :=
  ⟨⟨33595121757970, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33595121757970 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 3560946 (mod 8388608): B = 33605304479506 (mod 79164837199872), clock 43, endpoint 119890735625 + 282429536481 z. -/
def route785 : Chain :=
  ⟨⟨33605304479506, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33605304479506 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 3561650 (mod 8388608): B = 33611948257042 (mod 79164837199872), clock 43, endpoint 13323826451 + 31381059609 z. -/
def route786 : Chain :=
  ⟨⟨33611948257042, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33611948257042 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 3561758 (mod 8388608): B = 33612967472914 (mod 79164837199872), clock 43, endpoint 119918074223 + 282429536481 z. -/
def route787 : Chain :=
  ⟨⟨33612967472914, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33612967472914 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 3561903 (mod 8388608): B = 33614335864594 (mod 79164837199872), clock 43, endpoint 1480530323 + 3486784401 z. -/
def route788 : Chain :=
  ⟨⟨33614335864594, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33614335864594 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 3562185 (mod 8388608): B = 33616997150482 (mod 79164837199872), clock 43, endpoint 39977483519 + 94143178827 z. -/
def route789 : Chain :=
  ⟨⟨33616997150482, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33616997150482 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 3562207 (mod 8388608): B = 33617204768530 (mod 79164837199872), clock 43, endpoint 13325910140 + 31381059609 z. -/
def route790 : Chain :=
  ⟨⟨33617204768530, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33617204768530 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 3562490 (mod 8388608): B = 33619875491602 (mod 79164837199872), clock 43, endpoint 13326968819 + 31381059609 z. -/
def route791 : Chain :=
  ⟨⟨33619875491602, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33619875491602 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 3562707 (mod 8388608): B = 33621923360530 (mod 79164837199872), clock 43, endpoint 39983341790 + 94143178827 z. -/
def route792 : Chain :=
  ⟨⟨33621923360530, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33621923360530 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 3563139 (mod 8388608): B = 33626000224018 (mod 79164837199872), clock 43, endpoint 119964570041 + 282429536481 z. -/
def route793 : Chain :=
  ⟨⟨33626000224018, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33626000224018 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 3564334 (mod 8388608): B = 33637277658898 (mod 79164837199872), clock 43, endpoint 120004803569 + 282429536481 z. -/
def route794 : Chain :=
  ⟨⟨33637277658898, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33637277658898 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 3564935 (mod 8388608): B = 33642949406482 (mod 79164837199872), clock 43, endpoint 40008346058 + 94143178827 z. -/
def route795 : Chain :=
  ⟨⟨33642949406482, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33642949406482 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 3564970 (mod 8388608): B = 33643279707922 (mod 79164837199872), clock 43, endpoint 40008738854 + 94143178827 z. -/
def route796 : Chain :=
  ⟨⟨33643279707922, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33643279707922 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 3565073 (mod 8388608): B = 33644251737874 (mod 79164837199872), clock 43, endpoint 40009894796 + 94143178827 z. -/
def route797 : Chain :=
  ⟨⟨33644251737874, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33644251737874 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 3565419 (mod 8388608): B = 33647517003538 (mod 79164837199872), clock 43, endpoint 360124000778 + 847288609443 z. -/
def route798 : Chain :=
  ⟨⟨33647517003538, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33647517003538 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 3565874 (mod 8388608): B = 33651810922258 (mod 79164837199872), clock 43, endpoint 1080509873708 + 2541865828329 z. -/
def route799 : Chain :=
  ⟨⟨33651810922258, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33651810922258 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 3566319 (mod 8388608): B = 33656010469138 (mod 79164837199872), clock 43, endpoint 13341292778 + 31381059609 z. -/
def route800 : Chain :=
  ⟨⟨33656010469138, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33656010469138 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 3566385 (mod 8388608): B = 33656633323282 (mod 79164837199872), clock 43, endpoint 4447179893 + 10460353203 z. -/
def route801 : Chain :=
  ⟨⟨33656633323282, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33656633323282 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 3566795 (mod 8388608): B = 33660502568722 (mod 79164837199872), clock 43, endpoint 120087661070 + 282429536481 z. -/
def route802 : Chain :=
  ⟨⟨33660502568722, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33660502568722 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 3566898 (mod 8388608): B = 33661474598674 (mod 79164837199872), clock 43, endpoint 1080820160066 + 2541865828329 z. -/
def route803 : Chain :=
  ⟨⟨33661474598674, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33661474598674 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 3566943 (mod 8388608): B = 33661899271954 (mod 79164837199872), clock 43, endpoint 13343627108 + 31381059609 z. -/
def route804 : Chain :=
  ⟨⟨33661899271954, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33661899271954 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 3567090 (mod 8388608): B = 33663286538002 (mod 79164837199872), clock 43, endpoint 360292779587 + 847288609443 z. -/
def route805 : Chain :=
  ⟨⟨33663286538002, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33663286538002 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 3567179 (mod 8388608): B = 33664126447378 (mod 79164837199872), clock 43, endpoint 120100589669 + 282429536481 z. -/
def route806 : Chain :=
  ⟨⟨33664126447378, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33664126447378 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 3567233 (mod 8388608): B = 33664636055314 (mod 79164837199872), clock 43, endpoint 40034135918 + 94143178827 z. -/
def route807 : Chain :=
  ⟨⟨33664636055314, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33664636055314 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 3567412 (mod 8388608): B = 33666325311250 (mod 79164837199872), clock 43, endpoint 1080975909269 + 2541865828329 z. -/
def route808 : Chain :=
  ⟨⟨33666325311250, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33666325311250 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 3567664 (mod 8388608): B = 33668703481618 (mod 79164837199872), clock 43, endpoint 3243156806405 + 7625597484987 z. -/
def route809 : Chain :=
  ⟨⟨33668703481618, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33668703481618 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 3567951 (mod 8388608): B = 33671411953426 (mod 79164837199872), clock 43, endpoint 4449132650 + 10460353203 z. -/
def route810 : Chain :=
  ⟨⟨33671411953426, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33671411953426 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 3567960 (mod 8388608): B = 33671496888082 (mod 79164837199872), clock 43, endpoint 360380653652 + 847288609443 z. -/
def route811 : Chain :=
  ⟨⟨33671496888082, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33671496888082 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 3568212 (mod 8388608): B = 33673875058450 (mod 79164837199872), clock 43, endpoint 360406106828 + 847288609443 z. -/
def route812 : Chain :=
  ⟨⟨33673875058450, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33673875058450 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 3568519 (mod 8388608): B = 33676772273938 (mod 79164837199872), clock 43, endpoint 40048568363 + 94143178827 z. -/
def route813 : Chain :=
  ⟨⟨33676772273938, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33676772273938 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 3568687 (mod 8388608): B = 33678357720850 (mod 79164837199872), clock 43, endpoint 13350151262 + 31381059609 z. -/
def route814 : Chain :=
  ⟨⟨33678357720850, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33678357720850 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 3568717 (mod 8388608): B = 33678640836370 (mod 79164837199872), clock 43, endpoint 13350263489 + 31381059609 z. -/
def route815 : Chain :=
  ⟨⟨33678640836370, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33678640836370 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 3568719 (mod 8388608): B = 33678659710738 (mod 79164837199872), clock 43, endpoint 13350270971 + 31381059609 z. -/
def route816 : Chain :=
  ⟨⟨33678659710738, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33678659710738 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 3569138 (mod 8388608): B = 33682613890834 (mod 79164837199872), clock 43, endpoint 120166545719 + 282429536481 z. -/
def route817 : Chain :=
  ⟨⟨33682613890834, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33682613890834 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 3569378 (mod 8388608): B = 33684878814994 (mod 79164837199872), clock 43, endpoint 13352736233 + 31381059609 z. -/
def route818 : Chain :=
  ⟨⟨33684878814994, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33684878814994 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 3569442 (mod 8388608): B = 33685482794770 (mod 79164837199872), clock 43, endpoint 120176780861 + 282429536481 z. -/
def route819 : Chain :=
  ⟨⟨33685482794770, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33685482794770 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 3569857 (mod 8388608): B = 33689399226130 (mod 79164837199872), clock 43, endpoint 1081716778550 + 2541865828329 z. -/
def route820 : Chain :=
  ⟨⟨33689399226130, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33689399226130 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 3569871 (mod 8388608): B = 33689531346706 (mod 79164837199872), clock 43, endpoint 13354580504 + 31381059609 z. -/
def route821 : Chain :=
  ⟨⟨33689531346706, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33689531346706 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 3569986 (mod 8388608): B = 33690616622866 (mod 79164837199872), clock 43, endpoint 40065032126 + 94143178827 z. -/
def route822 : Chain :=
  ⟨⟨33690616622866, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33690616622866 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 3570016 (mod 8388608): B = 33690899738386 (mod 79164837199872), clock 43, endpoint 40065368807 + 94143178827 z. -/
def route823 : Chain :=
  ⟨⟨33690899738386, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33690899738386 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 3570450 (mod 8388608): B = 33694995476242 (mod 79164837199872), clock 43, endpoint 120210718430 + 282429536481 z. -/
def route824 : Chain :=
  ⟨⟨33694995476242, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33694995476242 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 3570578 (mod 8388608): B = 33696203435794 (mod 79164837199872), clock 43, endpoint 40071675989 + 94143178827 z. -/
def route825 : Chain :=
  ⟨⟨33696203435794, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33696203435794 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 3570710 (mod 8388608): B = 33697449144082 (mod 79164837199872), clock 43, endpoint 360658416503 + 847288609443 z. -/
def route826 : Chain :=
  ⟨⟨33697449144082, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33697449144082 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 3570877 (mod 8388608): B = 33699025153810 (mod 79164837199872), clock 43, endpoint 13358343863 + 31381059609 z. -/
def route827 : Chain :=
  ⟨⟨33699025153810, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33699025153810 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 3571099 (mod 8388608): B = 33701120208658 (mod 79164837199872), clock 43, endpoint 120232569107 + 282429536481 z. -/
def route828 : Chain :=
  ⟨⟨33701120208658, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33701120208658 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 3571824 (mod 8388608): B = 33707962167058 (mod 79164837199872), clock 43, endpoint 360770935709 + 847288609443 z. -/
def route829 : Chain :=
  ⟨⟨33707962167058, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33707962167058 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 3571888 (mod 8388608): B = 33708566146834 (mod 79164837199872), clock 43, endpoint 120259133336 + 282429536481 z. -/
def route830 : Chain :=
  ⟨⟨33708566146834, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33708566146834 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 3571907 (mod 8388608): B = 33708745453330 (mod 79164837199872), clock 43, endpoint 1082337957287 + 2541865828329 z. -/
def route831 : Chain :=
  ⟨⟨33708745453330, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33708745453330 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 3572224 (mod 8388608): B = 33711737040658 (mod 79164837199872), clock 43, endpoint 1082434012733 + 2541865828329 z. -/
def route832 : Chain :=
  ⟨⟨33711737040658, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33711737040658 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 3572267 (mod 8388608): B = 33712142839570 (mod 79164837199872), clock 43, endpoint 4454514578 + 10460353203 z. -/
def route833 : Chain :=
  ⟨⟨33712142839570, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33712142839570 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 3572338 (mod 8388608): B = 33712812879634 (mod 79164837199872), clock 43, endpoint 13363809338 + 31381059609 z. -/
def route834 : Chain :=
  ⟨⟨33712812879634, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33712812879634 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 3572752 (mod 8388608): B = 33716719873810 (mod 79164837199872), clock 43, endpoint 360864668045 + 847288609443 z. -/
def route835 : Chain :=
  ⟨⟨33716719873810, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33716719873810 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 3572770 (mod 8388608): B = 33716889743122 (mod 79164837199872), clock 43, endpoint 120288828710 + 282429536481 z. -/
def route836 : Chain :=
  ⟨⟨33716889743122, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33716889743122 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 3572871 (mod 8388608): B = 33717842898706 (mod 79164837199872), clock 43, endpoint 40097409734 + 94143178827 z. -/
def route837 : Chain :=
  ⟨⟨33717842898706, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33717842898706 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 3572898 (mod 8388608): B = 33718097702674 (mod 79164837199872), clock 43, endpoint 120293138243 + 282429536481 z. -/
def route838 : Chain :=
  ⟨⟨33718097702674, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33718097702674 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 3572975 (mod 8388608): B = 33718824365842 (mod 79164837199872), clock 43, endpoint 360887192093 + 847288609443 z. -/
def route839 : Chain :=
  ⟨⟨33718824365842, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33718824365842 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 3573252 (mod 8388608): B = 33721438465810 (mod 79164837199872), clock 43, endpoint 360915170384 + 847288609443 z. -/
def route840 : Chain :=
  ⟨⟨33721438465810, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33721438465810 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 3573393 (mod 8388608): B = 33722769108754 (mod 79164837199872), clock 43, endpoint 40103268005 + 94143178827 z. -/
def route841 : Chain :=
  ⟨⟨33722769108754, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33722769108754 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 3573750 (mod 8388608): B = 33726138183442 (mod 79164837199872), clock 43, endpoint 360965470709 + 847288609443 z. -/
def route842 : Chain :=
  ⟨⟨33726138183442, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33726138183442 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 3573799 (mod 8388608): B = 33726600605458 (mod 79164837199872), clock 43, endpoint 13369274813 + 31381059609 z. -/
def route843 : Chain :=
  ⟨⟨33726600605458, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33726600605458 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 3573985 (mod 8388608): B = 33728355921682 (mod 79164837199872), clock 43, endpoint 40109911868 + 94143178827 z. -/
def route844 : Chain :=
  ⟨⟨33728355921682, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33728355921682 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 3574298 (mod 8388608): B = 33731309760274 (mod 79164837199872), clock 43, endpoint 40113424586 + 94143178827 z. -/
def route845 : Chain :=
  ⟨⟨33731309760274, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33731309760274 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 3574507 (mod 8388608): B = 33733282131730 (mod 79164837199872), clock 43, endpoint 40115770139 + 94143178827 z. -/
def route846 : Chain :=
  ⟨⟨33733282131730, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33733282131730 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 3574674 (mod 8388608): B = 33734858141458 (mod 79164837199872), clock 43, endpoint 13372548113 + 31381059609 z. -/
def route847 : Chain :=
  ⟨⟨33734858141458, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33734858141458 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 3575150 (mod 8388608): B = 33739350241042 (mod 79164837199872), clock 43, endpoint 361106877251 + 847288609443 z. -/
def route848 : Chain :=
  ⟨⟨33739350241042, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33739350241042 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 3575168 (mod 8388608): B = 33739520110354 (mod 79164837199872), clock 43, endpoint 40123188371 + 94143178827 z. -/
def route849 : Chain :=
  ⟨⟨33739520110354, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33739520110354 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 3575760 (mod 8388608): B = 33745106923282 (mod 79164837199872), clock 43, endpoint 40129832234 + 94143178827 z. -/
def route850 : Chain :=
  ⟨⟨33745106923282, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33745106923282 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 3575881 (mod 8388608): B = 33746248822546 (mod 79164837199872), clock 43, endpoint 120393570557 + 282429536481 z. -/
def route851 : Chain :=
  ⟨⟨33746248822546, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33746248822546 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 3575915 (mod 8388608): B = 33746569686802 (mod 79164837199872), clock 43, endpoint 120394715276 + 282429536481 z. -/
def route852 : Chain :=
  ⟨⟨33746569686802, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33746569686802 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 3575954 (mod 8388608): B = 33746937736978 (mod 79164837199872), clock 43, endpoint 120396028340 + 282429536481 z. -/
def route853 : Chain :=
  ⟨⟨33746937736978, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33746937736978 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 3576285 (mod 8388608): B = 33750061444882 (mod 79164837199872), clock 43, endpoint 40135724174 + 94143178827 z. -/
def route854 : Chain :=
  ⟨⟨33750061444882, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33750061444882 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 3576500 (mod 8388608): B = 33752090439442 (mod 79164837199872), clock 43, endpoint 361243233560 + 847288609443 z. -/
def route855 : Chain :=
  ⟨⟨33752090439442, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33752090439442 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 3577075 (mod 8388608): B = 33757516820242 (mod 79164837199872), clock 43, endpoint 120433770416 + 282429536481 z. -/
def route856 : Chain :=
  ⟨⟨33757516820242, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33757516820242 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 3577319 (mod 8388608): B = 33759819493138 (mod 79164837199872), clock 43, endpoint 13382442830 + 31381059609 z. -/
def route857 : Chain :=
  ⟨⟨33759819493138, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33759819493138 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 3577663 (mod 8388608): B = 33763065884434 (mod 79164837199872), clock 43, endpoint 13383729704 + 31381059609 z. -/
def route858 : Chain :=
  ⟨⟨33763065884434, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33763065884434 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 3577783 (mod 8388608): B = 33764198346514 (mod 79164837199872), clock 43, endpoint 120457607519 + 282429536481 z. -/
def route859 : Chain :=
  ⟨⟨33764198346514, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33764198346514 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 3577904 (mod 8388608): B = 33765340245778 (mod 79164837199872), clock 43, endpoint 361385044121 + 847288609443 z. -/
def route860 : Chain :=
  ⟨⟨33765340245778, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33765340245778 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 3577977 (mod 8388608): B = 33766029160210 (mod 79164837199872), clock 43, endpoint 4461634784 + 10460353203 z. -/
def route861 : Chain :=
  ⟨⟨33766029160210, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33766029160210 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 3578336 (mod 8388608): B = 33769417109266 (mod 79164837199872), clock 43, endpoint 40158742016 + 94143178827 z. -/
def route862 : Chain :=
  ⟨⟨33769417109266, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33769417109266 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 3578441 (mod 8388608): B = 33770408013586 (mod 79164837199872), clock 43, endpoint 40159920404 + 94143178827 z. -/
def route863 : Chain :=
  ⟨⟨33770408013586, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33770408013586 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 3578599 (mod 8388608): B = 33771899088658 (mod 79164837199872), clock 43, endpoint 120485080793 + 282429536481 z. -/
def route864 : Chain :=
  ⟨⟨33771899088658, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33771899088658 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 3578902 (mod 8388608): B = 33774758555410 (mod 79164837199872), clock 43, endpoint 361485846785 + 847288609443 z. -/
def route865 : Chain :=
  ⟨⟨33774758555410, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33774758555410 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 3579009 (mod 8388608): B = 33775768334098 (mod 79164837199872), clock 43, endpoint 40166294924 + 94143178827 z. -/
def route866 : Chain :=
  ⟨⟨33775768334098, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33775768334098 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 3579206 (mod 8388608): B = 33777627459346 (mod 79164837199872), clock 43, endpoint 40168505801 + 94143178827 z. -/
def route867 : Chain :=
  ⟨⟨33777627459346, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33777627459346 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 3579312 (mod 8388608): B = 33778627800850 (mod 79164837199872), clock 43, endpoint 361527258701 + 847288609443 z. -/
def route868 : Chain :=
  ⟨⟨33778627800850, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33778627800850 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 3579417 (mod 8388608): B = 33779618705170 (mod 79164837199872), clock 43, endpoint 40170873800 + 94143178827 z. -/
def route869 : Chain :=
  ⟨⟨33779618705170, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33779618705170 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 3580359 (mod 8388608): B = 33788508532498 (mod 79164837199872), clock 43, endpoint 120544336865 + 282429536481 z. -/
def route870 : Chain :=
  ⟨⟨33788508532498, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33788508532498 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 3580634 (mod 8388608): B = 33791103758098 (mod 79164837199872), clock 43, endpoint 40184531876 + 94143178827 z. -/
def route871 : Chain :=
  ⟨⟨33791103758098, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33791103758098 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 3580944 (mod 8388608): B = 33794029285138 (mod 79164837199872), clock 43, endpoint 3255228884945 + 7625597484987 z. -/
def route872 : Chain :=
  ⟨⟨33794029285138, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33794029285138 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 3581133 (mod 8388608): B = 33795812912914 (mod 79164837199872), clock 43, endpoint 40190132024 + 94143178827 z. -/
def route873 : Chain :=
  ⟨⟨33795812912914, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33795812912914 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 3581182 (mod 8388608): B = 33796275334930 (mod 79164837199872), clock 43, endpoint 1085148412319 + 2541865828329 z. -/
def route874 : Chain :=
  ⟨⟨33796275334930, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33796275334930 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 3581226 (mod 8388608): B = 33796690571026 (mod 79164837199872), clock 43, endpoint 40191175739 + 94143178827 z. -/
def route875 : Chain :=
  ⟨⟨33796690571026, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33796690571026 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 3581434 (mod 8388608): B = 33798653505298 (mod 79164837199872), clock 43, endpoint 13397836691 + 31381059609 z. -/
def route876 : Chain :=
  ⟨⟨33798653505298, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33798653505298 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 3581486 (mod 8388608): B = 33799144238866 (mod 79164837199872), clock 43, endpoint 120582280955 + 282429536481 z. -/
def route877 : Chain :=
  ⟨⟨33799144238866, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33799144238866 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 3581884 (mod 8388608): B = 33802900238098 (mod 79164837199872), clock 43, endpoint 3256083384482 + 7625597484987 z. -/
def route878 : Chain :=
  ⟨⟨33802900238098, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33802900238098 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 3582076 (mod 8388608): B = 33804712177426 (mod 79164837199872), clock 43, endpoint 120602145206 + 282429536481 z. -/
def route879 : Chain :=
  ⟨⟨33804712177426, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33804712177426 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 3582270 (mod 8388608): B = 33806542991122 (mod 79164837199872), clock 43, endpoint 40202892281 + 94143178827 z. -/
def route880 : Chain :=
  ⟨⟨33806542991122, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33806542991122 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 3582564 (mod 8388608): B = 33809317523218 (mod 79164837199872), clock 43, endpoint 120618575300 + 282429536481 z. -/
def route881 : Chain :=
  ⟨⟨33809317523218, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33809317523218 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 3583121 (mod 8388608): B = 33814574034706 (mod 79164837199872), clock 43, endpoint 120637328501 + 282429536481 z. -/
def route882 : Chain :=
  ⟨⟨33814574034706, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33814574034706 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 3583239 (mod 8388608): B = 33815687622418 (mod 79164837199872), clock 43, endpoint 13404589040 + 31381059609 z. -/
def route883 : Chain :=
  ⟨⟨33815687622418, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33815687622418 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 3583419 (mod 8388608): B = 33817386315538 (mod 79164837199872), clock 43, endpoint 40215787211 + 94143178827 z. -/
def route884 : Chain :=
  ⟨⟨33817386315538, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33817386315538 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 3583470 (mod 8388608): B = 33817867611922 (mod 79164837199872), clock 43, endpoint 361947236132 + 847288609443 z. -/
def route885 : Chain :=
  ⟨⟨33817867611922, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33817867611922 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 3583871 (mod 8388608): B = 33821651922706 (mod 79164837199872), clock 43, endpoint 40220859890 + 94143178827 z. -/
def route886 : Chain :=
  ⟨⟨33821651922706, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33821651922706 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 3584107 (mod 8388608): B = 33823879098130 (mod 79164837199872), clock 43, endpoint 120670525370 + 282429536481 z. -/
def route887 : Chain :=
  ⟨⟨33823879098130, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33823879098130 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 3584246 (mod 8388608): B = 33825190866706 (mod 79164837199872), clock 43, endpoint 120675205253 + 282429536481 z. -/
def route888 : Chain :=
  ⟨⟨33825190866706, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33825190866706 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 3584710 (mod 8388608): B = 33829569720082 (mod 79164837199872), clock 43, endpoint 40230275771 + 94143178827 z. -/
def route889 : Chain :=
  ⟨⟨33829569720082, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33829569720082 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 3584803 (mod 8388608): B = 33830447378194 (mod 79164837199872), clock 43, endpoint 120693958454 + 282429536481 z. -/
def route890 : Chain :=
  ⟨⟨33830447378194, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33830447378194 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 3584899 (mod 8388608): B = 33831353347858 (mod 79164837199872), clock 43, endpoint 1086274715429 + 2541865828329 z. -/
def route891 : Chain :=
  ⟨⟨33831353347858, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33831353347858 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 3585542 (mod 8388608): B = 33837421457170 (mod 79164837199872), clock 43, endpoint 40239613091 + 94143178827 z. -/
def route892 : Chain :=
  ⟨⟨33837421457170, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33837421457170 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 3585961 (mod 8388608): B = 33841375637266 (mod 79164837199872), clock 43, endpoint 362198838782 + 847288609443 z. -/
def route893 : Chain :=
  ⟨⟨33841375637266, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33841375637266 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 3586224 (mod 8388608): B = 33843857616658 (mod 79164837199872), clock 43, endpoint 362225403002 + 847288609443 z. -/
def route894 : Chain :=
  ⟨⟨33843857616658, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33843857616658 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 3586683 (mod 8388608): B = 33848189284114 (mod 79164837199872), clock 43, endpoint 120757254716 + 282429536481 z. -/
def route895 : Chain :=
  ⟨⟨33848189284114, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33848189284114 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 3586969 (mod 8388608): B = 33850888318738 (mod 79164837199872), clock 43, endpoint 40255627943 + 94143178827 z. -/
def route896 : Chain :=
  ⟨⟨33850888318738, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33850888318738 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 3586996 (mod 8388608): B = 33851143122706 (mod 79164837199872), clock 43, endpoint 120767792870 + 282429536481 z. -/
def route897 : Chain :=
  ⟨⟨33851143122706, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33851143122706 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 3587097 (mod 8388608): B = 33852096278290 (mod 79164837199872), clock 43, endpoint 13419021485 + 31381059609 z. -/
def route898 : Chain :=
  ⟨⟨33852096278290, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33852096278290 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 3587248 (mod 8388608): B = 33853521293074 (mod 79164837199872), clock 43, endpoint 40258759088 + 94143178827 z. -/
def route899 : Chain :=
  ⟨⟨33853521293074, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33853521293074 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 3587524 (mod 8388608): B = 33856125955858 (mod 79164837199872), clock 43, endpoint 362356709078 + 847288609443 z. -/
def route900 : Chain :=
  ⟨⟨33856125955858, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33856125955858 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 3587542 (mod 8388608): B = 33856295825170 (mod 79164837199872), clock 43, endpoint 120786175721 + 282429536481 z. -/
def route901 : Chain :=
  ⟨⟨33856295825170, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33856295825170 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 3588176 (mod 8388608): B = 33862278999826 (mod 79164837199872), clock 43, endpoint 13423057931 + 31381059609 z. -/
def route902 : Chain :=
  ⟨⟨33862278999826, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33862278999826 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 3588246 (mod 8388608): B = 33862939602706 (mod 79164837199872), clock 43, endpoint 13423319795 + 31381059609 z. -/
def route903 : Chain :=
  ⟨⟨33862939602706, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33862939602706 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 3589217 (mod 8388608): B = 33872103108370 (mod 79164837199872), clock 43, endpoint 120842570000 + 282429536481 z. -/
def route904 : Chain :=
  ⟨⟨33872103108370, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33872103108370 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 3589248 (mod 8388608): B = 33872395661074 (mod 79164837199872), clock 43, endpoint 120843613712 + 282429536481 z. -/
def route905 : Chain :=
  ⟨⟨33872395661074, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33872395661074 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 3589511 (mod 8388608): B = 33874877640466 (mod 79164837199872), clock 43, endpoint 40284156152 + 94143178827 z. -/
def route906 : Chain :=
  ⟨⟨33874877640466, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33874877640466 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 3589874 (mod 8388608): B = 33878303338258 (mod 79164837199872), clock 43, endpoint 120864690020 + 282429536481 z. -/
def route907 : Chain :=
  ⟨⟨33878303338258, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33878303338258 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 3590315 (mod 8388608): B = 33882465136402 (mod 79164837199872), clock 43, endpoint 40293179237 + 94143178827 z. -/
def route908 : Chain :=
  ⟨⟨33882465136402, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33882465136402 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 3590544 (mod 8388608): B = 33884626251538 (mod 79164837199872), clock 43, endpoint 13431916415 + 31381059609 z. -/
def route909 : Chain :=
  ⟨⟨33884626251538, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33884626251538 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 3590622 (mod 8388608): B = 33885362351890 (mod 79164837199872), clock 43, endpoint 362669621555 + 847288609443 z. -/
def route910 : Chain :=
  ⟨⟨33885362351890, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33885362351890 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 3590625 (mod 8388608): B = 33885390663442 (mod 79164837199872), clock 43, endpoint 40296658286 + 94143178827 z. -/
def route911 : Chain :=
  ⟨⟨33885390663442, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33885390663442 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 3590672 (mod 8388608): B = 33885834211090 (mod 79164837199872), clock 43, endpoint 362674671788 + 847288609443 z. -/
def route912 : Chain :=
  ⟨⟨33885834211090, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33885834211090 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 3590708 (mod 8388608): B = 33886173949714 (mod 79164837199872), clock 43, endpoint 362678307956 + 847288609443 z. -/
def route913 : Chain :=
  ⟨⟨33886173949714, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33886173949714 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 3590729 (mod 8388608): B = 33886372130578 (mod 79164837199872), clock 43, endpoint 40297825451 + 94143178827 z. -/
def route914 : Chain :=
  ⟨⟨33886372130578, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33886372130578 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 3590900 (mod 8388608): B = 33887985889042 (mod 79164837199872), clock 43, endpoint 3264279307679 + 7625597484987 z. -/
def route915 : Chain :=
  ⟨⟨33887985889042, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33887985889042 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 3591311 (mod 8388608): B = 33891864571666 (mod 79164837199872), clock 43, endpoint 13434785696 + 31381059609 z. -/
def route916 : Chain :=
  ⟨⟨33891864571666, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33891864571666 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 3591547 (mod 8388608): B = 33894091747090 (mod 79164837199872), clock 43, endpoint 120921016961 + 282429536481 z. -/
def route917 : Chain :=
  ⟨⟨33894091747090, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33894091747090 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 3592206 (mod 8388608): B = 33900310851346 (mod 79164837199872), clock 43, endpoint 1088488838873 + 2541865828329 z. -/
def route918 : Chain :=
  ⟨⟨33900310851346, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33900310851346 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 3592316 (mod 8388608): B = 33901348941586 (mod 79164837199872), clock 43, endpoint 362840723471 + 847288609443 z. -/
def route919 : Chain :=
  ⟨⟨33901348941586, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33901348941586 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 3593239 (mod 8388608): B = 33910059462418 (mod 79164837199872), clock 43, endpoint 120977983595 + 282429536481 z. -/
def route920 : Chain :=
  ⟨⟨33910059462418, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33910059462418 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 3593430 (mod 8388608): B = 33911861964562 (mod 79164837199872), clock 43, endpoint 362953242677 + 847288609443 z. -/
def route921 : Chain :=
  ⟨⟨33911861964562, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33911861964562 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 3593746 (mod 8388608): B = 33914844114706 (mod 79164837199872), clock 43, endpoint 13443894821 + 31381059609 z. -/
def route922 : Chain :=
  ⟨⟨33914844114706, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33914844114706 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 3594260 (mod 8388608): B = 33919694827282 (mod 79164837199872), clock 43, endpoint 121012358852 + 282429536481 z. -/
def route923 : Chain :=
  ⟨⟨33919694827282, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33919694827282 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 3594558 (mod 8388608): B = 33922507108114 (mod 79164837199872), clock 43, endpoint 40340797328 + 94143178827 z. -/
def route924 : Chain :=
  ⟨⟨33922507108114, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33922507108114 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 3594863 (mod 8388608): B = 33925385449234 (mod 79164837199872), clock 43, endpoint 13448073422 + 31381059609 z. -/
def route925 : Chain :=
  ⟨⟨33925385449234, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33925385449234 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 3595213 (mod 8388608): B = 33928688463634 (mod 79164837199872), clock 43, endpoint 13449382742 + 31381059609 z. -/
def route926 : Chain :=
  ⟨⟨33928688463634, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33928688463634 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 3595548 (mod 8388608): B = 33931849920274 (mod 79164837199872), clock 43, endpoint 121055723525 + 282429536481 z. -/
def route927 : Chain :=
  ⟨⟨33931849920274, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33931849920274 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 3595627 (mod 8388608): B = 33932595457810 (mod 79164837199872), clock 43, endpoint 13450931480 + 31381059609 z. -/
def route928 : Chain :=
  ⟨⟨33932595457810, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33932595457810 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 3596419 (mod 8388608): B = 33940069707538 (mod 79164837199872), clock 43, endpoint 121085048549 + 282429536481 z. -/
def route929 : Chain :=
  ⟨⟨33940069707538, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33940069707538 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 3596463 (mod 8388608): B = 33940484943634 (mod 79164837199872), clock 43, endpoint 4484686295 + 10460353203 z. -/
def route930 : Chain :=
  ⟨⟨33940484943634, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33940484943634 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 3596649 (mod 8388608): B = 33942240259858 (mod 79164837199872), clock 43, endpoint 40364264081 + 94143178827 z. -/
def route931 : Chain :=
  ⟨⟨33942240259858, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33942240259858 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 3597018 (mod 8388608): B = 33945722580754 (mod 79164837199872), clock 43, endpoint 13456135091 + 31381059609 z. -/
def route932 : Chain :=
  ⟨⟨33945722580754, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33945722580754 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 3597474 (mod 8388608): B = 33950025936658 (mod 79164837199872), clock 43, endpoint 1090085116727 + 2541865828329 z. -/
def route933 : Chain :=
  ⟨⟨33950025936658, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33950025936658 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 3597580 (mod 8388608): B = 33951026278162 (mod 79164837199872), clock 43, endpoint 363372412070 + 847288609443 z. -/
def route934 : Chain :=
  ⟨⟨33951026278162, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33951026278162 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 3597610 (mod 8388608): B = 33951309393682 (mod 79164837199872), clock 43, endpoint 13458349712 + 31381059609 z. -/
def route935 : Chain :=
  ⟨⟨33951309393682, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33951309393682 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 3598145 (mod 8388608): B = 33956358287122 (mod 79164837199872), clock 43, endpoint 40381053302 + 94143178827 z. -/
def route936 : Chain :=
  ⟨⟨33956358287122, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33956358287122 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 3598155 (mod 8388608): B = 33956452658962 (mod 79164837199872), clock 43, endpoint 40381165529 + 94143178827 z. -/
def route937 : Chain :=
  ⟨⟨33956452658962, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33956452658962 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 3598667 (mod 8388608): B = 33961284497170 (mod 79164837199872), clock 43, endpoint 40386911573 + 94143178827 z. -/
def route938 : Chain :=
  ⟨⟨33961284497170, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33961284497170 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 3598670 (mod 8388608): B = 33961312808722 (mod 79164837199872), clock 43, endpoint 40386945242 + 94143178827 z. -/
def route939 : Chain :=
  ⟨⟨33961312808722, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33961312808722 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 3598945 (mod 8388608): B = 33963908034322 (mod 79164837199872), clock 43, endpoint 40390031495 + 94143178827 z. -/
def route940 : Chain :=
  ⟨⟨33963908034322, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33963908034322 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 3599169 (mod 8388608): B = 33966021963538 (mod 79164837199872), clock 43, endpoint 121177636166 + 282429536481 z. -/
def route941 : Chain :=
  ⟨⟨33966021963538, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33966021963538 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 3599577 (mod 8388608): B = 33969872334610 (mod 79164837199872), clock 43, endpoint 40397124269 + 94143178827 z. -/
def route942 : Chain :=
  ⟨⟨33969872334610, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33969872334610 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 3600048 (mod 8388608): B = 33974317248274 (mod 79164837199872), clock 43, endpoint 363621691604 + 847288609443 z. -/
def route943 : Chain :=
  ⟨⟨33974317248274, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33974317248274 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 3600059 (mod 8388608): B = 33974421057298 (mod 79164837199872), clock 43, endpoint 40402533629 + 94143178827 z. -/
def route944 : Chain :=
  ⟨⟨33974421057298, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33974421057298 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 3600061 (mod 8388608): B = 33974439931666 (mod 79164837199872), clock 43, endpoint 40402556075 + 94143178827 z. -/
def route945 : Chain :=
  ⟨⟨33974439931666, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33974439931666 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 3600128 (mod 8388608): B = 33975072222994 (mod 79164837199872), clock 43, endpoint 40403307998 + 94143178827 z. -/
def route946 : Chain :=
  ⟨⟨33975072222994, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33975072222994 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 3600353 (mod 8388608): B = 33977195589394 (mod 79164837199872), clock 43, endpoint 121217499344 + 282429536481 z. -/
def route947 : Chain :=
  ⟨⟨33977195589394, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33977195589394 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 3600546 (mod 8388608): B = 33979016965906 (mod 79164837199872), clock 43, endpoint 40407999104 + 94143178827 z. -/
def route948 : Chain :=
  ⟨⟨33979016965906, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33979016965906 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 3600704 (mod 8388608): B = 33980508040978 (mod 79164837199872), clock 43, endpoint 121229316893 + 282429536481 z. -/
def route949 : Chain :=
  ⟨⟨33980508040978, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33980508040978 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 3600720 (mod 8388608): B = 33980659035922 (mod 79164837199872), clock 43, endpoint 40409951861 + 94143178827 z. -/
def route950 : Chain :=
  ⟨⟨33980659035922, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33980659035922 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 3601127 (mod 8388608): B = 33984499969810 (mod 79164837199872), clock 43, endpoint 13471506506 + 31381059609 z. -/
def route951 : Chain :=
  ⟨⟨33984499969810, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33984499969810 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 3601138 (mod 8388608): B = 33984603778834 (mod 79164837199872), clock 43, endpoint 40414642967 + 94143178827 z. -/
def route952 : Chain :=
  ⟨⟨33984603778834, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33984603778834 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 3601885 (mod 8388608): B = 33991653355282 (mod 79164837199872), clock 43, endpoint 121269079064 + 282429536481 z. -/
def route953 : Chain :=
  ⟨⟨33991653355282, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33991653355282 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 3602163 (mod 8388608): B = 33994276892434 (mod 79164837199872), clock 43, endpoint 121278438830 + 282429536481 z. -/
def route954 : Chain :=
  ⟨⟨33994276892434, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33994276892434 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 3602209 (mod 8388608): B = 33994711002898 (mod 79164837199872), clock 43, endpoint 121279987568 + 282429536481 z. -/
def route955 : Chain :=
  ⟨⟨33994711002898, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33994711002898 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 3602496 (mod 8388608): B = 33997419474706 (mod 79164837199872), clock 43, endpoint 40429883450 + 94143178827 z. -/
def route956 : Chain :=
  ⟨⟨33997419474706, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33997419474706 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 3602633 (mod 8388608): B = 33998712368914 (mod 79164837199872), clock 43, endpoint 363882788687 + 847288609443 z. -/
def route957 : Chain :=
  ⟨⟨33998712368914, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33998712368914 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 3603357 (mod 8388608): B = 34005544890130 (mod 79164837199872), clock 43, endpoint 4493282915 + 10460353203 z. -/
def route958 : Chain :=
  ⟨⟨34005544890130, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34005544890130 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 3603456 (mod 8388608): B = 34006479171346 (mod 79164837199872), clock 43, endpoint 1091897746589 + 2541865828329 z. -/
def route959 : Chain :=
  ⟨⟨34006479171346, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34006479171346 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 3603463 (mod 8388608): B = 34006545231634 (mod 79164837199872), clock 43, endpoint 13480245281 + 31381059609 z. -/
def route960 : Chain :=
  ⟨⟨34006545231634, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34006545231634 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 3603470 (mod 8388608): B = 34006611291922 (mod 79164837199872), clock 43, endpoint 40440814400 + 94143178827 z. -/
def route961 : Chain :=
  ⟨⟨34006611291922, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34006611291922 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 3603502 (mod 8388608): B = 34006913281810 (mod 79164837199872), clock 43, endpoint 3275735055707 + 7625597484987 z. -/
def route962 : Chain :=
  ⟨⟨34006913281810, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34006913281810 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 3603890 (mod 8388608): B = 34010574909202 (mod 79164837199872), clock 43, endpoint 40445527952 + 94143178827 z. -/
def route963 : Chain :=
  ⟨⟨34010574909202, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34010574909202 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 3604054 (mod 8388608): B = 34012122607378 (mod 79164837199872), clock 43, endpoint 121342105442 + 282429536481 z. -/
def route964 : Chain :=
  ⟨⟨34012122607378, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34012122607378 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 3604112 (mod 8388608): B = 34012669964050 (mod 79164837199872), clock 43, endpoint 121344058199 + 282429536481 z. -/
def route965 : Chain :=
  ⟨⟨34012669964050, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34012669964050 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 3604370 (mod 8388608): B = 34015104757522 (mod 79164837199872), clock 43, endpoint 13483638290 + 31381059609 z. -/
def route966 : Chain :=
  ⟨⟨34015104757522, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34015104757522 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 3604759 (mod 8388608): B = 34018775822098 (mod 79164837199872), clock 43, endpoint 40455280514 + 94143178827 z. -/
def route967 : Chain :=
  ⟨⟨34018775822098, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34018775822098 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 3605344 (mod 8388608): B = 34024296574738 (mod 79164837199872), clock 43, endpoint 13487281940 + 31381059609 z. -/
def route968 : Chain :=
  ⟨⟨34024296574738, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34024296574738 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 3605353 (mod 8388608): B = 34024381509394 (mod 79164837199872), clock 43, endpoint 13487315609 + 31381059609 z. -/
def route969 : Chain :=
  ⟨⟨34024381509394, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34024381509394 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 3605388 (mod 8388608): B = 34024711810834 (mod 79164837199872), clock 43, endpoint 121387018853 + 282429536481 z. -/
def route970 : Chain :=
  ⟨⟨34024711810834, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34024711810834 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 3605614 (mod 8388608): B = 34026844614418 (mod 79164837199872), clock 43, endpoint 364183883615 + 847288609443 z. -/
def route971 : Chain :=
  ⟨⟨34026844614418, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34026844614418 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 3605943 (mod 8388608): B = 34029949447954 (mod 79164837199872), clock 43, endpoint 40468568240 + 94143178827 z. -/
def route972 : Chain :=
  ⟨⟨34029949447954, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34029949447954 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 3606116 (mod 8388608): B = 34031582080786 (mod 79164837199872), clock 43, endpoint 40470509774 + 94143178827 z. -/
def route973 : Chain :=
  ⟨⟨34031582080786, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34031582080786 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 3606723 (mod 8388608): B = 34037310451474 (mod 79164837199872), clock 43, endpoint 121431965933 + 282429536481 z. -/
def route974 : Chain :=
  ⟨⟨34037310451474, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34037310451474 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 3606742 (mod 8388608): B = 34037489757970 (mod 79164837199872), clock 43, endpoint 40477535210 + 94143178827 z. -/
def route975 : Chain :=
  ⟨⟨34037489757970, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34037489757970 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 3606745 (mod 8388608): B = 34037518069522 (mod 79164837199872), clock 43, endpoint 40477568879 + 94143178827 z. -/
def route976 : Chain :=
  ⟨⟨34037518069522, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34037518069522 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 3606767 (mod 8388608): B = 34037725687570 (mod 79164837199872), clock 43, endpoint 13492605260 + 31381059609 z. -/
def route977 : Chain :=
  ⟨⟨34037725687570, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34037725687570 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 3606852 (mod 8388608): B = 34038527848210 (mod 79164837199872), clock 43, endpoint 1092926782199 + 2541865828329 z. -/
def route978 : Chain :=
  ⟨⟨34038527848210, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34038527848210 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 3606857 (mod 8388608): B = 34038575034130 (mod 79164837199872), clock 43, endpoint 364309432424 + 847288609443 z. -/
def route979 : Chain :=
  ⟨⟨34038575034130, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34038575034130 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 3606932 (mod 8388608): B = 34039282822930 (mod 79164837199872), clock 43, endpoint 121439002592 + 282429536481 z. -/
def route980 : Chain :=
  ⟨⟨34039282822930, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34039282822930 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 3607273 (mod 8388608): B = 34042500902674 (mod 79164837199872), clock 43, endpoint 40483494488 + 94143178827 z. -/
def route981 : Chain :=
  ⟨⟨34042500902674, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34042500902674 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 3607428 (mod 8388608): B = 34043963666194 (mod 79164837199872), clock 43, endpoint 364367106092 + 847288609443 z. -/
def route982 : Chain :=
  ⟨⟨34043963666194, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34043963666194 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 3607722 (mod 8388608): B = 34046738198290 (mod 79164837199872), clock 43, endpoint 40488533498 + 94143178827 z. -/
def route983 : Chain :=
  ⟨⟨34046738198290, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34046738198290 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 3608063 (mod 8388608): B = 34049956278034 (mod 79164837199872), clock 43, endpoint 364431244061 + 847288609443 z. -/
def route984 : Chain :=
  ⟨⟨34049956278034, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34049956278034 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 3608171 (mod 8388608): B = 34050975493906 (mod 79164837199872), clock 43, endpoint 40493572508 + 94143178827 z. -/
def route985 : Chain :=
  ⟨⟨34050975493906, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34050975493906 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 3608190 (mod 8388608): B = 34051154800402 (mod 79164837199872), clock 43, endpoint 364444071653 + 847288609443 z. -/
def route986 : Chain :=
  ⟨⟨34051154800402, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34051154800402 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 3608534 (mod 8388608): B = 34054401191698 (mod 79164837199872), clock 43, endpoint 121492939088 + 282429536481 z. -/
def route987 : Chain :=
  ⟨⟨34054401191698, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34054401191698 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 3609206 (mod 8388608): B = 34060742979346 (mod 79164837199872), clock 43, endpoint 121515564134 + 282429536481 z. -/
def route988 : Chain :=
  ⟨⟨34060742979346, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34060742979346 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 3609423 (mod 8388608): B = 34062790848274 (mod 79164837199872), clock 43, endpoint 40507623380 + 94143178827 z. -/
def route989 : Chain :=
  ⟨⟨34062790848274, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34062790848274 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 3609684 (mod 8388608): B = 34065253953298 (mod 79164837199872), clock 43, endpoint 364594972634 + 847288609443 z. -/
def route990 : Chain :=
  ⟨⟨34065253953298, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34065253953298 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 3609787 (mod 8388608): B = 34066225983250 (mod 79164837199872), clock 43, endpoint 121535125373 + 282429536481 z. -/
def route991 : Chain :=
  ⟨⟨34066225983250, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34066225983250 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 3609794 (mod 8388608): B = 34066292043538 (mod 79164837199872), clock 43, endpoint 13503929006 + 31381059609 z. -/
def route992 : Chain :=
  ⟨⟨34066292043538, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34066292043538 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 3610195 (mod 8388608): B = 34070076354322 (mod 79164837199872), clock 43, endpoint 40516287338 + 94143178827 z. -/
def route993 : Chain :=
  ⟨⟨34070076354322, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34070076354322 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 3610388 (mod 8388608): B = 34071897730834 (mod 79164837199872), clock 43, endpoint 364666079924 + 847288609443 z. -/
def route994 : Chain :=
  ⟨⟨34071897730834, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34071897730834 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 3610633 (mod 8388608): B = 34074209840914 (mod 79164837199872), clock 43, endpoint 4502355878 + 10460353203 z. -/
def route995 : Chain :=
  ⟨⟨34074209840914, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34074209840914 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 3610738 (mod 8388608): B = 34075200745234 (mod 79164837199872), clock 43, endpoint 121567143854 + 282429536481 z. -/
def route996 : Chain :=
  ⟨⟨34075200745234, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34075200745234 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 3611225 (mod 8388608): B = 34079796653842 (mod 79164837199872), clock 43, endpoint 4503094085 + 10460353203 z. -/
def route997 : Chain :=
  ⟨⟨34079796653842, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34079796653842 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 3611515 (mod 8388608): B = 34082533437202 (mod 79164837199872), clock 43, endpoint 121593304064 + 282429536481 z. -/
def route998 : Chain :=
  ⟨⟨34082533437202, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34082533437202 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 3611569 (mod 8388608): B = 34083043045138 (mod 79164837199872), clock 43, endpoint 4503523043 + 10460353203 z. -/
def route999 : Chain :=
  ⟨⟨34083043045138, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34083043045138 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 3611683 (mod 8388608): B = 34084118884114 (mod 79164837199872), clock 43, endpoint 364796880977 + 847288609443 z. -/
def route1000 : Chain :=
  ⟨⟨34084118884114, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34084118884114 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 3611755 (mod 8388608): B = 34084798361362 (mod 79164837199872), clock 43, endpoint 40533794813 + 94143178827 z. -/
def route1001 : Chain :=
  ⟨⟨34084798361362, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34084798361362 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 3611933 (mod 8388608): B = 34086478180114 (mod 79164837199872), clock 43, endpoint 40535792462 + 94143178827 z. -/
def route1002 : Chain :=
  ⟨⟨34086478180114, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34086478180114 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 3612127 (mod 8388608): B = 34088308993810 (mod 79164837199872), clock 43, endpoint 13512656558 + 31381059609 z. -/
def route1003 : Chain :=
  ⟨⟨34088308993810, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34088308993810 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 3612143 (mod 8388608): B = 34088459988754 (mod 79164837199872), clock 43, endpoint 40538149238 + 94143178827 z. -/
def route1004 : Chain :=
  ⟨⟨34088459988754, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34088459988754 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 3612161 (mod 8388608): B = 34088629858066 (mod 79164837199872), clock 43, endpoint 4504261250 + 10460353203 z. -/
def route1005 : Chain :=
  ⟨⟨34088629858066, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34088629858066 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 3612304 (mod 8388608): B = 34089979375378 (mod 79164837199872), clock 43, endpoint 121619868293 + 282429536481 z. -/
def route1006 : Chain :=
  ⟨⟨34089979375378, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34089979375378 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 3613098 (mod 8388608): B = 34097472499474 (mod 79164837199872), clock 43, endpoint 121646600867 + 282429536481 z. -/
def route1007 : Chain :=
  ⟨⟨34097472499474, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34097472499474 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 3613217 (mod 8388608): B = 34098595524370 (mod 79164837199872), clock 43, endpoint 40550202461 + 94143178827 z. -/
def route1008 : Chain :=
  ⟨⟨34098595524370, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34098595524370 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 3613372 (mod 8388608): B = 34100058287890 (mod 79164837199872), clock 43, endpoint 121655825957 + 282429536481 z. -/
def route1009 : Chain :=
  ⟨⟨34100058287890, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34100058287890 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 3613426 (mod 8388608): B = 34100567895826 (mod 79164837199872), clock 43, endpoint 40552548014 + 94143178827 z. -/
def route1010 : Chain :=
  ⟨⟨34100567895826, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34100567895826 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 3613679 (mod 8388608): B = 34102955503378 (mod 79164837199872), clock 43, endpoint 13518462458 + 31381059609 z. -/
def route1011 : Chain :=
  ⟨⟨34102955503378, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34102955503378 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 3613833 (mod 8388608): B = 34104408829714 (mod 79164837199872), clock 43, endpoint 13519038557 + 31381059609 z. -/
def route1012 : Chain :=
  ⟨⟨34104408829714, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34104408829714 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 3614186 (mod 8388608): B = 34107740155666 (mod 79164837199872), clock 43, endpoint 13520359100 + 31381059609 z. -/
def route1013 : Chain :=
  ⟨⟨34107740155666, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34107740155666 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 3614296 (mod 8388608): B = 34108778245906 (mod 79164837199872), clock 43, endpoint 40562311799 + 94143178827 z. -/
def route1014 : Chain :=
  ⟨⟨34108778245906, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34108778245906 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 3614334 (mod 8388608): B = 34109136858898 (mod 79164837199872), clock 43, endpoint 1095193933094 + 2541865828329 z. -/
def route1015 : Chain :=
  ⟨⟨34109136858898, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34109136858898 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 3614463 (mod 8388608): B = 34110354255634 (mod 79164837199872), clock 43, endpoint 121692557990 + 282429536481 z. -/
def route1016 : Chain :=
  ⟨⟨34110354255634, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34110354255634 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 3614888 (mod 8388608): B = 34114365058834 (mod 79164837199872), clock 43, endpoint 40568955662 + 94143178827 z. -/
def route1017 : Chain :=
  ⟨⟨34114365058834, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34114365058834 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 3614915 (mod 8388608): B = 34114619862802 (mod 79164837199872), clock 43, endpoint 121707776027 + 282429536481 z. -/
def route1018 : Chain :=
  ⟨⟨34114619862802, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34114619862802 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 3615062 (mod 8388608): B = 34116007128850 (mod 79164837199872), clock 43, endpoint 40570908419 + 94143178827 z. -/
def route1019 : Chain :=
  ⟨⟨34116007128850, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34116007128850 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 3615065 (mod 8388608): B = 34116035440402 (mod 79164837199872), clock 43, endpoint 40570942088 + 94143178827 z. -/
def route1020 : Chain :=
  ⟨⟨34116035440402, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34116035440402 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 3615657 (mod 8388608): B = 34121622253330 (mod 79164837199872), clock 43, endpoint 40577585951 + 94143178827 z. -/
def route1021 : Chain :=
  ⟨⟨34121622253330, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34121622253330 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 3615936 (mod 8388608): B = 34124255227666 (mod 79164837199872), clock 43, endpoint 121742151284 + 282429536481 z. -/
def route1022 : Chain :=
  ⟨⟨34124255227666, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34124255227666 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 3615961 (mod 8388608): B = 34124491157266 (mod 79164837199872), clock 43, endpoint 4508999741 + 10460353203 z. -/
def route1023 : Chain :=
  ⟨⟨34124491157266, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34124491157266 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 3616168 (mod 8388608): B = 34126444654354 (mod 79164837199872), clock 43, endpoint 121749962312 + 282429536481 z. -/
def route1024 : Chain :=
  ⟨⟨34126444654354, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34126444654354 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 3616174 (mod 8388608): B = 34126501277458 (mod 79164837199872), clock 43, endpoint 365250492965 + 847288609443 z. -/
def route1025 : Chain :=
  ⟨⟨34126501277458, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34126501277458 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 3616201 (mod 8388608): B = 34126756081426 (mod 79164837199872), clock 43, endpoint 13527897041 + 31381059609 z. -/
def route1026 : Chain :=
  ⟨⟨34126756081426, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34126756081426 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 3616897 (mod 8388608): B = 34133324361490 (mod 79164837199872), clock 43, endpoint 4510166906 + 10460353203 z. -/
def route1027 : Chain :=
  ⟨⟨34133324361490, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34133324361490 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 3617143 (mod 8388608): B = 34135645908754 (mod 79164837199872), clock 43, endpoint 121782788831 + 282429536481 z. -/
def route1028 : Chain :=
  ⟨⟨34135645908754, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34135645908754 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 3617258 (mod 8388608): B = 34136731184914 (mod 79164837199872), clock 43, endpoint 40595553560 + 94143178827 z. -/
def route1029 : Chain :=
  ⟨⟨34136731184914, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34136731184914 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 3617340 (mod 8388608): B = 34137505034002 (mod 79164837199872), clock 43, endpoint 121789421471 + 282429536481 z. -/
def route1030 : Chain :=
  ⟨⟨34137505034002, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34137505034002 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 3617491 (mod 8388608): B = 34138930048786 (mod 79164837199872), clock 43, endpoint 121794505373 + 282429536481 z. -/
def route1031 : Chain :=
  ⟨⟨34138930048786, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34138930048786 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 3618253 (mod 8388608): B = 34146121182994 (mod 79164837199872), clock 43, endpoint 4511857799 + 10460353203 z. -/
def route1032 : Chain :=
  ⟨⟨34146121182994, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34146121182994 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 3618559 (mod 8388608): B = 34149008961298 (mod 79164837199872), clock 43, endpoint 121830463037 + 282429536481 z. -/
def route1033 : Chain :=
  ⟨⟨34149008961298, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34149008961298 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 3618686 (mod 8388608): B = 34150207483666 (mod 79164837199872), clock 43, endpoint 121834738901 + 282429536481 z. -/
def route1034 : Chain :=
  ⟨⟨34150207483666, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34150207483666 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 3619629 (mod 8388608): B = 34159106748178 (mod 79164837199872), clock 43, endpoint 40622162681 + 94143178827 z. -/
def route1035 : Chain :=
  ⟨⟨34159106748178, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34159106748178 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 3619954 (mod 8388608): B = 34162173832978 (mod 79164837199872), clock 43, endpoint 121877430212 + 282429536481 z. -/
def route1036 : Chain :=
  ⟨⟨34162173832978, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34162173832978 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 3620393 (mod 8388608): B = 34166316756754 (mod 79164837199872), clock 43, endpoint 40630736855 + 94143178827 z. -/
def route1037 : Chain :=
  ⟨⟨34166316756754, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34166316756754 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 3620657 (mod 8388608): B = 34168808173330 (mod 79164837199872), clock 43, endpoint 13544566553 + 31381059609 z. -/
def route1038 : Chain :=
  ⟨⟨34168808173330, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34168808173330 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 3620813 (mod 8388608): B = 34170280374034 (mod 79164837199872), clock 43, endpoint 40635450407 + 94143178827 z. -/
def route1039 : Chain :=
  ⟨⟨34170280374034, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34170280374034 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 3621231 (mod 8388608): B = 34174225116946 (mod 79164837199872), clock 43, endpoint 4515571280 + 10460353203 z. -/
def route1040 : Chain :=
  ⟨⟨34174225116946, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34174225116946 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 3621256 (mod 8388608): B = 34174461046546 (mod 79164837199872), clock 43, endpoint 365763798713 + 847288609443 z. -/
def route1041 : Chain :=
  ⟨⟨34174461046546, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34174461046546 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 3621389 (mod 8388608): B = 34175716192018 (mod 79164837199872), clock 43, endpoint 13547304902 + 31381059609 z. -/
def route1042 : Chain :=
  ⟨⟨34175716192018, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34175716192018 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 3622129 (mod 8388608): B = 34182699708178 (mod 79164837199872), clock 43, endpoint 40650219533 + 94143178827 z. -/
def route1043 : Chain :=
  ⟨⟨34182699708178, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34182699708178 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 3622153 (mod 8388608): B = 34182926200594 (mod 79164837199872), clock 43, endpoint 13550162960 + 31381059609 z. -/
def route1044 : Chain :=
  ⟨⟨34182926200594, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34182926200594 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 3622713 (mod 8388608): B = 34188211023634 (mod 79164837199872), clock 43, endpoint 13552257872 + 31381059609 z. -/
def route1045 : Chain :=
  ⟨⟨34188211023634, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34188211023634 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 3623659 (mod 8388608): B = 34197138599698 (mod 79164837199872), clock 43, endpoint 366006512945 + 847288609443 z. -/
def route1046 : Chain :=
  ⟨⟨34197138599698, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34197138599698 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 3624241 (mod 8388608): B = 34202631040786 (mod 79164837199872), clock 43, endpoint 13557973988 + 31381059609 z. -/
def route1047 : Chain :=
  ⟨⟨34202631040786, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34202631040786 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 3624322 (mod 8388608): B = 34203395452690 (mod 79164837199872), clock 43, endpoint 40674831005 + 94143178827 z. -/
def route1048 : Chain :=
  ⟨⟨34203395452690, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34203395452690 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 3624443 (mod 8388608): B = 34204537351954 (mod 79164837199872), clock 43, endpoint 366085700606 + 847288609443 z. -/
def route1049 : Chain :=
  ⟨⟨34204537351954, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34204537351954 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 3624720 (mod 8388608): B = 34207151451922 (mod 79164837199872), clock 43, endpoint 122037892967 + 282429536481 z. -/
def route1050 : Chain :=
  ⟨⟨34207151451922, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34207151451922 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 3624811 (mod 8388608): B = 34208010235666 (mod 79164837199872), clock 43, endpoint 40680318926 + 94143178827 z. -/
def route1051 : Chain :=
  ⟨⟨34208010235666, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34208010235666 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 3625088 (mod 8388608): B = 34210624335634 (mod 79164837199872), clock 43, endpoint 40683427625 + 94143178827 z. -/
def route1052 : Chain :=
  ⟨⟨34210624335634, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34210624335634 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 3625234 (mod 8388608): B = 34212002164498 (mod 79164837199872), clock 43, endpoint 40685066147 + 94143178827 z. -/
def route1053 : Chain :=
  ⟨⟨34212002164498, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34212002164498 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 3625927 (mod 8388608): B = 34218542133010 (mod 79164837199872), clock 43, endpoint 122078530514 + 282429536481 z. -/
def route1054 : Chain :=
  ⟨⟨34218542133010, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34218542133010 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 3626112 (mod 8388608): B = 34220288012050 (mod 79164837199872), clock 43, endpoint 1098762832217 + 2541865828329 z. -/
def route1055 : Chain :=
  ⟨⟨34220288012050, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34220288012050 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 3626141 (mod 8388608): B = 34220561690386 (mod 79164837199872), clock 43, endpoint 40695245174 + 94143178827 z. -/
def route1056 : Chain :=
  ⟨⟨34220561690386, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34220561690386 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 3626168 (mod 8388608): B = 34220816494354 (mod 79164837199872), clock 43, endpoint 4521727577 + 10460353203 z. -/
def route1057 : Chain :=
  ⟨⟨34220816494354, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34220816494354 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 3626368 (mod 8388608): B = 34222703931154 (mod 79164837199872), clock 43, endpoint 122093378201 + 282429536481 z. -/
def route1058 : Chain :=
  ⟨⟨34222703931154, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34222703931154 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 3626550 (mod 8388608): B = 34224421498642 (mod 79164837199872), clock 43, endpoint 40699835273 + 94143178827 z. -/
def route1059 : Chain :=
  ⟨⟨34224421498642, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34224421498642 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 3626692 (mod 8388608): B = 34225761578770 (mod 79164837199872), clock 43, endpoint 1098938580347 + 2541865828329 z. -/
def route1060 : Chain :=
  ⟨⟨34225761578770, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34225761578770 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 3627072 (mod 8388608): B = 34229347708690 (mod 79164837199872), clock 43, endpoint 40705693544 + 94143178827 z. -/
def route1061 : Chain :=
  ⟨⟨34229347708690, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34229347708690 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 3627133 (mod 8388608): B = 34229923376914 (mod 79164837199872), clock 43, endpoint 4522930904 + 10460353203 z. -/
def route1062 : Chain :=
  ⟨⟨34229923376914, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34229923376914 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 3627262 (mod 8388608): B = 34231140773650 (mod 79164837199872), clock 43, endpoint 122123477594 + 282429536481 z. -/
def route1063 : Chain :=
  ⟨⟨34231140773650, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34231140773650 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 3627482 (mod 8388608): B = 34233216954130 (mod 79164837199872), clock 43, endpoint 122130884603 + 282429536481 z. -/
def route1064 : Chain :=
  ⟨⟨34233216954130, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34233216954130 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 3627643 (mod 8388608): B = 34234736340754 (mod 79164837199872), clock 43, endpoint 366408915560 + 847288609443 z. -/
def route1065 : Chain :=
  ⟨⟨34234736340754, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34234736340754 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 3628672 (mod 8388608): B = 34244447203090 (mod 79164837199872), clock 43, endpoint 366512849372 + 847288609443 z. -/
def route1066 : Chain :=
  ⟨⟨34244447203090, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34244447203090 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 3628743 (mod 8388608): B = 34245117243154 (mod 79164837199872), clock 43, endpoint 40724446745 + 94143178827 z. -/
def route1067 : Chain :=
  ⟨⟨34245117243154, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34245117243154 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 3628931 (mod 8388608): B = 34246891433746 (mod 79164837199872), clock 43, endpoint 366539009579 + 847288609443 z. -/
def route1068 : Chain :=
  ⟨⟨34246891433746, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34246891433746 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 3629118 (mod 8388608): B = 34248656187154 (mod 79164837199872), clock 43, endpoint 122185965818 + 282429536481 z. -/
def route1069 : Chain :=
  ⟨⟨34248656187154, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34248656187154 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 3629225 (mod 8388608): B = 34249665965842 (mod 79164837199872), clock 43, endpoint 13576618703 + 31381059609 z. -/
def route1070 : Chain :=
  ⟨⟨34249665965842, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34249665965842 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 3629300 (mod 8388608): B = 34250373754642 (mod 79164837199872), clock 43, endpoint 40730697812 + 94143178827 z. -/
def route1071 : Chain :=
  ⟨⟨34250373754642, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34250373754642 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 3629417 (mod 8388608): B = 34251477905170 (mod 79164837199872), clock 43, endpoint 40732010873 + 94143178827 z. -/
def route1072 : Chain :=
  ⟨⟨34251477905170, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34251477905170 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 3629751 (mod 8388608): B = 34254629924626 (mod 79164837199872), clock 43, endpoint 366621833414 + 847288609443 z. -/
def route1073 : Chain :=
  ⟨⟨34254629924626, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34254629924626 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 3630055 (mod 8388608): B = 34257498828562 (mod 79164837199872), clock 43, endpoint 4526574554 + 10460353203 z. -/
def route1074 : Chain :=
  ⟨⟨34257498828562, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34257498828562 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 3630093 (mod 8388608): B = 34257857441554 (mod 79164837199872), clock 43, endpoint 4526621939 + 10460353203 z. -/
def route1075 : Chain :=
  ⟨⟨34257857441554, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34257857441554 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 3630232 (mod 8388608): B = 34259169210130 (mod 79164837199872), clock 43, endpoint 122223472220 + 282429536481 z. -/
def route1076 : Chain :=
  ⟨⟨34259169210130, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34259169210130 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 3630344 (mod 8388608): B = 34260226174738 (mod 79164837199872), clock 43, endpoint 40742414354 + 94143178827 z. -/
def route1077 : Chain :=
  ⟨⟨34260226174738, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34260226174738 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 3630903 (mod 8388608): B = 34265501560594 (mod 79164837199872), clock 43, endpoint 40748687867 + 94143178827 z. -/
def route1078 : Chain :=
  ⟨⟨34265501560594, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34265501560594 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 3631075 (mod 8388608): B = 34267124756242 (mod 79164837199872), clock 43, endpoint 40750618178 + 94143178827 z. -/
def route1079 : Chain :=
  ⟨⟨34267124756242, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34267124756242 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 3631230 (mod 8388608): B = 34268587519762 (mod 79164837199872), clock 43, endpoint 122257073108 + 282429536481 z. -/
def route1080 : Chain :=
  ⟨⟨34268587519762, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34268587519762 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 3631554 (mod 8388608): B = 34271645167378 (mod 79164837199872), clock 43, endpoint 4528443764 + 10460353203 z. -/
def route1081 : Chain :=
  ⟨⟨34271645167378, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34271645167378 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 3631676 (mod 8388608): B = 34272796503826 (mod 79164837199872), clock 43, endpoint 366816267407 + 847288609443 z. -/
def route1082 : Chain :=
  ⟨⟨34272796503826, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34272796503826 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 3632019 (mod 8388608): B = 34276033457938 (mod 79164837199872), clock 43, endpoint 122283637337 + 282429536481 z. -/
def route1083 : Chain :=
  ⟨⟨34276033457938, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34276033457938 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 3632064 (mod 8388608): B = 34276458131218 (mod 79164837199872), clock 43, endpoint 366855457220 + 847288609443 z. -/
def route1084 : Chain :=
  ⟨⟨34276458131218, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34276458131218 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 3632196 (mod 8388608): B = 34277703839506 (mod 79164837199872), clock 43, endpoint 1100606369510 + 2541865828329 z. -/
def route1085 : Chain :=
  ⟨⟨34277703839506, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34277703839506 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 3632379 (mod 8388608): B = 34279430844178 (mod 79164837199872), clock 43, endpoint 122295757898 + 282429536481 z. -/
def route1086 : Chain :=
  ⟨⟨34279430844178, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34279430844178 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 3632873 (mod 8388608): B = 34284092813074 (mod 79164837199872), clock 43, endpoint 122312390006 + 282429536481 z. -/
def route1087 : Chain :=
  ⟨⟨34284092813074, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34284092813074 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 3633026 (mod 8388608): B = 34285536702226 (mod 79164837199872), clock 43, endpoint 40772513747 + 94143178827 z. -/
def route1088 : Chain :=
  ⟨⟨34285536702226, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34285536702226 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 3633048 (mod 8388608): B = 34285744320274 (mod 79164837199872), clock 43, endpoint 13590920216 + 31381059609 z. -/
def route1089 : Chain :=
  ⟨⟨34285744320274, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34285744320274 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 3633112 (mod 8388608): B = 34286348300050 (mod 79164837199872), clock 43, endpoint 122320436708 + 282429536481 z. -/
def route1090 : Chain :=
  ⟨⟨34286348300050, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34286348300050 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 3633160 (mod 8388608): B = 34286801284882 (mod 79164837199872), clock 43, endpoint 122322052781 + 282429536481 z. -/
def route1091 : Chain :=
  ⟨⟨34286801284882, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34286801284882 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 3633234 (mod 8388608): B = 34287499636498 (mod 79164837199872), clock 43, endpoint 40774848077 + 94143178827 z. -/
def route1092 : Chain :=
  ⟨⟨34287499636498, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34287499636498 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 3633527 (mod 8388608): B = 34290264731410 (mod 79164837199872), clock 43, endpoint 1101009681173 + 2541865828329 z. -/
def route1093 : Chain :=
  ⟨⟨34290264731410, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34290264731410 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 3633543 (mod 8388608): B = 34290415726354 (mod 79164837199872), clock 43, endpoint 122334947711 + 282429536481 z. -/
def route1094 : Chain :=
  ⟨⟨34290415726354, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34290415726354 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 3633618 (mod 8388608): B = 34291123515154 (mod 79164837199872), clock 43, endpoint 40779157610 + 94143178827 z. -/
def route1095 : Chain :=
  ⟨⟨34291123515154, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34291123515154 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 3633826 (mod 8388608): B = 34293086449426 (mod 79164837199872), clock 43, endpoint 40781491940 + 94143178827 z. -/
def route1096 : Chain :=
  ⟨⟨34293086449426, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34293086449426 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 3634162 (mod 8388608): B = 34296257343250 (mod 79164837199872), clock 43, endpoint 13595087594 + 31381059609 z. -/
def route1097 : Chain :=
  ⟨⟨34296257343250, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34296257343250 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 3634171 (mod 8388608): B = 34296342277906 (mod 79164837199872), clock 43, endpoint 367068274067 + 847288609443 z. -/
def route1098 : Chain :=
  ⟨⟨34296342277906, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34296342277906 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 3634350 (mod 8388608): B = 34298031533842 (mod 79164837199872), clock 43, endpoint 40787372657 + 94143178827 z. -/
def route1099 : Chain :=
  ⟨⟨34298031533842, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34298031533842 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 3634735 (mod 8388608): B = 34301664849682 (mod 79164837199872), clock 43, endpoint 40791693413 + 94143178827 z. -/
def route1100 : Chain :=
  ⟨⟨34301664849682, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34301664849682 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 3634756 (mod 8388608): B = 34301863030546 (mod 79164837199872), clock 43, endpoint 367127361800 + 847288609443 z. -/
def route1101 : Chain :=
  ⟨⟨34301863030546, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34301863030546 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 3634835 (mod 8388608): B = 34302608568082 (mod 79164837199872), clock 43, endpoint 40792815686 + 94143178827 z. -/
def route1102 : Chain :=
  ⟨⟨34302608568082, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34302608568082 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 3635166 (mod 8388608): B = 34305732275986 (mod 79164837199872), clock 43, endpoint 367168773716 + 847288609443 z. -/
def route1103 : Chain :=
  ⟨⟨34305732275986, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34305732275986 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 3635454 (mod 8388608): B = 34308450184978 (mod 79164837199872), clock 43, endpoint 122399287688 + 282429536481 z. -/
def route1104 : Chain :=
  ⟨⟨34308450184978, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34308450184978 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 3636440 (mod 8388608): B = 34317755248402 (mod 79164837199872), clock 43, endpoint 122432484557 + 282429536481 z. -/
def route1105 : Chain :=
  ⟨⟨34317755248402, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34317755248402 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 3636568 (mod 8388608): B = 34318963207954 (mod 79164837199872), clock 43, endpoint 122436794090 + 282429536481 z. -/
def route1106 : Chain :=
  ⟨⟨34318963207954, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34318963207954 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 3636596 (mod 8388608): B = 34319227449106 (mod 79164837199872), clock 43, endpoint 367313210399 + 847288609443 z. -/
def route1107 : Chain :=
  ⟨⟨34319227449106, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34319227449106 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 3637159 (mod 8388608): B = 34324540583698 (mod 79164837199872), clock 43, endpoint 4535433038 + 10460353203 z. -/
def route1108 : Chain :=
  ⟨⟨34324540583698, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34324540583698 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 3637200 (mod 8388608): B = 34324927508242 (mod 79164837199872), clock 43, endpoint 367374217223 + 847288609443 z. -/
def route1109 : Chain :=
  ⟨⟨34324927508242, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34324927508242 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 3637392 (mod 8388608): B = 34326739447570 (mod 79164837199872), clock 43, endpoint 122464536707 + 282429536481 z. -/
def route1110 : Chain :=
  ⟨⟨34326739447570, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34326739447570 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 3637655 (mod 8388608): B = 34329221426962 (mod 79164837199872), clock 43, endpoint 40824463817 + 94143178827 z. -/
def route1111 : Chain :=
  ⟨⟨34329221426962, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34329221426962 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 3638177 (mod 8388608): B = 34334147637010 (mod 79164837199872), clock 43, endpoint 40830322088 + 94143178827 z. -/
def route1112 : Chain :=
  ⟨⟨34334147637010, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34334147637010 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 3638272 (mod 8388608): B = 34335044169490 (mod 79164837199872), clock 43, endpoint 367482494231 + 847288609443 z. -/
def route1113 : Chain :=
  ⟨⟨34335044169490, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34335044169490 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 3638653 (mod 8388608): B = 34338639736594 (mod 79164837199872), clock 43, endpoint 13611888038 + 31381059609 z. -/
def route1114 : Chain :=
  ⟨⟨34338639736594, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34338639736594 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 3638699 (mod 8388608): B = 34339073847058 (mod 79164837199872), clock 43, endpoint 40836180359 + 94143178827 z. -/
def route1115 : Chain :=
  ⟨⟨34339073847058, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34339073847058 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 3638820 (mod 8388608): B = 34340215746322 (mod 79164837199872), clock 43, endpoint 367537844792 + 847288609443 z. -/
def route1116 : Chain :=
  ⟨⟨34340215746322, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34340215746322 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 3639151 (mod 8388608): B = 34343339454226 (mod 79164837199872), clock 43, endpoint 1512639002 + 3486784401 z. -/
def route1117 : Chain :=
  ⟨⟨34343339454226, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34343339454226 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 3639223 (mod 8388608): B = 34344018931474 (mod 79164837199872), clock 43, endpoint 40842061076 + 94143178827 z. -/
def route1118 : Chain :=
  ⟨⟨34344018931474, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34344018931474 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 3639358 (mod 8388608): B = 34345292951314 (mod 79164837199872), clock 43, endpoint 367592185307 + 847288609443 z. -/
def route1119 : Chain :=
  ⟨⟨34345292951314, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34345292951314 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 3639455 (mod 8388608): B = 34346208358162 (mod 79164837199872), clock 43, endpoint 13614888251 + 31381059609 z. -/
def route1120 : Chain :=
  ⟨⟨34346208358162, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34346208358162 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 3639551 (mod 8388608): B = 34347114327826 (mod 79164837199872), clock 43, endpoint 122537226404 + 282429536481 z. -/
def route1121 : Chain :=
  ⟨⟨34347114327826, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34347114327826 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 3639585 (mod 8388608): B = 34347435192082 (mod 79164837199872), clock 43, endpoint 122538371123 + 282429536481 z. -/
def route1122 : Chain :=
  ⟨⟨34347435192082, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34347435192082 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 3639969 (mod 8388608): B = 34351059070738 (mod 79164837199872), clock 43, endpoint 367653899162 + 847288609443 z. -/
def route1123 : Chain :=
  ⟨⟨34351059070738, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34351059070738 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 3640047 (mod 8388608): B = 34351795171090 (mod 79164837199872), clock 43, endpoint 13617102872 + 31381059609 z. -/
def route1124 : Chain :=
  ⟨⟨34351795171090, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34351795171090 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 3640143 (mod 8388608): B = 34352701140754 (mod 79164837199872), clock 43, endpoint 122557157993 + 282429536481 z. -/
def route1125 : Chain :=
  ⟨⟨34352701140754, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34352701140754 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 3640231 (mod 8388608): B = 34353531612946 (mod 79164837199872), clock 43, endpoint 40853373599 + 94143178827 z. -/
def route1126 : Chain :=
  ⟨⟨34353531612946, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34353531612946 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 3640247 (mod 8388608): B = 34353682607890 (mod 79164837199872), clock 43, endpoint 122560659488 + 282429536481 z. -/
def route1127 : Chain :=
  ⟨⟨34353682607890, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34353682607890 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 3640463 (mod 8388608): B = 34355721039634 (mod 79164837199872), clock 43, endpoint 4539553031 + 10460353203 z. -/
def route1128 : Chain :=
  ⟨⟨34355721039634, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34355721039634 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 3640507 (mod 8388608): B = 34356136275730 (mod 79164837199872), clock 43, endpoint 367708239677 + 847288609443 z. -/
def route1129 : Chain :=
  ⟨⟨34356136275730, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34356136275730 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 3640650 (mod 8388608): B = 34357485793042 (mod 79164837199872), clock 43, endpoint 40858075928 + 94143178827 z. -/
def route1130 : Chain :=
  ⟨⟨34357485793042, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34357485793042 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 3640722 (mod 8388608): B = 34358165270290 (mod 79164837199872), clock 43, endpoint 40858883966 + 94143178827 z. -/
def route1131 : Chain :=
  ⟨⟨34358165270290, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34358165270290 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 3640875 (mod 8388608): B = 34359609159442 (mod 79164837199872), clock 43, endpoint 122581803134 + 282429536481 z. -/
def route1132 : Chain :=
  ⟨⟨34359609159442, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34359609159442 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 3641001 (mod 8388608): B = 34360798244626 (mod 79164837199872), clock 43, endpoint 122586045329 + 282429536481 z. -/
def route1133 : Chain :=
  ⟨⟨34360798244626, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34360798244626 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 3641047 (mod 8388608): B = 34361232355090 (mod 79164837199872), clock 43, endpoint 122587594067 + 282429536481 z. -/
def route1134 : Chain :=
  ⟨⟨34361232355090, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34361232355090 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 3641586 (mod 8388608): B = 34366318997266 (mod 79164837199872), clock 43, endpoint 367817223719 + 847288609443 z. -/
def route1135 : Chain :=
  ⟨⟨34366318997266, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34366318997266 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 3641693 (mod 8388608): B = 34367328775954 (mod 79164837199872), clock 43, endpoint 40869781247 + 94143178827 z. -/
def route1136 : Chain :=
  ⟨⟨34367328775954, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34367328775954 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 3641744 (mod 8388608): B = 34367810072338 (mod 79164837199872), clock 43, endpoint 122611060820 + 282429536481 z. -/
def route1137 : Chain :=
  ⟨⟨34367810072338, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34367810072338 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 3642111 (mod 8388608): B = 34371273518866 (mod 79164837199872), clock 43, endpoint 40874472353 + 94143178827 z. -/
def route1138 : Chain :=
  ⟨⟨34371273518866, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34371273518866 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 3642334 (mod 8388608): B = 34373378010898 (mod 79164837199872), clock 43, endpoint 1103678325641 + 2541865828329 z. -/
def route1139 : Chain :=
  ⟨⟨34373378010898, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34373378010898 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 3642352 (mod 8388608): B = 34373547880210 (mod 79164837199872), clock 43, endpoint 367894593299 + 847288609443 z. -/
def route1140 : Chain :=
  ⟨⟨34373547880210, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34373547880210 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 3642415 (mod 8388608): B = 34374142422802 (mod 79164837199872), clock 43, endpoint 13625961356 + 31381059609 z. -/
def route1141 : Chain :=
  ⟨⟨34374142422802, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34374142422802 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 3642633 (mod 8388608): B = 34376199728914 (mod 79164837199872), clock 43, endpoint 40880330624 + 94143178827 z. -/
def route1142 : Chain :=
  ⟨⟨34376199728914, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34376199728914 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 3642947 (mod 8388608): B = 34379163004690 (mod 79164837199872), clock 43, endpoint 367954691078 + 847288609443 z. -/
def route1143 : Chain :=
  ⟨⟨34379163004690, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34379163004690 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 3643087 (mod 8388608): B = 34380484210450 (mod 79164837199872), clock 43, endpoint 40885425749 + 94143178827 z. -/
def route1144 : Chain :=
  ⟨⟨34380484210450, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34380484210450 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 3643213 (mod 8388608): B = 34381673295634 (mod 79164837199872), clock 43, endpoint 4542982202 + 10460353203 z. -/
def route1145 : Chain :=
  ⟨⟨34381673295634, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34381673295634 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 3643606 (mod 8388608): B = 34385382108946 (mod 79164837199872), clock 43, endpoint 368021253161 + 847288609443 z. -/
def route1146 : Chain :=
  ⟨⟨34385382108946, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34385382108946 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 3643638 (mod 8388608): B = 34385684098834 (mod 79164837199872), clock 43, endpoint 122674828436 + 282429536481 z. -/
def route1147 : Chain :=
  ⟨⟨34385684098834, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34385684098834 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 3643666 (mod 8388608): B = 34385948339986 (mod 79164837199872), clock 43, endpoint 13630641239 + 31381059609 z. -/
def route1148 : Chain :=
  ⟨⟨34385948339986, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34385948339986 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 3643779 (mod 8388608): B = 34387014741778 (mod 79164837199872), clock 43, endpoint 368038726967 + 847288609443 z. -/
def route1149 : Chain :=
  ⟨⟨34387014741778, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34387014741778 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 3644015 (mod 8388608): B = 34389241917202 (mod 79164837199872), clock 43, endpoint 4543982273 + 10460353203 z. -/
def route1150 : Chain :=
  ⟨⟨34389241917202, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34389241917202 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 3645225 (mod 8388608): B = 34400660909842 (mod 79164837199872), clock 43, endpoint 122728259909 + 282429536481 z. -/
def route1151 : Chain :=
  ⟨⟨34400660909842, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34400660909842 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 3645328 (mod 8388608): B = 34401632939794 (mod 79164837199872), clock 43, endpoint 1104585549617 + 2541865828329 z. -/
def route1152 : Chain :=
  ⟨⟨34401632939794, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34401632939794 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 3645682 (mod 8388608): B = 34404973702930 (mod 79164837199872), clock 43, endpoint 368230938860 + 847288609443 z. -/
def route1153 : Chain :=
  ⟨⟨34404973702930, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34404973702930 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 3645758 (mod 8388608): B = 34405690928914 (mod 79164837199872), clock 43, endpoint 122746205072 + 282429536481 z. -/
def route1154 : Chain :=
  ⟨⟨34405690928914, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34405690928914 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 3646521 (mod 8388608): B = 34412891500306 (mod 79164837199872), clock 43, endpoint 13641321548 + 31381059609 z. -/
def route1155 : Chain :=
  ⟨⟨34412891500306, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34412891500306 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 3646791 (mod 8388608): B = 34415439539986 (mod 79164837199872), clock 43, endpoint 122780984348 + 282429536481 z. -/
def route1156 : Chain :=
  ⟨⟨34415439539986, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34415439539986 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 3647314 (mod 8388608): B = 34420375187218 (mod 79164837199872), clock 43, endpoint 122798592830 + 282429536481 z. -/
def route1157 : Chain :=
  ⟨⟨34420375187218, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34420375187218 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 3647539 (mod 8388608): B = 34422498553618 (mod 79164837199872), clock 43, endpoint 368418504539 + 847288609443 z. -/
def route1158 : Chain :=
  ⟨⟨34422498553618, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34422498553618 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 3647705 (mod 8388608): B = 34424065126162 (mod 79164837199872), clock 43, endpoint 13645750790 + 31381059609 z. -/
def route1159 : Chain :=
  ⟨⟨34424065126162, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34424065126162 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 3647777 (mod 8388608): B = 34424744603410 (mod 79164837199872), clock 43, endpoint 122814181217 + 282429536481 z. -/
def route1160 : Chain :=
  ⟨⟨34424744603410, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34424744603410 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 3647778 (mod 8388608): B = 34424754040594 (mod 79164837199872), clock 43, endpoint 13646023877 + 31381059609 z. -/
def route1161 : Chain :=
  ⟨⟨34424754040594, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34424754040594 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 3647810 (mod 8388608): B = 34425056030482 (mod 79164837199872), clock 43, endpoint 13646143586 + 31381059609 z. -/
def route1162 : Chain :=
  ⟨⟨34425056030482, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34425056030482 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 3648205 (mod 8388608): B = 34428783718162 (mod 79164837199872), clock 43, endpoint 40942863740 + 94143178827 z. -/
def route1163 : Chain :=
  ⟨⟨34428783718162, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34428783718162 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 3648619 (mod 8388608): B = 34432690712338 (mod 79164837199872), clock 43, endpoint 368527589588 + 847288609443 z. -/
def route1164 : Chain :=
  ⟨⟨34432690712338, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34432690712338 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 3648623 (mod 8388608): B = 34432728461074 (mod 79164837199872), clock 43, endpoint 40947554846 + 94143178827 z. -/
def route1165 : Chain :=
  ⟨⟨34432728461074, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34432728461074 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 3648797 (mod 8388608): B = 34434370531090 (mod 79164837199872), clock 43, endpoint 40949507603 + 94143178827 z. -/
def route1166 : Chain :=
  ⟨⟨34434370531090, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34434370531090 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 3649249 (mod 8388608): B = 34438636138258 (mod 79164837199872), clock 43, endpoint 40954580282 + 94143178827 z. -/
def route1167 : Chain :=
  ⟨⟨34438636138258, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34438636138258 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 3649631 (mod 8388608): B = 34442241142546 (mod 79164837199872), clock 43, endpoint 368629806323 + 847288609443 z. -/
def route1168 : Chain :=
  ⟨⟨34442241142546, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34442241142546 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 3649793 (mod 8388608): B = 34443769966354 (mod 79164837199872), clock 43, endpoint 13653561818 + 31381059609 z. -/
def route1169 : Chain :=
  ⟨⟨34443769966354, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34443769966354 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 3649869 (mod 8388608): B = 34444487192338 (mod 79164837199872), clock 43, endpoint 13653846128 + 31381059609 z. -/
def route1170 : Chain :=
  ⟨⟨34444487192338, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34444487192338 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 3650140 (mod 8388608): B = 34447044669202 (mod 79164837199872), clock 43, endpoint 13654859915 + 31381059609 z. -/
def route1171 : Chain :=
  ⟨⟨34447044669202, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34447044669202 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 3650466 (mod 8388608): B = 34450121191186 (mod 79164837199872), clock 43, endpoint 40968238358 + 94143178827 z. -/
def route1172 : Chain :=
  ⟨⟨34450121191186, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34450121191186 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 3651212 (mod 8388608): B = 34457161330450 (mod 79164837199872), clock 43, endpoint 122929831568 + 282429536481 z. -/
def route1173 : Chain :=
  ⟨⟨34457161330450, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34457161330450 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 3651929 (mod 8388608): B = 34463927791378 (mod 79164837199872), clock 43, endpoint 40984657229 + 94143178827 z. -/
def route1174 : Chain :=
  ⟨⟨34463927791378, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34463927791378 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 3652137 (mod 8388608): B = 34465890725650 (mod 79164837199872), clock 43, endpoint 40986991559 + 94143178827 z. -/
def route1175 : Chain :=
  ⟨⟨34465890725650, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34465890725650 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 3652169 (mod 8388608): B = 34466192715538 (mod 79164837199872), clock 43, endpoint 368886156176 + 847288609443 z. -/
def route1176 : Chain :=
  ⟨⟨34466192715538, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34466192715538 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 3652215 (mod 8388608): B = 34466626826002 (mod 79164837199872), clock 43, endpoint 368890802390 + 847288609443 z. -/
def route1177 : Chain :=
  ⟨⟨34466626826002, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34466626826002 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 3652488 (mod 8388608): B = 34469203177234 (mod 79164837199872), clock 43, endpoint 122972792222 + 282429536481 z. -/
def route1178 : Chain :=
  ⟨⟨34469203177234, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34469203177234 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 3653587 (mod 8388608): B = 34479574642450 (mod 79164837199872), clock 43, endpoint 13667754845 + 31381059609 z. -/
def route1179 : Chain :=
  ⟨⟨34479574642450, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34479574642450 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 3653718 (mod 8388608): B = 34480810913554 (mod 79164837199872), clock 43, endpoint 1107127837244 + 2541865828329 z. -/
def route1180 : Chain :=
  ⟨⟨34480810913554, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34480810913554 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 3654032 (mod 8388608): B = 34483774189330 (mod 79164837199872), clock 43, endpoint 123024775961 + 282429536481 z. -/
def route1181 : Chain :=
  ⟨⟨34483774189330, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34483774189330 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 3654043 (mod 8388608): B = 34483877998354 (mod 79164837199872), clock 43, endpoint 123025146311 + 282429536481 z. -/
def route1182 : Chain :=
  ⟨⟨34483877998354, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34483877998354 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 3654399 (mod 8388608): B = 34487237635858 (mod 79164837199872), clock 43, endpoint 41012377400 + 94143178827 z. -/
def route1183 : Chain :=
  ⟨⟨34487237635858, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34487237635858 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 3654771 (mod 8388608): B = 34490748268306 (mod 79164837199872), clock 43, endpoint 13672184087 + 31381059609 z. -/
def route1184 : Chain :=
  ⟨⟨34490748268306, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34490748268306 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 3655727 (mod 8388608): B = 34499770216210 (mod 79164837199872), clock 43, endpoint 1519528934 + 3486784401 z. -/
def route1185 : Chain :=
  ⟨⟨34499770216210, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34499770216210 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 3655812 (mod 8388608): B = 34500572376850 (mod 79164837199872), clock 43, endpoint 369254116199 + 847288609443 z. -/
def route1186 : Chain :=
  ⟨⟨34500572376850, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34500572376850 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 3655990 (mod 8388608): B = 34502252195602 (mod 79164837199872), clock 43, endpoint 13676744261 + 31381059609 z. -/
def route1187 : Chain :=
  ⟨⟨34502252195602, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34502252195602 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 3655998 (mod 8388608): B = 34502327693074 (mod 79164837199872), clock 43, endpoint 369272903069 + 847288609443 z. -/
def route1188 : Chain :=
  ⟨⟨34502327693074, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34502327693074 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 3656455 (mod 8388608): B = 34506640486162 (mod 79164837199872), clock 43, endpoint 41035451357 + 94143178827 z. -/
def route1189 : Chain :=
  ⟨⟨34506640486162, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34506640486162 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 3656555 (mod 8388608): B = 34507584204562 (mod 79164837199872), clock 43, endpoint 369329162672 + 847288609443 z. -/
def route1190 : Chain :=
  ⟨⟨34507584204562, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34507584204562 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 3656564 (mod 8388608): B = 34507669139218 (mod 79164837199872), clock 43, endpoint 1107990215138 + 2541865828329 z. -/
def route1191 : Chain :=
  ⟨⟨34507669139218, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34507669139218 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 3656692 (mod 8388608): B = 34508877098770 (mod 79164837199872), clock 43, endpoint 1108029000932 + 2541865828329 z. -/
def route1192 : Chain :=
  ⟨⟨34508877098770, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34508877098770 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 3656752 (mod 8388608): B = 34509443329810 (mod 79164837199872), clock 43, endpoint 369349060592 + 847288609443 z. -/
def route1193 : Chain :=
  ⟨⟨34509443329810, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34509443329810 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 3656764 (mod 8388608): B = 34509556576018 (mod 79164837199872), clock 43, endpoint 369350272649 + 847288609443 z. -/
def route1194 : Chain :=
  ⟨⟨34509556576018, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34509556576018 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 3657147 (mod 8388608): B = 34513171017490 (mod 79164837199872), clock 43, endpoint 369388957439 + 847288609443 z. -/
def route1195 : Chain :=
  ⟨⟨34513171017490, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34513171017490 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 3657920 (mod 8388608): B = 34520465960722 (mod 79164837199872), clock 43, endpoint 369467034050 + 847288609443 z. -/
def route1196 : Chain :=
  ⟨⟨34520465960722, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34520465960722 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 3658003 (mod 8388608): B = 34521249246994 (mod 79164837199872), clock 43, endpoint 1108426252313 + 2541865828329 z. -/
def route1197 : Chain :=
  ⟨⟨34521249246994, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34521249246994 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 3658185 (mod 8388608): B = 34522966814482 (mod 79164837199872), clock 43, endpoint 4561651856 + 10460353203 z. -/
def route1198 : Chain :=
  ⟨⟨34522966814482, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34522966814482 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 3658194 (mod 8388608): B = 34523051749138 (mod 79164837199872), clock 43, endpoint 41054967704 + 94143178827 z. -/
def route1199 : Chain :=
  ⟨⟨34523051749138, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34523051749138 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 3658367 (mod 8388608): B = 34524684381970 (mod 79164837199872), clock 43, endpoint 13685636414 + 31381059609 z. -/
def route1200 : Chain :=
  ⟨⟨34524684381970, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34524684381970 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 3658464 (mod 8388608): B = 34525599788818 (mod 79164837199872), clock 43, endpoint 123173993531 + 282429536481 z. -/
def route1201 : Chain :=
  ⟨⟨34525599788818, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34525599788818 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 3659230 (mod 8388608): B = 34532828671762 (mod 79164837199872), clock 43, endpoint 123199783391 + 282429536481 z. -/
def route1202 : Chain :=
  ⟨⟨34532828671762, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34532828671762 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 3659265 (mod 8388608): B = 34533158973202 (mod 79164837199872), clock 43, endpoint 13688995754 + 31381059609 z. -/
def route1203 : Chain :=
  ⟨⟨34533158973202, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34533158973202 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 3659752 (mod 8388608): B = 34537754881810 (mod 79164837199872), clock 43, endpoint 123217358204 + 282429536481 z. -/
def route1204 : Chain :=
  ⟨⟨34537754881810, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34537754881810 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 3660194 (mod 8388608): B = 34541926117138 (mod 79164837199872), clock 43, endpoint 123232239560 + 282429536481 z. -/
def route1205 : Chain :=
  ⟨⟨34541926117138, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34541926117138 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 3660412 (mod 8388608): B = 34543983423250 (mod 79164837199872), clock 43, endpoint 369718737695 + 847288609443 z. -/
def route1206 : Chain :=
  ⟨⟨34543983423250, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34543983423250 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 3660663 (mod 8388608): B = 34546352156434 (mod 79164837199872), clock 43, endpoint 369744089870 + 847288609443 z. -/
def route1207 : Chain :=
  ⟨⟨34546352156434, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34546352156434 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 3660988 (mod 8388608): B = 34549419241234 (mod 79164837199872), clock 43, endpoint 1109330749160 + 2541865828329 z. -/
def route1208 : Chain :=
  ⟨⟨34549419241234, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34549419241234 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 3661040 (mod 8388608): B = 34549909974802 (mod 79164837199872), clock 43, endpoint 123260722877 + 282429536481 z. -/
def route1209 : Chain :=
  ⟨⟨34549909974802, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34549909974802 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 3661076 (mod 8388608): B = 34550249713426 (mod 79164837199872), clock 43, endpoint 369785804798 + 847288609443 z. -/
def route1210 : Chain :=
  ⟨⟨34550249713426, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34550249713426 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 3661643 (mod 8388608): B = 34555600596754 (mod 79164837199872), clock 43, endpoint 41093674940 + 94143178827 z. -/
def route1211 : Chain :=
  ⟨⟨34555600596754, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34555600596754 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 3661680 (mod 8388608): B = 34555949772562 (mod 79164837199872), clock 43, endpoint 1109540434862 + 2541865828329 z. -/
def route1212 : Chain :=
  ⟨⟨34555949772562, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34555949772562 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 3661918 (mod 8388608): B = 34558195822354 (mod 79164837199872), clock 43, endpoint 41096761193 + 94143178827 z. -/
def route1213 : Chain :=
  ⟨⟨34558195822354, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34558195822354 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 3662464 (mod 8388608): B = 34563348524818 (mod 79164837199872), clock 43, endpoint 13700962937 + 31381059609 z. -/
def route1214 : Chain :=
  ⟨⟨34563348524818, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34563348524818 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 3662827 (mod 8388608): B = 34566774222610 (mod 79164837199872), clock 43, endpoint 41106962666 + 94143178827 z. -/
def route1215 : Chain :=
  ⟨⟨34566774222610, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34566774222610 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 3662839 (mod 8388608): B = 34566887468818 (mod 79164837199872), clock 43, endpoint 123321292013 + 282429536481 z. -/
def route1216 : Chain :=
  ⟨⟨34566887468818, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34566887468818 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 3663067 (mod 8388608): B = 34569039146770 (mod 79164837199872), clock 43, endpoint 41109656123 + 94143178827 z. -/
def route1217 : Chain :=
  ⟨⟨34569039146770, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34569039146770 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 3663247 (mod 8388608): B = 34570737839890 (mod 79164837199872), clock 43, endpoint 41111676218 + 94143178827 z. -/
def route1218 : Chain :=
  ⟨⟨34570737839890, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34570737839890 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 3663665 (mod 8388608): B = 34574682582802 (mod 79164837199872), clock 43, endpoint 4568485259 + 10460353203 z. -/
def route1219 : Chain :=
  ⟨⟨34574682582802, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34574682582802 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 3663812 (mod 8388608): B = 34576069848850 (mod 79164837199872), clock 43, endpoint 370062153584 + 847288609443 z. -/
def route1220 : Chain :=
  ⟨⟨34576069848850, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34576069848850 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 3664699 (mod 8388608): B = 34584440631058 (mod 79164837199872), clock 43, endpoint 123383914910 + 282429536481 z. -/
def route1221 : Chain :=
  ⟨⟨34584440631058, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34584440631058 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 3665023 (mod 8388608): B = 34587498278674 (mod 79164837199872), clock 43, endpoint 41131607807 + 94143178827 z. -/
def route1222 : Chain :=
  ⟨⟨34587498278674, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34587498278674 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 3665319 (mod 8388608): B = 34590291685138 (mod 79164837199872), clock 43, endpoint 13711643246 + 31381059609 z. -/
def route1223 : Chain :=
  ⟨⟨34590291685138, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34590291685138 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 3665852 (mod 8388608): B = 34595321704210 (mod 79164837199872), clock 43, endpoint 41140911458 + 94143178827 z. -/
def route1224 : Chain :=
  ⟨⟨34595321704210, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34595321704210 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 3665879 (mod 8388608): B = 34595576508178 (mod 79164837199872), clock 43, endpoint 123423643415 + 282429536481 z. -/
def route1225 : Chain :=
  ⟨⟨34595576508178, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34595576508178 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 3665949 (mod 8388608): B = 34596237111058 (mod 79164837199872), clock 43, endpoint 13714000022 + 31381059609 z. -/
def route1226 : Chain :=
  ⟨⟨34596237111058, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34596237111058 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 3665972 (mod 8388608): B = 34596454166290 (mod 79164837199872), clock 43, endpoint 123426774560 + 282429536481 z. -/
def route1227 : Chain :=
  ⟨⟨34596454166290, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34596454166290 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 3666955 (mod 8388608): B = 34605730918162 (mod 79164837199872), clock 43, endpoint 13717763381 + 31381059609 z. -/
def route1228 : Chain :=
  ⟨⟨34605730918162, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34605730918162 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 3667133 (mod 8388608): B = 34607410736914 (mod 79164837199872), clock 43, endpoint 13718429264 + 31381059609 z. -/
def route1229 : Chain :=
  ⟨⟨34607410736914, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34607410736914 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 3667609 (mod 8388608): B = 34611902836498 (mod 79164837199872), clock 43, endpoint 123481889444 + 282429536481 z. -/
def route1230 : Chain :=
  ⟨⟨34611902836498, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34611902836498 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 3668139 (mod 8388608): B = 34616904544018 (mod 79164837199872), clock 43, endpoint 13722192623 + 31381059609 z. -/
def route1231 : Chain :=
  ⟨⟨34616904544018, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34616904544018 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 3668393 (mod 8388608): B = 34619301588754 (mod 79164837199872), clock 43, endpoint 13723142816 + 31381059609 z. -/
def route1232 : Chain :=
  ⟨⟨34619301588754, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34619301588754 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 3668855 (mod 8388608): B = 34623661567762 (mod 79164837199872), clock 43, endpoint 370571520152 + 847288609443 z. -/
def route1233 : Chain :=
  ⟨⟨34623661567762, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34623661567762 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 3669218 (mod 8388608): B = 34627087265554 (mod 79164837199872), clock 43, endpoint 13726229069 + 31381059609 z. -/
def route1234 : Chain :=
  ⟨⟨34627087265554, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34627087265554 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 3669769 (mod 8388608): B = 34632287153938 (mod 79164837199872), clock 43, endpoint 123554612810 + 282429536481 z. -/
def route1235 : Chain :=
  ⟨⟨34632287153938, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34632287153938 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 3669949 (mod 8388608): B = 34633985847058 (mod 79164837199872), clock 43, endpoint 4576321226 + 10460353203 z. -/
def route1236 : Chain :=
  ⟨⟨34633985847058, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34633985847058 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 3670415 (mod 8388608): B = 34638383574802 (mod 79164837199872), clock 43, endpoint 41192120828 + 94143178827 z. -/
def route1237 : Chain :=
  ⟨⟨34638383574802, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34638383574802 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 3670487 (mod 8388608): B = 34639063052050 (mod 79164837199872), clock 43, endpoint 370736359778 + 847288609443 z. -/
def route1238 : Chain :=
  ⟨⟨34639063052050, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34639063052050 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 3670527 (mod 8388608): B = 34639440539410 (mod 79164837199872), clock 43, endpoint 370740399965 + 847288609443 z. -/
def route1239 : Chain :=
  ⟨⟨34639440539410, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34639440539410 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 3670541 (mod 8388608): B = 34639572659986 (mod 79164837199872), clock 43, endpoint 4577059433 + 10460353203 z. -/
def route1240 : Chain :=
  ⟨⟨34639572659986, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34639572659986 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 3671281 (mod 8388608): B = 34646556176146 (mod 79164837199872), clock 43, endpoint 370816557491 + 847288609443 z. -/
def route1241 : Chain :=
  ⟨⟨34646556176146, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34646556176146 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 3671308 (mod 8388608): B = 34646810980114 (mod 79164837199872), clock 43, endpoint 370819284614 + 847288609443 z. -/
def route1242 : Chain :=
  ⟨⟨34646810980114, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34646810980114 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 3671389 (mod 8388608): B = 34647575392018 (mod 79164837199872), clock 43, endpoint 41203051778 + 94143178827 z. -/
def route1243 : Chain :=
  ⟨⟨34647575392018, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34647575392018 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 3671453 (mod 8388608): B = 34648179371794 (mod 79164837199872), clock 43, endpoint 123611310098 + 282429536481 z. -/
def route1244 : Chain :=
  ⟨⟨34648179371794, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34648179371794 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 3671507 (mod 8388608): B = 34648688979730 (mod 79164837199872), clock 43, endpoint 123613128182 + 282429536481 z. -/
def route1245 : Chain :=
  ⟨⟨34648688979730, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34648688979730 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 3671751 (mod 8388608): B = 34650991652626 (mod 79164837199872), clock 43, endpoint 123621343229 + 282429536481 z. -/
def route1246 : Chain :=
  ⟨⟨34650991652626, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34650991652626 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 3671851 (mod 8388608): B = 34651935371026 (mod 79164837199872), clock 43, endpoint 41208236684 + 94143178827 z. -/
def route1247 : Chain :=
  ⟨⟨34651935371026, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34651935371026 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 3672204 (mod 8388608): B = 34655266696978 (mod 79164837199872), clock 43, endpoint 123636594935 + 282429536481 z. -/
def route1248 : Chain :=
  ⟨⟨34655266696978, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34655266696978 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 3672446 (mod 8388608): B = 34657550495506 (mod 79164837199872), clock 43, endpoint 1112802683798 + 2541865828329 z. -/
def route1249 : Chain :=
  ⟨⟨34657550495506, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34657550495506 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 3672595 (mod 8388608): B = 34658956635922 (mod 79164837199872), clock 43, endpoint 370949277629 + 847288609443 z. -/
def route1250 : Chain :=
  ⟨⟨34658956635922, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34658956635922 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 3672686 (mod 8388608): B = 34659815419666 (mod 79164837199872), clock 43, endpoint 1112875407161 + 2541865828329 z. -/
def route1251 : Chain :=
  ⟨⟨34659815419666, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34659815419666 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 3673186 (mod 8388608): B = 34664534011666 (mod 79164837199872), clock 43, endpoint 4580357672 + 10460353203 z. -/
def route1252 : Chain :=
  ⟨⟨34664534011666, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34664534011666 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 3673352 (mod 8388608): B = 34666100584210 (mod 79164837199872), clock 43, endpoint 123675246056 + 282429536481 z. -/
def route1253 : Chain :=
  ⟨⟨34666100584210, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34666100584210 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 3673650 (mod 8388608): B = 34668912865042 (mod 79164837199872), clock 43, endpoint 41228426396 + 94143178827 z. -/
def route1254 : Chain :=
  ⟨⟨34668912865042, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34668912865042 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 3673732 (mod 8388608): B = 34669686714130 (mod 79164837199872), clock 43, endpoint 371064119942 + 847288609443 z. -/
def route1255 : Chain :=
  ⟨⟨34669686714130, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34669686714130 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 3673930 (mod 8388608): B = 34671555276562 (mod 79164837199872), clock 43, endpoint 4581285419 + 10460353203 z. -/
def route1256 : Chain :=
  ⟨⟨34671555276562, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34671555276562 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 3673944 (mod 8388608): B = 34671687397138 (mod 79164837199872), clock 43, endpoint 123695177645 + 282429536481 z. -/
def route1257 : Chain :=
  ⟨⟨34671687397138, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34671687397138 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 3674083 (mod 8388608): B = 34672999165714 (mod 79164837199872), clock 43, endpoint 123699857528 + 282429536481 z. -/
def route1258 : Chain :=
  ⟨⟨34672999165714, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34672999165714 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 3674164 (mod 8388608): B = 34673763577618 (mod 79164837199872), clock 43, endpoint 123702584654 + 282429536481 z. -/
def route1259 : Chain :=
  ⟨⟨34673763577618, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34673763577618 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 3674190 (mod 8388608): B = 34674008944402 (mod 79164837199872), clock 43, endpoint 123703460030 + 282429536481 z. -/
def route1260 : Chain :=
  ⟨⟨34674008944402, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34674008944402 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 3674303 (mod 8388608): B = 34675075346194 (mod 79164837199872), clock 43, endpoint 4581750539 + 10460353203 z. -/
def route1261 : Chain :=
  ⟨⟨34675075346194, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34675075346194 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 3674791 (mod 8388608): B = 34679680691986 (mod 79164837199872), clock 43, endpoint 13747077182 + 31381059609 z. -/
def route1262 : Chain :=
  ⟨⟨34679680691986, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34679680691986 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 3675007 (mod 8388608): B = 34681719123730 (mod 79164837199872), clock 43, endpoint 41243655656 + 94143178827 z. -/
def route1263 : Chain :=
  ⟨⟨34681719123730, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34681719123730 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 3675251 (mod 8388608): B = 34684021796626 (mod 79164837199872), clock 43, endpoint 41246394005 + 94143178827 z. -/
def route1264 : Chain :=
  ⟨⟨34684021796626, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34684021796626 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 3675376 (mod 8388608): B = 34685201444626 (mod 79164837199872), clock 43, endpoint 371230171625 + 847288609443 z. -/
def route1265 : Chain :=
  ⟨⟨34685201444626, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34685201444626 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 3675425 (mod 8388608): B = 34685663866642 (mod 79164837199872), clock 43, endpoint 41248346762 + 94143178827 z. -/
def route1266 : Chain :=
  ⟨⟨34685663866642, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34685663866642 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 3675667 (mod 8388608): B = 34687947665170 (mod 79164837199872), clock 43, endpoint 371259563987 + 847288609443 z. -/
def route1267 : Chain :=
  ⟨⟨34687947665170, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34687947665170 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 3675705 (mod 8388608): B = 34688306278162 (mod 79164837199872), clock 43, endpoint 41251489130 + 94143178827 z. -/
def route1268 : Chain :=
  ⟨⟨34688306278162, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34688306278162 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 3676157 (mod 8388608): B = 34692571885330 (mod 79164837199872), clock 43, endpoint 371309056283 + 847288609443 z. -/
def route1269 : Chain :=
  ⟨⟨34692571885330, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34692571885330 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 3676504 (mod 8388608): B = 34695846588178 (mod 79164837199872), clock 43, endpoint 41260456100 + 94143178827 z. -/
def route1270 : Chain :=
  ⟨⟨34695846588178, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34695846588178 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 3676542 (mod 8388608): B = 34696205201170 (mod 79164837199872), clock 43, endpoint 1114043829221 + 2541865828329 z. -/
def route1271 : Chain :=
  ⟨⟨34696205201170, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34696205201170 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 3677191 (mod 8388608): B = 34702329933586 (mod 79164837199872), clock 43, endpoint 13756055375 + 31381059609 z. -/
def route1272 : Chain :=
  ⟨⟨34702329933586, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34702329933586 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 3677263 (mod 8388608): B = 34703009410834 (mod 79164837199872), clock 43, endpoint 123806922482 + 282429536481 z. -/
def route1273 : Chain :=
  ⟨⟨34703009410834, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34703009410834 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 3677459 (mod 8388608): B = 34704859098898 (mod 79164837199872), clock 43, endpoint 1114321693079 + 2541865828329 z. -/
def route1274 : Chain :=
  ⟨⟨34704859098898, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34704859098898 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 3677479 (mod 8388608): B = 34705047842578 (mod 79164837199872), clock 43, endpoint 41271398273 + 94143178827 z. -/
def route1275 : Chain :=
  ⟨⟨34705047842578, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34705047842578 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 3677514 (mod 8388608): B = 34705378144018 (mod 79164837199872), clock 43, endpoint 41271791069 + 94143178827 z. -/
def route1276 : Chain :=
  ⟨⟨34705378144018, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34705378144018 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 3677866 (mod 8388608): B = 34708700032786 (mod 79164837199872), clock 43, endpoint 41275741475 + 94143178827 z. -/
def route1277 : Chain :=
  ⟨⟨34708700032786, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34708700032786 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 3678004 (mod 8388608): B = 34710002364178 (mod 79164837199872), clock 43, endpoint 1114486835717 + 2541865828329 z. -/
def route1278 : Chain :=
  ⟨⟨34710002364178, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34710002364178 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 3678593 (mod 8388608): B = 34715560865554 (mod 79164837199872), clock 43, endpoint 41283900407 + 94143178827 z. -/
def route1279 : Chain :=
  ⟨⟨34715560865554, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34715560865554 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 3678718 (mod 8388608): B = 34716740513554 (mod 79164837199872), clock 43, endpoint 371567729243 + 847288609443 z. -/
def route1280 : Chain :=
  ⟨⟨34716740513554, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34716740513554 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 3678939 (mod 8388608): B = 34718826131218 (mod 79164837199872), clock 43, endpoint 371590051277 + 847288609443 z. -/
def route1281 : Chain :=
  ⟨⟨34718826131218, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34718826131218 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 3679193 (mod 8388608): B = 34721223175954 (mod 79164837199872), clock 43, endpoint 41290634054 + 94143178827 z. -/
def route1282 : Chain :=
  ⟨⟨34721223175954, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34721223175954 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 3679327 (mod 8388608): B = 34722487758610 (mod 79164837199872), clock 43, endpoint 41292137900 + 94143178827 z. -/
def route1283 : Chain :=
  ⟨⟨34722487758610, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34722487758610 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 3679533 (mod 8388608): B = 34724431818514 (mod 79164837199872), clock 43, endpoint 41294449784 + 94143178827 z. -/
def route1284 : Chain :=
  ⟨⟨34724431818514, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34724431818514 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 3679593 (mod 8388608): B = 34724998049554 (mod 79164837199872), clock 43, endpoint 4588347017 + 10460353203 z. -/
def route1285 : Chain :=
  ⟨⟨34724998049554, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34724998049554 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 3679631 (mod 8388608): B = 34725356662546 (mod 79164837199872), clock 43, endpoint 4588394402 + 10460353203 z. -/
def route1286 : Chain :=
  ⟨⟨34725356662546, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34725356662546 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 3679699 (mod 8388608): B = 34725998391058 (mod 79164837199872), clock 43, endpoint 123888938276 + 282429536481 z. -/
def route1287 : Chain :=
  ⟨⟨34725998391058, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34725998391058 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 3679844 (mod 8388608): B = 34727366782738 (mod 79164837199872), clock 43, endpoint 371681460506 + 847288609443 z. -/
def route1288 : Chain :=
  ⟨⟨34727366782738, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34727366782738 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 3680666 (mod 8388608): B = 34735124147986 (mod 79164837199872), clock 43, endpoint 123921495449 + 282429536481 z. -/
def route1289 : Chain :=
  ⟨⟨34735124147986, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34735124147986 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 3680683 (mod 8388608): B = 34735284580114 (mod 79164837199872), clock 43, endpoint 41307355937 + 94143178827 z. -/
def route1290 : Chain :=
  ⟨⟨34735284580114, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34735284580114 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 3680766 (mod 8388608): B = 34736067866386 (mod 79164837199872), clock 43, endpoint 1115323760441 + 2541865828329 z. -/
def route1291 : Chain :=
  ⟨⟨34736067866386, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34736067866386 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 3681672 (mod 8388608): B = 34744617955090 (mod 79164837199872), clock 43, endpoint 123955365683 + 282429536481 z. -/
def route1292 : Chain :=
  ⟨⟨34744617955090, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34744617955090 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 3681695 (mod 8388608): B = 34744835010322 (mod 79164837199872), clock 43, endpoint 41318713352 + 94143178827 z. -/
def route1293 : Chain :=
  ⟨⟨34744835010322, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34744835010322 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 3681903 (mod 8388608): B = 34746797944594 (mod 79164837199872), clock 43, endpoint 4591227521 + 10460353203 z. -/
def route1294 : Chain :=
  ⟨⟨34746797944594, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34746797944594 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 3682345 (mod 8388608): B = 34750969179922 (mod 79164837199872), clock 43, endpoint 123978024398 + 282429536481 z. -/
def route1295 : Chain :=
  ⟨⟨34750969179922, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34750969179922 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 3682422 (mod 8388608): B = 34751695843090 (mod 79164837199872), clock 43, endpoint 41326872284 + 94143178827 z. -/
def route1296 : Chain :=
  ⟨⟨34751695843090, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34751695843090 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 3682838 (mod 8388608): B = 34755621711634 (mod 79164837199872), clock 43, endpoint 371983868498 + 847288609443 z. -/
def route1297 : Chain :=
  ⟨⟨34755621711634, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34755621711634 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 3683242 (mod 8388608): B = 34759434333970 (mod 79164837199872), clock 43, endpoint 124008224798 + 282429536481 z. -/
def route1298 : Chain :=
  ⟨⟨34759434333970, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34759434333970 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 3683293 (mod 8388608): B = 34759915630354 (mod 79164837199872), clock 43, endpoint 41336647292 + 94143178827 z. -/
def route1299 : Chain :=
  ⟨⟨34759915630354, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34759915630354 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 3683571 (mod 8388608): B = 34762539167506 (mod 79164837199872), clock 43, endpoint 41339767214 + 94143178827 z. -/
def route1300 : Chain :=
  ⟨⟨34762539167506, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34762539167506 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 3683887 (mod 8388608): B = 34765521317650 (mod 79164837199872), clock 43, endpoint 41343313601 + 94143178827 z. -/
def route1301 : Chain :=
  ⟨⟨34765521317650, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34765521317650 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 3684063 (mod 8388608): B = 34767182262034 (mod 79164837199872), clock 43, endpoint 41345288804 + 94143178827 z. -/
def route1302 : Chain :=
  ⟨⟨34767182262034, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34767182262034 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 3684155 (mod 8388608): B = 34768050482962 (mod 79164837199872), clock 43, endpoint 124038963884 + 282429536481 z. -/
def route1303 : Chain :=
  ⟨⟨34768050482962, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34768050482962 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 3684294 (mod 8388608): B = 34769362251538 (mod 79164837199872), clock 43, endpoint 124043643767 + 282429536481 z. -/
def route1304 : Chain :=
  ⟨⟨34769362251538, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34769362251538 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 3684352 (mod 8388608): B = 34769909608210 (mod 79164837199872), clock 43, endpoint 124045596524 + 282429536481 z. -/
def route1305 : Chain :=
  ⟨⟨34769909608210, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34769909608210 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 3684462 (mod 8388608): B = 34770947698450 (mod 79164837199872), clock 43, endpoint 372147900086 + 847288609443 z. -/
def route1306 : Chain :=
  ⟨⟨34770947698450, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34770947698450 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 3684503 (mod 8388608): B = 34771334622994 (mod 79164837199872), clock 43, endpoint 124050680426 + 282429536481 z. -/
def route1307 : Chain :=
  ⟨⟨34771334622994, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34771334622994 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 3684701 (mod 8388608): B = 34773203185426 (mod 79164837199872), clock 43, endpoint 124057346735 + 282429536481 z. -/
def route1308 : Chain :=
  ⟨⟨34773203185426, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34773203185426 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 3684862 (mod 8388608): B = 34774722572050 (mod 79164837199872), clock 43, endpoint 1116564905864 + 2541865828329 z. -/
def route1309 : Chain :=
  ⟨⟨34774722572050, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34774722572050 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 3685537 (mod 8388608): B = 34781092671250 (mod 79164837199872), clock 43, endpoint 124085493371 + 282429536481 z. -/
def route1310 : Chain :=
  ⟨⟨34781092671250, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34781092671250 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 3685594 (mod 8388608): B = 34781630590738 (mod 79164837199872), clock 43, endpoint 124087412459 + 282429536481 z. -/
def route1311 : Chain :=
  ⟨⟨34781630590738, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34781630590738 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 3685823 (mod 8388608): B = 34783791705874 (mod 79164837199872), clock 43, endpoint 13788346943 + 31381059609 z. -/
def route1312 : Chain :=
  ⟨⟨34783791705874, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34783791705874 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 3686135 (mod 8388608): B = 34786736107282 (mod 79164837199872), clock 43, endpoint 13789514108 + 31381059609 z. -/
def route1313 : Chain :=
  ⟨⟨34786736107282, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34786736107282 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 3686163 (mod 8388608): B = 34787000348434 (mod 79164837199872), clock 43, endpoint 124106569679 + 282429536481 z. -/
def route1314 : Chain :=
  ⟨⟨34787000348434, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34787000348434 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 3686345 (mod 8388608): B = 34788717915922 (mod 79164837199872), clock 43, endpoint 13790299700 + 31381059609 z. -/
def route1315 : Chain :=
  ⟨⟨34788717915922, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34788717915922 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 3686810 (mod 8388608): B = 34793106206482 (mod 79164837199872), clock 43, endpoint 41376117674 + 94143178827 z. -/
def route1316 : Chain :=
  ⟨⟨34793106206482, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34793106206482 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 3686878 (mod 8388608): B = 34793747934994 (mod 79164837199872), clock 43, endpoint 41376880820 + 94143178827 z. -/
def route1317 : Chain :=
  ⟨⟨34793747934994, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34793747934994 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 3686980 (mod 8388608): B = 34794710527762 (mod 79164837199872), clock 43, endpoint 372402229853 + 847288609443 z. -/
def route1318 : Chain :=
  ⟨⟨34794710527762, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34794710527762 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 3687131 (mod 8388608): B = 34796135542546 (mod 79164837199872), clock 43, endpoint 372417481559 + 847288609443 z. -/
def route1319 : Chain :=
  ⟨⟨34796135542546, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34796135542546 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 3687329 (mod 8388608): B = 34798004104978 (mod 79164837199872), clock 43, endpoint 372437480486 + 847288609443 z. -/
def route1320 : Chain :=
  ⟨⟨34798004104978, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34798004104978 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 3687453 (mod 8388608): B = 34799174315794 (mod 79164837199872), clock 43, endpoint 124150001690 + 282429536481 z. -/
def route1321 : Chain :=
  ⟨⟨34799174315794, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34799174315794 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 3687470 (mod 8388608): B = 34799334747922 (mod 79164837199872), clock 43, endpoint 41383524683 + 94143178827 z. -/
def route1322 : Chain :=
  ⟨⟨34799334747922, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34799334747922 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 3688158 (mod 8388608): B = 34805827530514 (mod 79164837199872), clock 43, endpoint 124173737786 + 282429536481 z. -/
def route1323 : Chain :=
  ⟨⟨34805827530514, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34805827530514 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 3688363 (mod 8388608): B = 34807762153234 (mod 79164837199872), clock 43, endpoint 13797848864 + 31381059609 z. -/
def route1324 : Chain :=
  ⟨⟨34807762153234, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34807762153234 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 3688446 (mod 8388608): B = 34808545439506 (mod 79164837199872), clock 43, endpoint 41394478079 + 94143178827 z. -/
def route1325 : Chain :=
  ⟨⟨34808545439506, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34808545439506 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 3688494 (mod 8388608): B = 34808998424338 (mod 79164837199872), clock 43, endpoint 10058989075049 + 22876792454961 z. -/
def route1326 : Chain :=
  ⟨⟨34808998424338, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34808998424338 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 3688686 (mod 8388608): B = 34810810363666 (mod 79164837199872), clock 43, endpoint 372574543826 + 847288609443 z. -/
def route1327 : Chain :=
  ⟨⟨34810810363666, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34810810363666 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 3688790 (mod 8388608): B = 34811791830802 (mod 79164837199872), clock 43, endpoint 3353265434801 + 7625597484987 z. -/
def route1328 : Chain :=
  ⟨⟨34811791830802, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34811791830802 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 3689780 (mod 8388608): B = 34821134642962 (mod 79164837199872), clock 43, endpoint 372685042937 + 847288609443 z. -/
def route1329 : Chain :=
  ⟨⟨34821134642962, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34821134642962 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 3690351 (mod 8388608): B = 34826523275026 (mod 79164837199872), clock 43, endpoint 1533920645 + 3486784401 z. -/
def route1330 : Chain :=
  ⟨⟨34826523275026, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34826523275026 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 3690359 (mod 8388608): B = 34826598772498 (mod 79164837199872), clock 43, endpoint 41415947183 + 94143178827 z. -/
def route1331 : Chain :=
  ⟨⟨34826598772498, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34826598772498 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 3690707 (mod 8388608): B = 34829882912530 (mod 79164837199872), clock 43, endpoint 41419852697 + 94143178827 z. -/
def route1332 : Chain :=
  ⟨⟨34829882912530, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34829882912530 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 3690914 (mod 8388608): B = 34831836409618 (mod 79164837199872), clock 43, endpoint 372799582238 + 847288609443 z. -/
def route1333 : Chain :=
  ⟨⟨34831836409618, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34831836409618 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 3691266 (mod 8388608): B = 34835158298386 (mod 79164837199872), clock 43, endpoint 41426126210 + 94143178827 z. -/
def route1334 : Chain :=
  ⟨⟨34835158298386, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34835158298386 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 3691323 (mod 8388608): B = 34835696217874 (mod 79164837199872), clock 43, endpoint 13808921969 + 31381059609 z. -/
def route1335 : Chain :=
  ⟨⟨34835696217874, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34835696217874 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 3692065 (mod 8388608): B = 34842698608402 (mod 79164837199872), clock 43, endpoint 41435093180 + 94143178827 z. -/
def route1336 : Chain :=
  ⟨⟨34842698608402, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34842698608402 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 3692265 (mod 8388608): B = 34844586045202 (mod 79164837199872), clock 43, endpoint 13812445910 + 31381059609 z. -/
def route1337 : Chain :=
  ⟨⟨34844586045202, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34844586045202 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 3692275 (mod 8388608): B = 34844680417042 (mod 79164837199872), clock 43, endpoint 41437449956 + 94143178827 z. -/
def route1338 : Chain :=
  ⟨⟨34844680417042, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34844680417042 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 3692310 (mod 8388608): B = 34845010718482 (mod 79164837199872), clock 43, endpoint 41437842752 + 94143178827 z. -/
def route1339 : Chain :=
  ⟨⟨34845010718482, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34845010718482 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 3692359 (mod 8388608): B = 34845473140498 (mod 79164837199872), clock 43, endpoint 124315177997 + 282429536481 z. -/
def route1340 : Chain :=
  ⟨⟨34845473140498, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34845473140498 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 3692532 (mod 8388608): B = 34847105773330 (mod 79164837199872), clock 43, endpoint 1118889023393 + 2541865828329 z. -/
def route1341 : Chain :=
  ⟨⟨34847105773330, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34847105773330 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 3692623 (mod 8388608): B = 34847964557074 (mod 79164837199872), clock 43, endpoint 41441355470 + 94143178827 z. -/
def route1342 : Chain :=
  ⟨⟨34847964557074, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34847964557074 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 3692784 (mod 8388608): B = 34849483943698 (mod 79164837199872), clock 43, endpoint 13814387444 + 31381059609 z. -/
def route1343 : Chain :=
  ⟨⟨34849483943698, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34849483943698 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 3692895 (mod 8388608): B = 34850531471122 (mod 79164837199872), clock 43, endpoint 13814802686 + 31381059609 z. -/
def route1344 : Chain :=
  ⟨⟨34850531471122, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34850531471122 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 3693072 (mod 8388608): B = 34852201852690 (mod 79164837199872), clock 43, endpoint 373017550322 + 847288609443 z. -/
def route1345 : Chain :=
  ⟨⟨34852201852690, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34852201852690 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 3693087 (mod 8388608): B = 34852343410450 (mod 79164837199872), clock 43, endpoint 41446562822 + 94143178827 z. -/
def route1346 : Chain :=
  ⟨⟨34852343410450, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34852343410450 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 3693091 (mod 8388608): B = 34852381159186 (mod 79164837199872), clock 43, endpoint 373019469410 + 847288609443 z. -/
def route1347 : Chain :=
  ⟨⟨34852381159186, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34852381159186 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 3693134 (mod 8388608): B = 34852786958098 (mod 79164837199872), clock 43, endpoint 13815696764 + 31381059609 z. -/
def route1348 : Chain :=
  ⟨⟨34852786958098, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34852786958098 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 3693287 (mod 8388608): B = 34854230847250 (mod 79164837199872), clock 43, endpoint 41448807371 + 94143178827 z. -/
def route1349 : Chain :=
  ⟨⟨34854230847250, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34854230847250 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 3693316 (mod 8388608): B = 34854504525586 (mod 79164837199872), clock 43, endpoint 373042195463 + 847288609443 z. -/
def route1350 : Chain :=
  ⟨⟨34854504525586, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34854504525586 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 3693405 (mod 8388608): B = 34855344434962 (mod 79164837199872), clock 43, endpoint 124350394961 + 282429536481 z. -/
def route1351 : Chain :=
  ⟨⟨34855344434962, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34855344434962 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 3693457 (mod 8388608): B = 34855835168530 (mod 79164837199872), clock 43, endpoint 41450715236 + 94143178827 z. -/
def route1352 : Chain :=
  ⟨⟨34855835168530, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34855835168530 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 3693459 (mod 8388608): B = 34855854042898 (mod 79164837199872), clock 43, endpoint 41450737682 + 94143178827 z. -/
def route1353 : Chain :=
  ⟨⟨34855854042898, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34855854042898 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 3693968 (mod 8388608): B = 34860657569554 (mod 79164837199872), clock 43, endpoint 13818816686 + 31381059609 z. -/
def route1354 : Chain :=
  ⟨⟨34860657569554, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34860657569554 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 3694064 (mod 8388608): B = 34861563539218 (mod 79164837199872), clock 43, endpoint 1119353240873 + 2541865828329 z. -/
def route1355 : Chain :=
  ⟨⟨34861563539218, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34861563539218 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 3694084 (mod 8388608): B = 34861752282898 (mod 79164837199872), clock 43, endpoint 41457751895 + 94143178827 z. -/
def route1356 : Chain :=
  ⟨⟨34861752282898, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34861752282898 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 3694573 (mod 8388608): B = 34866367065874 (mod 79164837199872), clock 43, endpoint 41463239816 + 94143178827 z. -/
def route1357 : Chain :=
  ⟨⟨34866367065874, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34866367065874 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 3694610 (mod 8388608): B = 34866716241682 (mod 79164837199872), clock 43, endpoint 124390965170 + 282429536481 z. -/
def route1358 : Chain :=
  ⟨⟨34866716241682, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34866716241682 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 3694900 (mod 8388608): B = 34869453025042 (mod 79164837199872), clock 43, endpoint 124400728955 + 282429536481 z. -/
def route1359 : Chain :=
  ⟨⟨34869453025042, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34869453025042 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 3695163 (mod 8388608): B = 34871935004434 (mod 79164837199872), clock 43, endpoint 41469861233 + 94143178827 z. -/
def route1360 : Chain :=
  ⟨⟨34871935004434, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34871935004434 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 3695230 (mod 8388608): B = 34872567295762 (mod 79164837199872), clock 43, endpoint 373235518406 + 847288609443 z. -/
def route1361 : Chain :=
  ⟨⟨34872567295762, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34872567295762 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 3695849 (mod 8388608): B = 34878408912658 (mod 79164837199872), clock 43, endpoint 13825853345 + 31381059609 z. -/
def route1362 : Chain :=
  ⟨⟨34878408912658, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34878408912658 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 3696478 (mod 8388608): B = 34884344901394 (mod 79164837199872), clock 43, endpoint 124453857413 + 282429536481 z. -/
def route1363 : Chain :=
  ⟨⟨34884344901394, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34884344901394 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 3696683 (mod 8388608): B = 34886279524114 (mod 79164837199872), clock 43, endpoint 13828973267 + 31381059609 z. -/
def route1364 : Chain :=
  ⟨⟨34886279524114, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34886279524114 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 3696884 (mod 8388608): B = 34888176398098 (mod 79164837199872), clock 43, endpoint 124467526712 + 282429536481 z. -/
def route1365 : Chain :=
  ⟨⟨34888176398098, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34888176398098 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 3696980 (mod 8388608): B = 34889082367762 (mod 79164837199872), clock 43, endpoint 1120236829751 + 2541865828329 z. -/
def route1366 : Chain :=
  ⟨⟨34889082367762, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34889082367762 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 3697211 (mod 8388608): B = 34891262357266 (mod 79164837199872), clock 43, endpoint 13830948470 + 31381059609 z. -/
def route1367 : Chain :=
  ⟨⟨34891262357266, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34891262357266 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 3697426 (mod 8388608): B = 34893291351826 (mod 79164837199872), clock 43, endpoint 41495258297 + 94143178827 z. -/
def route1368 : Chain :=
  ⟨⟨34893291351826, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34893291351826 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 3697441 (mod 8388608): B = 34893432909586 (mod 79164837199872), clock 43, endpoint 1120376519219 + 2541865828329 z. -/
def route1369 : Chain :=
  ⟨⟨34893432909586, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34893432909586 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 3697476 (mod 8388608): B = 34893763211026 (mod 79164837199872), clock 43, endpoint 124487458301 + 282429536481 z. -/
def route1370 : Chain :=
  ⟨⟨34893763211026, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34893763211026 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 3697705 (mod 8388608): B = 34895924326162 (mod 79164837199872), clock 43, endpoint 41498389442 + 94143178827 z. -/
def route1371 : Chain :=
  ⟨⟨34895924326162, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34895924326162 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 3698217 (mod 8388608): B = 34900756164370 (mod 79164837199872), clock 43, endpoint 13834711829 + 31381059609 z. -/
def route1372 : Chain :=
  ⟨⟨34900756164370, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34900756164370 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 3698347 (mod 8388608): B = 34901982998290 (mod 79164837199872), clock 43, endpoint 124516783325 + 282429536481 z. -/
def route1373 : Chain :=
  ⟨⟨34901982998290, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34901982998290 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 3698804 (mod 8388608): B = 34906295791378 (mod 79164837199872), clock 43, endpoint 373596509108 + 847288609443 z. -/
def route1374 : Chain :=
  ⟨⟨34906295791378, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34906295791378 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 3699053 (mod 8388608): B = 34908645650194 (mod 79164837199872), clock 43, endpoint 4612613078 + 10460353203 z. -/
def route1375 : Chain :=
  ⟨⟨34908645650194, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34908645650194 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 3699443 (mod 8388608): B = 34912326151954 (mod 79164837199872), clock 43, endpoint 373661051096 + 847288609443 z. -/
def route1376 : Chain :=
  ⟨⟨34912326151954, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34912326151954 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 3699584 (mod 8388608): B = 34913656794898 (mod 79164837199872), clock 43, endpoint 41519476973 + 94143178827 z. -/
def route1377 : Chain :=
  ⟨⟨34913656794898, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34913656794898 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 3700092 (mod 8388608): B = 34918450884370 (mod 79164837199872), clock 43, endpoint 373726603127 + 847288609443 z. -/
def route1378 : Chain :=
  ⟨⟨34918450884370, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34918450884370 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 3700649 (mod 8388608): B = 34923707395858 (mod 79164837199872), clock 43, endpoint 124594287581 + 282429536481 z. -/
def route1379 : Chain :=
  ⟨⟨34923707395858, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34923707395858 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 3700698 (mod 8388608): B = 34924169817874 (mod 79164837199872), clock 43, endpoint 41531979107 + 94143178827 z. -/
def route1380 : Chain :=
  ⟨⟨34924169817874, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34924169817874 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 3701737 (mod 8388608): B = 34933975052050 (mod 79164837199872), clock 43, endpoint 13847879846 + 31381059609 z. -/
def route1381 : Chain :=
  ⟨⟨34933975052050, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34933975052050 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 3701846 (mod 8388608): B = 34935003705106 (mod 79164837199872), clock 43, endpoint 1121711295971 + 2541865828329 z. -/
def route1382 : Chain :=
  ⟨⟨34935003705106, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34935003705106 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 3701968 (mod 8388608): B = 34936155041554 (mod 79164837199872), clock 43, endpoint 373916087894 + 847288609443 z. -/
def route1383 : Chain :=
  ⟨⟨34936155041554, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34936155041554 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 3702176 (mod 8388608): B = 34938117975826 (mod 79164837199872), clock 43, endpoint 124645698956 + 282429536481 z. -/
def route1384 : Chain :=
  ⟨⟨34938117975826, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34938117975826 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 3702336 (mod 8388608): B = 34939627925266 (mod 79164837199872), clock 43, endpoint 41550361958 + 94143178827 z. -/
def route1385 : Chain :=
  ⟨⟨34939627925266, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34939627925266 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 3702745 (mod 8388608): B = 34943487733522 (mod 79164837199872), clock 43, endpoint 1539072299 + 3486784401 z. -/
def route1386 : Chain :=
  ⟨⟨34943487733522, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34943487733522 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 3703028 (mod 8388608): B = 34946158456594 (mod 79164837199872), clock 43, endpoint 374023152848 + 847288609443 z. -/
def route1387 : Chain :=
  ⟨⟨34946158456594, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34946158456594 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 3703345 (mod 8388608): B = 34949150043922 (mod 79164837199872), clock 43, endpoint 41561685704 + 94143178827 z. -/
def route1388 : Chain :=
  ⟨⟨34949150043922, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34949150043922 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 3703361 (mod 8388608): B = 34949301038866 (mod 79164837199872), clock 43, endpoint 124685595803 + 282429536481 z. -/
def route1389 : Chain :=
  ⟨⟨34949301038866, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34949301038866 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 3703902 (mod 8388608): B = 34954406555410 (mod 79164837199872), clock 43, endpoint 41567936771 + 94143178827 z. -/
def route1390 : Chain :=
  ⟨⟨34954406555410, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34954406555410 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 3704029 (mod 8388608): B = 34955605077778 (mod 79164837199872), clock 43, endpoint 13856454020 + 31381059609 z. -/
def route1391 : Chain :=
  ⟨⟨34955605077778, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34955605077778 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 3704039 (mod 8388608): B = 34955699449618 (mod 79164837199872), clock 43, endpoint 374125268576 + 847288609443 z. -/
def route1392 : Chain :=
  ⟨⟨34955699449618, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34955699449618 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 3704171 (mod 8388608): B = 34956945157906 (mod 79164837199872), clock 43, endpoint 4618995077 + 10460353203 z. -/
def route1393 : Chain :=
  ⟨⟨34956945157906, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34956945157906 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 3704228 (mod 8388608): B = 34957483077394 (mod 79164837199872), clock 43, endpoint 374144358455 + 847288609443 z. -/
def route1394 : Chain :=
  ⟨⟨34957483077394, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34957483077394 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 3704671 (mod 8388608): B = 34961663749906 (mod 79164837199872), clock 43, endpoint 124729701176 + 282429536481 z. -/
def route1395 : Chain :=
  ⟨⟨34961663749906, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34961663749906 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 3705360 (mod 8388608): B = 34968165969682 (mod 79164837199872), clock 43, endpoint 3368328261707 + 7625597484987 z. -/
def route1396 : Chain :=
  ⟨⟨34968165969682, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34968165969682 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 3705832 (mod 8388608): B = 34972620320530 (mod 79164837199872), clock 43, endpoint 374306369951 + 847288609443 z. -/
def route1397 : Chain :=
  ⟨⟨34972620320530, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34972620320530 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 3706110 (mod 8388608): B = 34975243857682 (mod 79164837199872), clock 43, endpoint 124778149751 + 282429536481 z. -/
def route1398 : Chain :=
  ⟨⟨34975243857682, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34975243857682 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 3706119 (mod 8388608): B = 34975328792338 (mod 79164837199872), clock 43, endpoint 4621424177 + 10460353203 z. -/
def route1399 : Chain :=
  ⟨⟨34975328792338, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34975328792338 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 3706643 (mod 8388608): B = 34980273876754 (mod 79164837199872), clock 43, endpoint 124796094914 + 282429536481 z. -/
def route1400 : Chain :=
  ⟨⟨34980273876754, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34980273876754 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 3707554 (mod 8388608): B = 34988871151378 (mod 79164837199872), clock 43, endpoint 374480300000 + 847288609443 z. -/
def route1401 : Chain :=
  ⟨⟨34988871151378, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34988871151378 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 3707858 (mod 8388608): B = 34991740055314 (mod 79164837199872), clock 43, endpoint 13870777979 + 31381059609 z. -/
def route1402 : Chain :=
  ⟨⟨34991740055314, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34991740055314 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 3708473 (mod 8388608): B = 34997543923474 (mod 79164837199872), clock 43, endpoint 41619235922 + 94143178827 z. -/
def route1403 : Chain :=
  ⟨⟨34997543923474, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34997543923474 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 3708705 (mod 8388608): B = 34999733350162 (mod 79164837199872), clock 43, endpoint 41621839598 + 94143178827 z. -/
def route1404 : Chain :=
  ⟨⟨34999733350162, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34999733350162 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 3708861 (mod 8388608): B = 35001205550866 (mod 79164837199872), clock 43, endpoint 1123836939335 + 2541865828329 z. -/
def route1405 : Chain :=
  ⟨⟨35001205550866, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35001205550866 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 3708895 (mod 8388608): B = 35001526415122 (mod 79164837199872), clock 43, endpoint 124871915756 + 282429536481 z. -/
def route1406 : Chain :=
  ⟨⟨35001526415122, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35001526415122 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 3708975 (mod 8388608): B = 35002281389842 (mod 79164837199872), clock 43, endpoint 124874609222 + 282429536481 z. -/
def route1407 : Chain :=
  ⟨⟨35002281389842, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35002281389842 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 3709610 (mod 8388608): B = 35008274001682 (mod 79164837199872), clock 43, endpoint 41631996179 + 94143178827 z. -/
def route1408 : Chain :=
  ⟨⟨35008274001682, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35008274001682 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 3709763 (mod 8388608): B = 35009717890834 (mod 79164837199872), clock 43, endpoint 374703419321 + 847288609443 z. -/
def route1409 : Chain :=
  ⟨⟨35009717890834, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35009717890834 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 3710640 (mod 8388608): B = 35017994301202 (mod 79164837199872), clock 43, endpoint 374792000420 + 847288609443 z. -/
def route1410 : Chain :=
  ⟨⟨35017994301202, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35017994301202 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 3710704 (mod 8388608): B = 35018598280978 (mod 79164837199872), clock 43, endpoint 1124395394159 + 2541865828329 z. -/
def route1411 : Chain :=
  ⟨⟨35018598280978, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35018598280978 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 3710818 (mod 8388608): B = 35019674119954 (mod 79164837199872), clock 43, endpoint 13881851084 + 31381059609 z. -/
def route1412 : Chain :=
  ⟨⟨35019674119954, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35019674119954 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 3711139 (mod 8388608): B = 35022703456018 (mod 79164837199872), clock 43, endpoint 374842401752 + 847288609443 z. -/
def route1413 : Chain :=
  ⟨⟨35022703456018, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35022703456018 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 3711181 (mod 8388608): B = 35023099817746 (mod 79164837199872), clock 43, endpoint 41649627107 + 94143178827 z. -/
def route1414 : Chain :=
  ⟨⟨35023099817746, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35023099817746 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 3711375 (mod 8388608): B = 35024930631442 (mod 79164837199872), clock 43, endpoint 13883934773 + 31381059609 z. -/
def route1415 : Chain :=
  ⟨⟨35024930631442, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35024930631442 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 3711448 (mod 8388608): B = 35025619545874 (mod 79164837199872), clock 43, endpoint 13884207860 + 31381059609 z. -/
def route1416 : Chain :=
  ⟨⟨35025619545874, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35025619545874 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 3711958 (mod 8388608): B = 35030432509714 (mod 79164837199872), clock 43, endpoint 124975041527 + 282429536481 z. -/
def route1417 : Chain :=
  ⟨⟨35030432509714, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35030432509714 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 3712001 (mod 8388608): B = 35030838308626 (mod 79164837199872), clock 43, endpoint 4628758862 + 10460353203 z. -/
def route1418 : Chain :=
  ⟨⟨35030838308626, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35030838308626 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 3712289 (mod 8388608): B = 35033556217618 (mod 79164837199872), clock 43, endpoint 374958557129 + 847288609443 z. -/
def route1419 : Chain :=
  ⟨⟨35033556217618, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35033556217618 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 3712349 (mod 8388608): B = 35034122448658 (mod 79164837199872), clock 43, endpoint 13887578423 + 31381059609 z. -/
def route1420 : Chain :=
  ⟨⟨35034122448658, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35034122448658 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 3712747 (mod 8388608): B = 35037878447890 (mod 79164837199872), clock 43, endpoint 41667201920 + 94143178827 z. -/
def route1421 : Chain :=
  ⟨⟨35037878447890, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35037878447890 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 3712957 (mod 8388608): B = 35039860256530 (mod 79164837199872), clock 43, endpoint 41669558696 + 94143178827 z. -/
def route1422 : Chain :=
  ⟨⟨35039860256530, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35039860256530 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 3713022 (mod 8388608): B = 35040473673490 (mod 79164837199872), clock 43, endpoint 41670288173 + 94143178827 z. -/
def route1423 : Chain :=
  ⟨⟨35040473673490, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35040473673490 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 3713092 (mod 8388608): B = 35041134276370 (mod 79164837199872), clock 43, endpoint 375039663878 + 847288609443 z. -/
def route1424 : Chain :=
  ⟨⟨35041134276370, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35041134276370 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 3713743 (mod 8388608): B = 35047277883154 (mod 79164837199872), clock 43, endpoint 13892793257 + 31381059609 z. -/
def route1425 : Chain :=
  ⟨⟨35047277883154, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35047277883154 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 3713917 (mod 8388608): B = 35048919953170 (mod 79164837199872), clock 43, endpoint 1543716020 + 3486784401 z. -/
def route1426 : Chain :=
  ⟨⟨35048919953170, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35048919953170 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 3714571 (mod 8388608): B = 35055091871506 (mod 79164837199872), clock 43, endpoint 125063016599 + 282429536481 z. -/
def route1427 : Chain :=
  ⟨⟨35055091871506, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35055091871506 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 3714717 (mod 8388608): B = 35056469700370 (mod 79164837199872), clock 43, endpoint 13896436907 + 31381059609 z. -/
def route1428 : Chain :=
  ⟨⟨35056469700370, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35056469700370 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 3715392 (mod 8388608): B = 35062839799570 (mod 79164837199872), clock 43, endpoint 41696886071 + 94143178827 z. -/
def route1429 : Chain :=
  ⟨⟨35062839799570, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35062839799570 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 3715694 (mod 8388608): B = 35065689829138 (mod 79164837199872), clock 43, endpoint 125100826013 + 282429536481 z. -/
def route1430 : Chain :=
  ⟨⟨35065689829138, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35065689829138 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 3715737 (mod 8388608): B = 35066095628050 (mod 79164837199872), clock 43, endpoint 41700757916 + 94143178827 z. -/
def route1431 : Chain :=
  ⟨⟨35066095628050, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35066095628050 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 3715807 (mod 8388608): B = 35066756230930 (mod 79164837199872), clock 43, endpoint 41701543508 + 94143178827 z. -/
def route1432 : Chain :=
  ⟨⟨35066756230930, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35066756230930 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 3715839 (mod 8388608): B = 35067058220818 (mod 79164837199872), clock 43, endpoint 375317123717 + 847288609443 z. -/
def route1433 : Chain :=
  ⟨⟨35067058220818, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35067058220818 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 3715926 (mod 8388608): B = 35067879255826 (mod 79164837199872), clock 43, endpoint 125108637041 + 282429536481 z. -/
def route1434 : Chain :=
  ⟨⟨35067879255826, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35067879255826 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 3716398 (mod 8388608): B = 35072333606674 (mod 79164837199872), clock 43, endpoint 41708176148 + 94143178827 z. -/
def route1435 : Chain :=
  ⟨⟨35072333606674, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35072333606674 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 3716665 (mod 8388608): B = 35074853334802 (mod 79164837199872), clock 43, endpoint 13903724207 + 31381059609 z. -/
def route1436 : Chain :=
  ⟨⟨35074853334802, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35074853334802 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 3716727 (mod 8388608): B = 35075438440210 (mod 79164837199872), clock 43, endpoint 125135605289 + 282429536481 z. -/
def route1437 : Chain :=
  ⟨⟨35075438440210, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35075438440210 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 3716851 (mod 8388608): B = 35076608651026 (mod 79164837199872), clock 43, endpoint 41713260050 + 94143178827 z. -/
def route1438 : Chain :=
  ⟨⟨35076608651026, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35076608651026 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 3716883 (mod 8388608): B = 35076910640914 (mod 79164837199872), clock 43, endpoint 375422572595 + 847288609443 z. -/
def route1439 : Chain :=
  ⟨⟨35076910640914, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35076910640914 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 3716967 (mod 8388608): B = 35077703364370 (mod 79164837199872), clock 43, endpoint 41714561891 + 94143178827 z. -/
def route1440 : Chain :=
  ⟨⟨35077703364370, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35077703364370 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 3717307 (mod 8388608): B = 35080912006930 (mod 79164837199872), clock 43, endpoint 125155132859 + 282429536481 z. -/
def route1441 : Chain :=
  ⟨⟨35080912006930, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35080912006930 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 3717954 (mod 8388608): B = 35087017864978 (mod 79164837199872), clock 43, endpoint 13908546245 + 31381059609 z. -/
def route1442 : Chain :=
  ⟨⟨35087017864978, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35087017864978 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 3718626 (mod 8388608): B = 35093359652626 (mod 79164837199872), clock 43, endpoint 41733180416 + 94143178827 z. -/
def route1443 : Chain :=
  ⟨⟨35093359652626, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35093359652626 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 3718908 (mod 8388608): B = 35096020938514 (mod 79164837199872), clock 43, endpoint 125209035686 + 282429536481 z. -/
def route1444 : Chain :=
  ⟨⟨35096020938514, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35096020938514 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 3719339 (mod 8388608): B = 35100088364818 (mod 79164837199872), clock 43, endpoint 125223546692 + 282429536481 z. -/
def route1445 : Chain :=
  ⟨⟨35100088364818, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35100088364818 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 3719428 (mod 8388608): B = 35100928274194 (mod 79164837199872), clock 43, endpoint 41742181055 + 94143178827 z. -/
def route1446 : Chain :=
  ⟨⟨35100928274194, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35100928274194 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 3719965 (mod 8388608): B = 35105996042002 (mod 79164837199872), clock 43, endpoint 125244623000 + 282429536481 z. -/
def route1447 : Chain :=
  ⟨⟨35105996042002, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35105996042002 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 3720125 (mod 8388608): B = 35107505991442 (mod 79164837199872), clock 43, endpoint 41750003306 + 94143178827 z. -/
def route1448 : Chain :=
  ⟨⟨35107505991442, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35107505991442 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 3720150 (mod 8388608): B = 35107741921042 (mod 79164837199872), clock 43, endpoint 125250851621 + 282429536481 z. -/
def route1449 : Chain :=
  ⟨⟨35107741921042, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35107741921042 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 3720225 (mod 8388608): B = 35108449709842 (mod 79164837199872), clock 43, endpoint 375760130213 + 847288609443 z. -/
def route1450 : Chain :=
  ⟨⟨35108449709842, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35108449709842 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 3720251 (mod 8388608): B = 35108695076626 (mod 79164837199872), clock 43, endpoint 4639046375 + 10460353203 z. -/
def route1451 : Chain :=
  ⟨⟨35108695076626, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35108695076626 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 3720711 (mod 8388608): B = 35113036181266 (mod 79164837199872), clock 43, endpoint 125269739495 + 282429536481 z. -/
def route1452 : Chain :=
  ⟨⟨35113036181266, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35113036181266 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 3721064 (mod 8388608): B = 35116367507218 (mod 79164837199872), clock 43, endpoint 41760541460 + 94143178827 z. -/
def route1453 : Chain :=
  ⟨⟨35116367507218, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35116367507218 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 3722375 (mod 8388608): B = 35128739655442 (mod 79164837199872), clock 43, endpoint 13925084825 + 31381059609 z. -/
def route1454 : Chain :=
  ⟨⟨35128739655442, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35128739655442 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 3722410 (mod 8388608): B = 35129069956882 (mod 79164837199872), clock 43, endpoint 13925215757 + 31381059609 z. -/
def route1455 : Chain :=
  ⟨⟨35129069956882, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35129069956882 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 3723047 (mod 8388608): B = 35135081443090 (mod 79164837199872), clock 43, endpoint 41782796156 + 94143178827 z. -/
def route1456 : Chain :=
  ⟨⟨35135081443090, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35135081443090 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 3723219 (mod 8388608): B = 35136704638738 (mod 79164837199872), clock 43, endpoint 376062538205 + 847288609443 z. -/
def route1457 : Chain :=
  ⟨⟨35136704638738, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35136704638738 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 3723760 (mod 8388608): B = 35141810155282 (mod 79164837199872), clock 43, endpoint 125372393912 + 282429536481 z. -/
def route1458 : Chain :=
  ⟨⟨35141810155282, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35141810155282 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 3723776 (mod 8388608): B = 35141961150226 (mod 79164837199872), clock 43, endpoint 376118797808 + 847288609443 z. -/
def route1459 : Chain :=
  ⟨⟨35141961150226, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35141961150226 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 3724034 (mod 8388608): B = 35144395943698 (mod 79164837199872), clock 43, endpoint 41793873002 + 94143178827 z. -/
def route1460 : Chain :=
  ⟨⟨35144395943698, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35144395943698 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 3725230 (mod 8388608): B = 35155682815762 (mod 79164837199872), clock 43, endpoint 13935765134 + 31381059609 z. -/
def route1461 : Chain :=
  ⟨⟨35155682815762, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35155682815762 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 3727102 (mod 8388608): B = 35173349224210 (mod 79164837199872), clock 43, endpoint 125484913118 + 282429536481 z. -/
def route1462 : Chain :=
  ⟨⟨35173349224210, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35173349224210 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 3727280 (mod 8388608): B = 35175029042962 (mod 79164837199872), clock 43, endpoint 376472718182 + 847288609443 z. -/
def route1463 : Chain :=
  ⟨⟨35175029042962, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35175029042962 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 3727318 (mod 8388608): B = 35175387655954 (mod 79164837199872), clock 43, endpoint 13943576162 + 31381059609 z. -/
def route1464 : Chain :=
  ⟨⟨35175387655954, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35175387655954 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 3727671 (mod 8388608): B = 35178718981906 (mod 79164837199872), clock 43, endpoint 13944896705 + 31381059609 z. -/
def route1465 : Chain :=
  ⟨⟨35178718981906, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35178718981906 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 3727990 (mod 8388608): B = 35181729443602 (mod 79164837199872), clock 43, endpoint 41838270167 + 94143178827 z. -/
def route1466 : Chain :=
  ⟨⟨35181729443602, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35181729443602 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 3728224 (mod 8388608): B = 35183937744658 (mod 79164837199872), clock 43, endpoint 4648988477 + 10460353203 z. -/
def route1467 : Chain :=
  ⟨⟨35183937744658, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35183937744658 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 3729084 (mod 8388608): B = 35192053722898 (mod 79164837199872), clock 43, endpoint 1129964791835 + 2541865828329 z. -/
def route1468 : Chain :=
  ⟨⟨35192053722898, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35192053722898 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 3729851 (mod 8388608): B = 35199292043026 (mod 79164837199872), clock 43, endpoint 125577467066 + 282429536481 z. -/
def route1469 : Chain :=
  ⟨⟨35199292043026, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35199292043026 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 3730151 (mod 8388608): B = 35202123198226 (mod 79164837199872), clock 43, endpoint 41862522512 + 94143178827 z. -/
def route1470 : Chain :=
  ⟨⟨35202123198226, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35202123198226 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 3730262 (mod 8388608): B = 35203170725650 (mod 79164837199872), clock 43, endpoint 376773914117 + 847288609443 z. -/
def route1471 : Chain :=
  ⟨⟨35203170725650, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35203170725650 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 3730339 (mod 8388608): B = 35203897388818 (mod 79164837199872), clock 43, endpoint 125593897160 + 282429536481 z. -/
def route1472 : Chain :=
  ⟨⟨35203897388818, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35203897388818 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 3730628 (mod 8388608): B = 35206624734994 (mod 79164837199872), clock 43, endpoint 125603627276 + 282429536481 z. -/
def route1473 : Chain :=
  ⟨⟨35206624734994, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35206624734994 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 3730697 (mod 8388608): B = 35207275900690 (mod 79164837199872), clock 43, endpoint 4652072237 + 10460353203 z. -/
def route1474 : Chain :=
  ⟨⟨35207275900690, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35207275900690 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 3732063 (mod 8388608): B = 35220167094034 (mod 79164837199872), clock 43, endpoint 13961326799 + 31381059609 z. -/
def route1475 : Chain :=
  ⟨⟨35220167094034, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35220167094034 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 3732548 (mod 8388608): B = 35224744128274 (mod 79164837199872), clock 43, endpoint 377004810800 + 847288609443 z. -/
def route1476 : Chain :=
  ⟨⟨35224744128274, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35224744128274 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 3732566 (mod 8388608): B = 35224913997586 (mod 79164837199872), clock 43, endpoint 125668876295 + 282429536481 z. -/
def route1477 : Chain :=
  ⟨⟨35224913997586, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35224913997586 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 3732794 (mod 8388608): B = 35227065675538 (mod 79164837199872), clock 43, endpoint 41892184217 + 94143178827 z. -/
def route1478 : Chain :=
  ⟨⟨35227065675538, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35227065675538 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 3732888 (mod 8388608): B = 35227952770834 (mod 79164837199872), clock 43, endpoint 13964413052 + 31381059609 z. -/
def route1479 : Chain :=
  ⟨⟨35227952770834, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35227952770834 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 3733123 (mod 8388608): B = 35230170509074 (mod 79164837199872), clock 43, endpoint 125687629496 + 282429536481 z. -/
def route1480 : Chain :=
  ⟨⟨35230170509074, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35230170509074 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 3733270 (mod 8388608): B = 35231557775122 (mod 79164837199872), clock 43, endpoint 13965842081 + 31381059609 z. -/
def route1481 : Chain :=
  ⟨⟨35231557775122, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35231557775122 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 3733515 (mod 8388608): B = 35233869885202 (mod 79164837199872), clock 43, endpoint 13966758605 + 31381059609 z. -/
def route1482 : Chain :=
  ⟨⟨35233869885202, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35233869885202 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 3733732 (mod 8388608): B = 35235917754130 (mod 79164837199872), clock 43, endpoint 377124400334 + 847288609443 z. -/
def route1483 : Chain :=
  ⟨⟨35235917754130, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35235917754130 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 3733738 (mod 8388608): B = 35235974377234 (mod 79164837199872), clock 43, endpoint 41902778486 + 94143178827 z. -/
def route1484 : Chain :=
  ⟨⟨35235974377234, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35235974377234 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 3734256 (mod 8388608): B = 35240862838546 (mod 79164837199872), clock 43, endpoint 41908591865 + 94143178827 z. -/
def route1485 : Chain :=
  ⟨⟨35240862838546, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35240862838546 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 3734300 (mod 8388608): B = 35241278074642 (mod 79164837199872), clock 43, endpoint 377181770987 + 847288609443 z. -/
def route1486 : Chain :=
  ⟨⟨35241278074642, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35241278074642 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 3734562 (mod 8388608): B = 35243750616850 (mod 79164837199872), clock 43, endpoint 125736078071 + 282429536481 z. -/
def route1487 : Chain :=
  ⟨⟨35243750616850, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35243750616850 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 3735022 (mod 8388608): B = 35248091721490 (mod 79164837199872), clock 43, endpoint 41917188485 + 94143178827 z. -/
def route1488 : Chain :=
  ⟨⟨35248091721490, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35248091721490 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 3735118 (mod 8388608): B = 35248997691154 (mod 79164837199872), clock 43, endpoint 4657585097 + 10460353203 z. -/
def route1489 : Chain :=
  ⟨⟨35248997691154, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35248997691154 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 3735780 (mod 8388608): B = 35255245106962 (mod 79164837199872), clock 43, endpoint 125777085968 + 282429536481 z. -/
def route1490 : Chain :=
  ⟨⟨35255245106962, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35255245106962 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 3736356 (mod 8388608): B = 35260680924946 (mod 79164837199872), clock 43, endpoint 1132168309784 + 2541865828329 z. -/
def route1491 : Chain :=
  ⟨⟨35260680924946, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35260680924946 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 3736644 (mod 8388608): B = 35263398833938 (mod 79164837199872), clock 43, endpoint 377418525941 + 847288609443 z. -/
def route1492 : Chain :=
  ⟨⟨35263398833938, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35263398833938 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 3736728 (mod 8388608): B = 35264191557394 (mod 79164837199872), clock 43, endpoint 41936334482 + 94143178827 z. -/
def route1493 : Chain :=
  ⟨⟨35264191557394, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35264191557394 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 3736781 (mod 8388608): B = 35264691728146 (mod 79164837199872), clock 43, endpoint 125810787863 + 282429536481 z. -/
def route1494 : Chain :=
  ⟨⟨35264691728146, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35264691728146 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 3737258 (mod 8388608): B = 35269193264914 (mod 79164837199872), clock 43, endpoint 41942282537 + 94143178827 z. -/
def route1495 : Chain :=
  ⟨⟨35269193264914, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35269193264914 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 3737614 (mod 8388608): B = 35272552902418 (mod 79164837199872), clock 43, endpoint 125838833492 + 282429536481 z. -/
def route1496 : Chain :=
  ⟨⟨35272552902418, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35272552902418 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 3737944 (mod 8388608): B = 35275667173138 (mod 79164837199872), clock 43, endpoint 377549832017 + 847288609443 z. -/
def route1497 : Chain :=
  ⟨⟨35275667173138, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35275667173138 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 3738414 (mod 8388608): B = 35280102649618 (mod 79164837199872), clock 43, endpoint 1132791912641 + 2541865828329 z. -/
def route1498 : Chain :=
  ⟨⟨35280102649618, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35280102649618 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 3738681 (mod 8388608): B = 35282622377746 (mod 79164837199872), clock 43, endpoint 41958252497 + 94143178827 z. -/
def route1499 : Chain :=
  ⟨⟨35282622377746, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35282622377746 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 3739362 (mod 8388608): B = 35289049100050 (mod 79164837199872), clock 43, endpoint 13988631728 + 31381059609 z. -/
def route1500 : Chain :=
  ⟨⟨35289049100050, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35289049100050 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 3739580 (mod 8388608): B = 35291106406162 (mod 79164837199872), clock 43, endpoint 377715075662 + 847288609443 z. -/
def route1501 : Chain :=
  ⟨⟨35291106406162, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35291106406162 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 3739645 (mod 8388608): B = 35291719823122 (mod 79164837199872), clock 43, endpoint 13989690407 + 31381059609 z. -/
def route1502 : Chain :=
  ⟨⟨35291719823122, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35291719823122 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 3740694 (mod 8388608): B = 35301619429138 (mod 79164837199872), clock 43, endpoint 377827594868 + 847288609443 z. -/
def route1503 : Chain :=
  ⟨⟨35301619429138, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35301619429138 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 3740839 (mod 8388608): B = 35302987820818 (mod 79164837199872), clock 43, endpoint 41982471173 + 94143178827 z. -/
def route1504 : Chain :=
  ⟨⟨35302987820818, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35302987820818 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 3740861 (mod 8388608): B = 35303195438866 (mod 79164837199872), clock 43, endpoint 13994239358 + 31381059609 z. -/
def route1505 : Chain :=
  ⟨⟨35303195438866, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35303195438866 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 3740886 (mod 8388608): B = 35303431368466 (mod 79164837199872), clock 43, endpoint 125948995922 + 282429536481 z. -/
def route1506 : Chain :=
  ⟨⟨35303431368466, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35303431368466 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 3741513 (mod 8388608): B = 35309348482834 (mod 79164837199872), clock 43, endpoint 125970105899 + 282429536481 z. -/
def route1507 : Chain :=
  ⟨⟨35309348482834, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35309348482834 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 3741536 (mod 8388608): B = 35309565538066 (mod 79164837199872), clock 43, endpoint 41990293424 + 94143178827 z. -/
def route1508 : Chain :=
  ⟨⟨35309565538066, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35309565538066 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 3741775 (mod 8388608): B = 35311821025042 (mod 79164837199872), clock 43, endpoint 377936780924 + 847288609443 z. -/
def route1509 : Chain :=
  ⟨⟨35311821025042, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35311821025042 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 3741803 (mod 8388608): B = 35312085266194 (mod 79164837199872), clock 43, endpoint 125979869684 + 282429536481 z. -/
def route1510 : Chain :=
  ⟨⟨35312085266194, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35312085266194 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 3742176 (mod 8388608): B = 35315605335826 (mod 79164837199872), clock 43, endpoint 125992427933 + 282429536481 z. -/
def route1511 : Chain :=
  ⟨⟨35315605335826, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35315605335826 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 3742681 (mod 8388608): B = 35320371113746 (mod 79164837199872), clock 43, endpoint 14001047822 + 31381059609 z. -/
def route1512 : Chain :=
  ⟨⟨35320371113746, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35320371113746 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 3742682 (mod 8388608): B = 35320380550930 (mod 79164837199872), clock 43, endpoint 42003154685 + 94143178827 z. -/
def route1513 : Chain :=
  ⟨⟨35320380550930, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35320380550930 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 3742788 (mod 8388608): B = 35321380892434 (mod 79164837199872), clock 43, endpoint 1134117295958 + 2541865828329 z. -/
def route1514 : Chain :=
  ⟨⟨35321380892434, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35321380892434 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 3742820 (mod 8388608): B = 35321682882322 (mod 79164837199872), clock 43, endpoint 42004703423 + 94143178827 z. -/
def route1515 : Chain :=
  ⟨⟨35321682882322, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35321682882322 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 3742914 (mod 8388608): B = 35322569977618 (mod 79164837199872), clock 43, endpoint 14001919454 + 31381059609 z. -/
def route1516 : Chain :=
  ⟨⟨35322569977618, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35322569977618 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 3742974 (mod 8388608): B = 35323136208658 (mod 79164837199872), clock 43, endpoint 1134173656568 + 2541865828329 z. -/
def route1517 : Chain :=
  ⟨⟨35323136208658, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35323136208658 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 3743004 (mod 8388608): B = 35323419324178 (mod 79164837199872), clock 43, endpoint 378060915662 + 847288609443 z. -/
def route1518 : Chain :=
  ⟨⟨35323419324178, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35323419324178 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 3743166 (mod 8388608): B = 35324948147986 (mod 79164837199872), clock 43, endpoint 378077278421 + 847288609443 z. -/
def route1519 : Chain :=
  ⟨⟨35324948147986, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35324948147986 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 3743296 (mod 8388608): B = 35326174981906 (mod 79164837199872), clock 43, endpoint 14003348483 + 31381059609 z. -/
def route1520 : Chain :=
  ⟨⟨35326174981906, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35326174981906 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 3743969 (mod 8388608): B = 35332526206738 (mod 79164837199872), clock 43, endpoint 42017598353 + 94143178827 z. -/
def route1521 : Chain :=
  ⟨⟨35332526206738, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35332526206738 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 3744353 (mod 8388608): B = 35336150085394 (mod 79164837199872), clock 43, endpoint 42021907886 + 94143178827 z. -/
def route1522 : Chain :=
  ⟨⟨35336150085394, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35336150085394 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 3744843 (mod 8388608): B = 35340774305554 (mod 79164837199872), clock 43, endpoint 126082221086 + 282429536481 z. -/
def route1523 : Chain :=
  ⟨⟨35340774305554, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35340774305554 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 3745117 (mod 8388608): B = 35343360093970 (mod 79164837199872), clock 43, endpoint 378274338542 + 847288609443 z. -/
def route1524 : Chain :=
  ⟨⟨35343360093970, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35343360093970 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 3745570 (mod 8388608): B = 35347635138322 (mod 79164837199872), clock 43, endpoint 42035565962 + 94143178827 z. -/
def route1525 : Chain :=
  ⟨⟨35347635138322, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35347635138322 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 3745788 (mod 8388608): B = 35349692444434 (mod 79164837199872), clock 43, endpoint 378342112673 + 847288609443 z. -/
def route1526 : Chain :=
  ⟨⟨35349692444434, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35349692444434 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 3745899 (mod 8388608): B = 35350739971858 (mod 79164837199872), clock 43, endpoint 126117774731 + 282429536481 z. -/
def route1527 : Chain :=
  ⟨⟨35350739971858, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35350739971858 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 3746015 (mod 8388608): B = 35351834685202 (mod 79164837199872), clock 43, endpoint 126121680245 + 282429536481 z. -/
def route1528 : Chain :=
  ⟨⟨35351834685202, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35351834685202 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 3746266 (mod 8388608): B = 35354203418386 (mod 79164837199872), clock 43, endpoint 42043376990 + 94143178827 z. -/
def route1529 : Chain :=
  ⟨⟨35354203418386, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35354203418386 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 3747138 (mod 8388608): B = 35362432642834 (mod 79164837199872), clock 43, endpoint 42053163221 + 94143178827 z. -/
def route1530 : Chain :=
  ⟨⟨35362432642834, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35362432642834 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 3747268 (mod 8388608): B = 35363659476754 (mod 79164837199872), clock 43, endpoint 126163866530 + 282429536481 z. -/
def route1531 : Chain :=
  ⟨⟨35363659476754, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35363659476754 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 3747618 (mod 8388608): B = 35366962491154 (mod 79164837199872), clock 43, endpoint 14019516713 + 31381059609 z. -/
def route1532 : Chain :=
  ⟨⟨35366962491154, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35366962491154 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 3747961 (mod 8388608): B = 35370199445266 (mod 79164837199872), clock 43, endpoint 4673599949 + 10460353203 z. -/
def route1533 : Chain :=
  ⟨⟨35370199445266, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35370199445266 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 3747997 (mod 8388608): B = 35370539183890 (mod 79164837199872), clock 43, endpoint 14020934519 + 31381059609 z. -/
def route1534 : Chain :=
  ⟨⟨35370539183890, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35370539183890 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 3748289 (mod 8388608): B = 35373294841618 (mod 79164837199872), clock 43, endpoint 126198241787 + 282429536481 z. -/
def route1535 : Chain :=
  ⟨⟨35373294841618, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35373294841618 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 3748322 (mod 8388608): B = 35373606268690 (mod 79164837199872), clock 43, endpoint 42066450947 + 94143178827 z. -/
def route1536 : Chain :=
  ⟨⟨35373606268690, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35373606268690 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 3748386 (mod 8388608): B = 35374210248466 (mod 79164837199872), clock 43, endpoint 126201507605 + 282429536481 z. -/
def route1537 : Chain :=
  ⟨⟨35374210248466, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35374210248466 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 3748426 (mod 8388608): B = 35374587735826 (mod 79164837199872), clock 43, endpoint 42067618112 + 94143178827 z. -/
def route1538 : Chain :=
  ⟨⟨35374587735826, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35374587735826 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 3748487 (mod 8388608): B = 35375163404050 (mod 79164837199872), clock 43, endpoint 14022767567 + 31381059609 z. -/
def route1539 : Chain :=
  ⟨⟨35375163404050, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35375163404050 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 3749194 (mod 8388608): B = 35381835493138 (mod 79164837199872), clock 43, endpoint 42076237178 + 94143178827 z. -/
def route1540 : Chain :=
  ⟨⟨35381835493138, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35381835493138 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 3749401 (mod 8388608): B = 35383788990226 (mod 79164837199872), clock 43, endpoint 42078560285 + 94143178827 z. -/
def route1541 : Chain :=
  ⟨⟨35383788990226, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35383788990226 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 3749406 (mod 8388608): B = 35383836176146 (mod 79164837199872), clock 43, endpoint 1136122642739 + 2541865828329 z. -/
def route1542 : Chain :=
  ⟨⟨35383836176146, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35383836176146 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 3749564 (mod 8388608): B = 35385327251218 (mod 79164837199872), clock 43, endpoint 378723506318 + 847288609443 z. -/
def route1543 : Chain :=
  ⟨⟨35385327251218, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35385327251218 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 3749635 (mod 8388608): B = 35385997291282 (mod 79164837199872), clock 43, endpoint 126243559217 + 282429536481 z. -/
def route1544 : Chain :=
  ⟨⟨35385997291282, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35385997291282 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 3750030 (mod 8388608): B = 35389724978962 (mod 79164837199872), clock 43, endpoint 126256858166 + 282429536481 z. -/
def route1545 : Chain :=
  ⟨⟨35389724978962, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35389724978962 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 3750119 (mod 8388608): B = 35390564888338 (mod 79164837199872), clock 43, endpoint 4676290913 + 10460353203 z. -/
def route1546 : Chain :=
  ⟨⟨35390564888338, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35390564888338 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 3750228 (mod 8388608): B = 35391593541394 (mod 79164837199872), clock 43, endpoint 378790573421 + 847288609443 z. -/
def route1547 : Chain :=
  ⟨⟨35391593541394, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35391593541394 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 3750378 (mod 8388608): B = 35393009118994 (mod 79164837199872), clock 43, endpoint 42089524904 + 94143178827 z. -/
def route1548 : Chain :=
  ⟨⟨35393009118994, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35393009118994 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 3750618 (mod 8388608): B = 35395274043154 (mod 79164837199872), clock 43, endpoint 42092218361 + 94143178827 z. -/
def route1549 : Chain :=
  ⟨⟨35395274043154, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35395274043154 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 3751140 (mod 8388608): B = 35400200253202 (mod 79164837199872), clock 43, endpoint 42098076632 + 94143178827 z. -/
def route1550 : Chain :=
  ⟨⟨35400200253202, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35400200253202 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 3751453 (mod 8388608): B = 35403154091794 (mod 79164837199872), clock 43, endpoint 42101589350 + 94143178827 z. -/
def route1551 : Chain :=
  ⟨⟨35403154091794, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35403154091794 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 3751546 (mod 8388608): B = 35404031749906 (mod 79164837199872), clock 43, endpoint 14034211022 + 31381059609 z. -/
def route1552 : Chain :=
  ⟨⟨35404031749906, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35404031749906 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 3751662 (mod 8388608): B = 35405126463250 (mod 79164837199872), clock 43, endpoint 42103934903 + 94143178827 z. -/
def route1553 : Chain :=
  ⟨⟨35405126463250, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35405126463250 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 3751719 (mod 8388608): B = 35405664382738 (mod 79164837199872), clock 43, endpoint 378941171390 + 847288609443 z. -/
def route1554 : Chain :=
  ⟨⟨35405664382738, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35405664382738 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 3752105 (mod 8388608): B = 35409307135762 (mod 79164837199872), clock 43, endpoint 4678767398 + 10460353203 z. -/
def route1555 : Chain :=
  ⟨⟨35409307135762, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35409307135762 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 3752304 (mod 8388608): B = 35411185135378 (mod 79164837199872), clock 43, endpoint 126333419708 + 282429536481 z. -/
def route1556 : Chain :=
  ⟨⟨35411185135378, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35411185135378 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 3752324 (mod 8388608): B = 35411373879058 (mod 79164837199872), clock 43, endpoint 42111364358 + 94143178827 z. -/
def route1557 : Chain :=
  ⟨⟨35411373879058, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35411373879058 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 3752548 (mod 8388608): B = 35413487808274 (mod 79164837199872), clock 43, endpoint 126341634755 + 282429536481 z. -/
def route1558 : Chain :=
  ⟨⟨35413487808274, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35413487808274 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 3752689 (mod 8388608): B = 35414818451218 (mod 79164837199872), clock 43, endpoint 126346381976 + 282429536481 z. -/
def route1559 : Chain :=
  ⟨⟨35414818451218, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35414818451218 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 3752743 (mod 8388608): B = 35415328059154 (mod 79164837199872), clock 43, endpoint 42116066687 + 94143178827 z. -/
def route1560 : Chain :=
  ⟨⟨35415328059154, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35415328059154 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 3752746 (mod 8388608): B = 35415356370706 (mod 79164837199872), clock 43, endpoint 42116100356 + 94143178827 z. -/
def route1561 : Chain :=
  ⟨⟨35415356370706, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35415356370706 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 3752776 (mod 8388608): B = 35415639486226 (mod 79164837199872), clock 43, endpoint 42116437037 + 94143178827 z. -/
def route1562 : Chain :=
  ⟨⟨35415639486226, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35415639486226 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 3752811 (mod 8388608): B = 35415969787666 (mod 79164837199872), clock 43, endpoint 42116829833 + 94143178827 z. -/
def route1563 : Chain :=
  ⟨⟨35415969787666, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35415969787666 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 3752915 (mod 8388608): B = 35416951254802 (mod 79164837199872), clock 43, endpoint 42117996998 + 94143178827 z. -/
def route1564 : Chain :=
  ⟨⟨35416951254802, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35416951254802 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 3752964 (mod 8388608): B = 35417413676818 (mod 79164837199872), clock 43, endpoint 379066922207 + 847288609443 z. -/
def route1565 : Chain :=
  ⟨⟨35417413676818, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35417413676818 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 3753105 (mod 8388608): B = 35418744319762 (mod 79164837199872), clock 43, endpoint 126360387956 + 282429536481 z. -/
def route1566 : Chain :=
  ⟨⟨35418744319762, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35418744319762 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 3753262 (mod 8388608): B = 35420225957650 (mod 79164837199872), clock 43, endpoint 379097021603 + 847288609443 z. -/
def route1567 : Chain :=
  ⟨⟨35420225957650, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35420225957650 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 3753335 (mod 8388608): B = 35420914872082 (mod 79164837199872), clock 43, endpoint 42122710550 + 94143178827 z. -/
def route1568 : Chain :=
  ⟨⟨35420914872082, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35420914872082 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 3753914 (mod 8388608): B = 35426379001618 (mod 79164837199872), clock 43, endpoint 14043069506 + 31381059609 z. -/
def route1569 : Chain :=
  ⟨⟨35426379001618, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35426379001618 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 3754707 (mod 8388608): B = 35433862688530 (mod 79164837199872), clock 43, endpoint 126414324452 + 282429536481 z. -/
def route1570 : Chain :=
  ⟨⟨35433862688530, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35433862688530 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 3754727 (mod 8388608): B = 35434051432210 (mod 79164837199872), clock 43, endpoint 42138332606 + 94143178827 z. -/
def route1571 : Chain :=
  ⟨⟨35434051432210, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35434051432210 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 3754822 (mod 8388608): B = 35434947964690 (mod 79164837199872), clock 43, endpoint 126418196297 + 282429536481 z. -/
def route1572 : Chain :=
  ⟨⟨35434947964690, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35434947964690 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 3755690 (mod 8388608): B = 35443139440402 (mod 79164837199872), clock 43, endpoint 14049713369 + 31381059609 z. -/
def route1573 : Chain :=
  ⟨⟨35443139440402, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35443139440402 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 3756050 (mod 8388608): B = 35446536826642 (mod 79164837199872), clock 43, endpoint 42153180293 + 94143178827 z. -/
def route1574 : Chain :=
  ⟨⟨35446536826642, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35446536826642 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 3756667 (mod 8388608): B = 35452359569170 (mod 79164837199872), clock 43, endpoint 126480314171 + 282429536481 z. -/
def route1575 : Chain :=
  ⟨⟨35452359569170, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35452359569170 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 3756842 (mod 8388608): B = 35454011076370 (mod 79164837199872), clock 43, endpoint 14054022902 + 31381059609 z. -/
def route1576 : Chain :=
  ⟨⟨35454011076370, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35454011076370 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 3756957 (mod 8388608): B = 35455096352530 (mod 79164837199872), clock 43, endpoint 42163359320 + 94143178827 z. -/
def route1577 : Chain :=
  ⟨⟨35455096352530, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35455096352530 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 3757232 (mod 8388608): B = 35457691578130 (mod 79164837199872), clock 43, endpoint 42166445573 + 94143178827 z. -/
def route1578 : Chain :=
  ⟨⟨35457691578130, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35457691578130 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 3757719 (mod 8388608): B = 35462287486738 (mod 79164837199872), clock 43, endpoint 42171911048 + 94143178827 z. -/
def route1579 : Chain :=
  ⟨⟨35462287486738, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35462287486738 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 3757953 (mod 8388608): B = 35464495787794 (mod 79164837199872), clock 43, endpoint 14058179057 + 31381059609 z. -/
def route1580 : Chain :=
  ⟨⟨35464495787794, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35464495787794 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 3758063 (mod 8388608): B = 35465533878034 (mod 79164837199872), clock 43, endpoint 4686196853 + 10460353203 z. -/
def route1581 : Chain :=
  ⟨⟨35465533878034, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35465533878034 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 3758142 (mod 8388608): B = 35466279415570 (mod 79164837199872), clock 43, endpoint 379589924405 + 847288609443 z. -/
def route1582 : Chain :=
  ⟨⟨35466279415570, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35466279415570 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 3758269 (mod 8388608): B = 35467477937938 (mod 79164837199872), clock 43, endpoint 126534250667 + 282429536481 z. -/
def route1583 : Chain :=
  ⟨⟨35467477937938, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35467477937938 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 3758547 (mod 8388608): B = 35470101475090 (mod 79164837199872), clock 43, endpoint 126543610433 + 282429536481 z. -/
def route1584 : Chain :=
  ⟨⟨35470101475090, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35470101475090 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 3758781 (mod 8388608): B = 35472309776146 (mod 79164837199872), clock 43, endpoint 126551488799 + 282429536481 z. -/
def route1585 : Chain :=
  ⟨⟨35472309776146, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35472309776146 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 3758988 (mod 8388608): B = 35474263273234 (mod 79164837199872), clock 43, endpoint 126558458120 + 282429536481 z. -/
def route1586 : Chain :=
  ⟨⟨35474263273234, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35474263273234 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 3759151 (mod 8388608): B = 35475801534226 (mod 79164837199872), clock 43, endpoint 4687553558 + 10460353203 z. -/
def route1587 : Chain :=
  ⟨⟨35475801534226, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35475801534226 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 3759232 (mod 8388608): B = 35476565946130 (mod 79164837199872), clock 43, endpoint 126566673167 + 282429536481 z. -/
def route1588 : Chain :=
  ⟨⟨35476565946130, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35476565946130 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 3759519 (mod 8388608): B = 35479274417938 (mod 79164837199872), clock 43, endpoint 14064037328 + 31381059609 z. -/
def route1589 : Chain :=
  ⟨⟨35479274417938, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35479274417938 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 3759809 (mod 8388608): B = 35482011201298 (mod 79164837199872), clock 43, endpoint 42195366578 + 94143178827 z. -/
def route1590 : Chain :=
  ⟨⟨35482011201298, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35482011201298 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 3760084 (mod 8388608): B = 35484606426898 (mod 79164837199872), clock 43, endpoint 1139358226439 + 2541865828329 z. -/
def route1591 : Chain :=
  ⟨⟨35484606426898, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35484606426898 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 3760145 (mod 8388608): B = 35485182095122 (mod 79164837199872), clock 43, endpoint 4688793047 + 10460353203 z. -/
def route1592 : Chain :=
  ⟨⟨35485182095122, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35485182095122 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 3760609 (mod 8388608): B = 35489560948498 (mod 79164837199872), clock 43, endpoint 42204344771 + 94143178827 z. -/
def route1593 : Chain :=
  ⟨⟨35489560948498, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35489560948498 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 3760883 (mod 8388608): B = 35492146736914 (mod 79164837199872), clock 43, endpoint 126622259405 + 282429536481 z. -/
def route1594 : Chain :=
  ⟨⟨35492146736914, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35492146736914 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 3761166 (mod 8388608): B = 35494817459986 (mod 79164837199872), clock 43, endpoint 42210595838 + 94143178827 z. -/
def route1595 : Chain :=
  ⟨⟨35494817459986, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35494817459986 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 3761177 (mod 8388608): B = 35494921269010 (mod 79164837199872), clock 43, endpoint 42210719291 + 94143178827 z. -/
def route1596 : Chain :=
  ⟨⟨35494921269010, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35494921269010 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 3761198 (mod 8388608): B = 35495119449874 (mod 79164837199872), clock 43, endpoint 379898594687 + 847288609443 z. -/
def route1597 : Chain :=
  ⟨⟨35495119449874, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35495119449874 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 3761225 (mod 8388608): B = 35495374253842 (mod 79164837199872), clock 43, endpoint 14070419327 + 31381059609 z. -/
def route1598 : Chain :=
  ⟨⟨35495374253842, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35495374253842 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 3761262 (mod 8388608): B = 35495723429650 (mod 79164837199872), clock 43, endpoint 126635019662 + 282429536481 z. -/
def route1599 : Chain :=
  ⟨⟨35495723429650, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35495723429650 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 3761357 (mod 8388608): B = 35496619962130 (mod 79164837199872), clock 43, endpoint 126638218145 + 282429536481 z. -/
def route1600 : Chain :=
  ⟨⟨35496619962130, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35496619962130 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 3761375 (mod 8388608): B = 35496789831442 (mod 79164837199872), clock 43, endpoint 42212941391 + 94143178827 z. -/
def route1601 : Chain :=
  ⟨⟨35496789831442, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35496789831442 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 3761634 (mod 8388608): B = 35499234062098 (mod 79164837199872), clock 43, endpoint 126647544242 + 282429536481 z. -/
def route1602 : Chain :=
  ⟨⟨35499234062098, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35499234062098 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 3761887 (mod 8388608): B = 35501621669650 (mod 79164837199872), clock 43, endpoint 14072895812 + 31381059609 z. -/
def route1603 : Chain :=
  ⟨⟨35501621669650, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35501621669650 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 3762017 (mod 8388608): B = 35502848503570 (mod 79164837199872), clock 43, endpoint 126660439172 + 282429536481 z. -/
def route1604 : Chain :=
  ⟨⟨35502848503570, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35502848503570 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 3762051 (mod 8388608): B = 35503169367826 (mod 79164837199872), clock 43, endpoint 126661583891 + 282429536481 z. -/
def route1605 : Chain :=
  ⟨⟨35503169367826, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35503169367826 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 3762563 (mod 8388608): B = 35508001206034 (mod 79164837199872), clock 43, endpoint 380036466065 + 847288609443 z. -/
def route1606 : Chain :=
  ⟨⟨35508001206034, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35508001206034 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 3763154 (mod 8388608): B = 35513578581778 (mod 79164837199872), clock 43, endpoint 42232906649 + 94143178827 z. -/
def route1607 : Chain :=
  ⟨⟨35513578581778, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35513578581778 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 3763584 (mod 8388608): B = 35517636570898 (mod 79164837199872), clock 43, endpoint 126713197280 + 282429536481 z. -/
def route1608 : Chain :=
  ⟨⟨35517636570898, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35517636570898 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 3763602 (mod 8388608): B = 35517806440210 (mod 79164837199872), clock 43, endpoint 14079311480 + 31381059609 z. -/
def route1609 : Chain :=
  ⟨⟨35517806440210, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35517806440210 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 3763881 (mod 8388608): B = 35520439414546 (mod 79164837199872), clock 43, endpoint 42241065581 + 94143178827 z. -/
def route1610 : Chain :=
  ⟨⟨35520439414546, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35520439414546 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 3764210 (mod 8388608): B = 35523544248082 (mod 79164837199872), clock 43, endpoint 126734273588 + 282429536481 z. -/
def route1611 : Chain :=
  ⟨⟨35523544248082, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35523544248082 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 3764319 (mod 8388608): B = 35524572901138 (mod 79164837199872), clock 43, endpoint 126737943428 + 282429536481 z. -/
def route1612 : Chain :=
  ⟨⟨35524572901138, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35524572901138 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 3764784 (mod 8388608): B = 35528961191698 (mod 79164837199872), clock 43, endpoint 380260797446 + 847288609443 z. -/
def route1613 : Chain :=
  ⟨⟨35528961191698, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35528961191698 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 3765304 (mod 8388608): B = 35533868527378 (mod 79164837199872), clock 43, endpoint 126771106625 + 282429536481 z. -/
def route1614 : Chain :=
  ⟨⟨35533868527378, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35533868527378 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 3765417 (mod 8388608): B = 35534934929170 (mod 79164837199872), clock 43, endpoint 42258303713 + 94143178827 z. -/
def route1615 : Chain :=
  ⟨⟨35534934929170, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35534934929170 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 3765691 (mod 8388608): B = 35537520717586 (mod 79164837199872), clock 43, endpoint 42261378743 + 94143178827 z. -/
def route1616 : Chain :=
  ⟨⟨35537520717586, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35537520717586 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 3765777 (mod 8388608): B = 35538332315410 (mod 79164837199872), clock 43, endpoint 126787031696 + 282429536481 z. -/
def route1617 : Chain :=
  ⟨⟨35538332315410, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35538332315410 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 3766039 (mod 8388608): B = 35540804857618 (mod 79164837199872), clock 43, endpoint 42265284257 + 94143178827 z. -/
def route1618 : Chain :=
  ⟨⟨35540804857618, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35540804857618 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 3766055 (mod 8388608): B = 35540955852562 (mod 79164837199872), clock 43, endpoint 126796391462 + 282429536481 z. -/
def route1619 : Chain :=
  ⟨⟨35540955852562, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35540955852562 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 3766247 (mod 8388608): B = 35542767791890 (mod 79164837199872), clock 43, endpoint 14089206197 + 31381059609 z. -/
def route1620 : Chain :=
  ⟨⟨35542767791890, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35542767791890 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 3766248 (mod 8388608): B = 35542777229074 (mod 79164837199872), clock 43, endpoint 42267629810 + 94143178827 z. -/
def route1621 : Chain :=
  ⟨⟨35542777229074, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35542777229074 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 3766377 (mod 8388608): B = 35543994625810 (mod 79164837199872), clock 43, endpoint 1565521391 + 3486784401 z. -/
def route1622 : Chain :=
  ⟨⟨35543994625810, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35543994625810 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 3766553 (mod 8388608): B = 35545655570194 (mod 79164837199872), clock 43, endpoint 14090350916 + 31381059609 z. -/
def route1623 : Chain :=
  ⟨⟨35545655570194, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35545655570194 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 3766770 (mod 8388608): B = 35547703439122 (mod 79164837199872), clock 43, endpoint 42273488081 + 94143178827 z. -/
def route1624 : Chain :=
  ⟨⟨35547703439122, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35547703439122 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 3766795 (mod 8388608): B = 35547939368722 (mod 79164837199872), clock 43, endpoint 14091256217 + 31381059609 z. -/
def route1625 : Chain :=
  ⟨⟨35547939368722, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35547939368722 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 3766832 (mod 8388608): B = 35548288544530 (mod 79164837199872), clock 43, endpoint 126822551672 + 282429536481 z. -/
def route1626 : Chain :=
  ⟨⟨35548288544530, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35548288544530 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 3767156 (mod 8388608): B = 35551346192146 (mod 79164837199872), clock 43, endpoint 1141501141586 + 2541865828329 z. -/
def route1627 : Chain :=
  ⟨⟨35551346192146, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35551346192146 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 3767180 (mod 8388608): B = 35551572684562 (mod 79164837199872), clock 43, endpoint 126834268214 + 282429536481 z. -/
def route1628 : Chain :=
  ⟨⟨35551572684562, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35551572684562 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 3767258 (mod 8388608): B = 35552308784914 (mod 79164837199872), clock 43, endpoint 42278964779 + 94143178827 z. -/
def route1629 : Chain :=
  ⟨⟨35552308784914, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35552308784914 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 3767412 (mod 8388608): B = 35553762111250 (mod 79164837199872), clock 43, endpoint 126842079242 + 282429536481 z. -/
def route1630 : Chain :=
  ⟨⟨35553762111250, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35553762111250 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 3767483 (mod 8388608): B = 35554432151314 (mod 79164837199872), clock 43, endpoint 126844469687 + 282429536481 z. -/
def route1631 : Chain :=
  ⟨⟨35554432151314, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35554432151314 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 3767709 (mod 8388608): B = 35556564954898 (mod 79164837199872), clock 43, endpoint 380556236117 + 847288609443 z. -/
def route1632 : Chain :=
  ⟨⟨35556564954898, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35556564954898 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 3767714 (mod 8388608): B = 35556612140818 (mod 79164837199872), clock 43, endpoint 126852247046 + 282429536481 z. -/
def route1633 : Chain :=
  ⟨⟨35556612140818, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35556612140818 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 3768673 (mod 8388608): B = 35565662400274 (mod 79164837199872), clock 43, endpoint 14098281653 + 31381059609 z. -/
def route1634 : Chain :=
  ⟨⟨35565662400274, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35565662400274 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 3769033 (mod 8388608): B = 35569059786514 (mod 79164837199872), clock 43, endpoint 42298885145 + 94143178827 z. -/
def route1635 : Chain :=
  ⟨⟨35569059786514, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35569059786514 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 3769502 (mod 8388608): B = 35573485825810 (mod 79164837199872), clock 43, endpoint 380737337492 + 847288609443 z. -/
def route1636 : Chain :=
  ⟨⟨35573485825810, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35573485825810 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 3769595 (mod 8388608): B = 35574363483922 (mod 79164837199872), clock 43, endpoint 380746730927 + 847288609443 z. -/
def route1637 : Chain :=
  ⟨⟨35574363483922, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35574363483922 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 3770043 (mod 8388608): B = 35578591342354 (mod 79164837199872), clock 43, endpoint 42310220114 + 94143178827 z. -/
def route1638 : Chain :=
  ⟨⟨35578591342354, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35578591342354 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 3770098 (mod 8388608): B = 35579110387474 (mod 79164837199872), clock 43, endpoint 380797536278 + 847288609443 z. -/
def route1639 : Chain :=
  ⟨⟨35579110387474, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35579110387474 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 3770338 (mod 8388608): B = 35581375311634 (mod 79164837199872), clock 43, endpoint 126940592468 + 282429536481 z. -/
def route1640 : Chain :=
  ⟨⟨35581375311634, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35581375311634 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 3770458 (mod 8388608): B = 35582507773714 (mod 79164837199872), clock 43, endpoint 380833897961 + 847288609443 z. -/
def route1641 : Chain :=
  ⟨⟨35582507773714, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35582507773714 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 3770983 (mod 8388608): B = 35587462295314 (mod 79164837199872), clock 43, endpoint 14106923165 + 31381059609 z. -/
def route1642 : Chain :=
  ⟨⟨35587462295314, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35587462295314 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 3771051 (mod 8388608): B = 35588104023826 (mod 79164837199872), clock 43, endpoint 380893793735 + 847288609443 z. -/
def route1643 : Chain :=
  ⟨⟨35588104023826, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35588104023826 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 3772143 (mod 8388608): B = 35598409428754 (mod 79164837199872), clock 43, endpoint 42333787871 + 94143178827 z. -/
def route1644 : Chain :=
  ⟨⟨35598409428754, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35598409428754 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 3772375 (mod 8388608): B = 35600598855442 (mod 79164837199872), clock 43, endpoint 42336391547 + 94143178827 z. -/
def route1645 : Chain :=
  ⟨⟨35600598855442, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35600598855442 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 3772668 (mod 8388608): B = 35603363950354 (mod 79164837199872), clock 43, endpoint 1143171354863 + 2541865828329 z. -/
def route1646 : Chain :=
  ⟨⟨35603363950354, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35603363950354 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 3773409 (mod 8388608): B = 35610356903698 (mod 79164837199872), clock 43, endpoint 381131962751 + 847288609443 z. -/
def route1647 : Chain :=
  ⟨⟨35610356903698, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35610356903698 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 3774131 (mod 8388608): B = 35617170550546 (mod 79164837199872), clock 43, endpoint 127068296042 + 282429536481 z. -/
def route1648 : Chain :=
  ⟨⟨35617170550546, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35617170550546 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 3774394 (mod 8388608): B = 35619652529938 (mod 79164837199872), clock 43, endpoint 42359050262 + 94143178827 z. -/
def route1649 : Chain :=
  ⟨⟨35619652529938, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35619652529938 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 3774484 (mod 8388608): B = 35620501876498 (mod 79164837199872), clock 43, endpoint 381240542774 + 847288609443 z. -/
def route1650 : Chain :=
  ⟨⟨35620501876498, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35620501876498 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 3774848 (mod 8388608): B = 35623937011474 (mod 79164837199872), clock 43, endpoint 42364145387 + 94143178827 z. -/
def route1651 : Chain :=
  ⟨⟨35623937011474, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35623937011474 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 3774881 (mod 8388608): B = 35624248438546 (mod 79164837199872), clock 43, endpoint 42364515737 + 94143178827 z. -/
def route1652 : Chain :=
  ⟨⟨35624248438546, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35624248438546 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 3775152 (mod 8388608): B = 35626805915410 (mod 79164837199872), clock 43, endpoint 127102671299 + 282429536481 z. -/
def route1653 : Chain :=
  ⟨⟨35626805915410, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35626805915410 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 3775262 (mod 8388608): B = 35627844005650 (mod 79164837199872), clock 43, endpoint 381319124411 + 847288609443 z. -/
def route1654 : Chain :=
  ⟨⟨35627844005650, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35627844005650 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 3775545 (mod 8388608): B = 35630514728722 (mod 79164837199872), clock 43, endpoint 42371967638 + 94143178827 z. -/
def route1655 : Chain :=
  ⟨⟨35630514728722, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35630514728722 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 3775977 (mod 8388608): B = 35634591592210 (mod 79164837199872), clock 43, endpoint 127130447585 + 282429536481 z. -/
def route1656 : Chain :=
  ⟨⟨35634591592210, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35634591592210 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 3776064 (mod 8388608): B = 35635412627218 (mod 79164837199872), clock 43, endpoint 381400130162 + 847288609443 z. -/
def route1657 : Chain :=
  ⟨⟨35635412627218, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35635412627218 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 3776481 (mod 8388608): B = 35639347932946 (mod 79164837199872), clock 43, endpoint 381442249109 + 847288609443 z. -/
def route1658 : Chain :=
  ⟨⟨35639347932946, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35639347932946 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 3776568 (mod 8388608): B = 35640168967954 (mod 79164837199872), clock 43, endpoint 127150345505 + 282429536481 z. -/
def route1659 : Chain :=
  ⟨⟨35640168967954, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35640168967954 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 3776726 (mod 8388608): B = 35641660043026 (mod 79164837199872), clock 43, endpoint 42385221695 + 94143178827 z. -/
def route1660 : Chain :=
  ⟨⟨35641660043026, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35641660043026 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 3776764 (mod 8388608): B = 35642018656018 (mod 79164837199872), clock 43, endpoint 1144412500286 + 2541865828329 z. -/
def route1661 : Chain :=
  ⟨⟨35642018656018, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35642018656018 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 3777006 (mod 8388608): B = 35644302454546 (mod 79164837199872), clock 43, endpoint 42388364063 + 94143178827 z. -/
def route1662 : Chain :=
  ⟨⟨35644302454546, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35644302454546 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 3777554 (mod 8388608): B = 35649474031378 (mod 79164837199872), clock 43, endpoint 127183542374 + 282429536481 z. -/
def route1663 : Chain :=
  ⟨⟨35649474031378, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35649474031378 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 3777725 (mod 8388608): B = 35651087789842 (mod 79164837199872), clock 43, endpoint 14132144405 + 31381059609 z. -/
def route1664 : Chain :=
  ⟨⟨35651087789842, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35651087789842 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 3777897 (mod 8388608): B = 35652710985490 (mod 79164837199872), clock 43, endpoint 127195090580 + 282429536481 z. -/
def route1665 : Chain :=
  ⟨⟨35652710985490, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35652710985490 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 3778518 (mod 8388608): B = 35658571476754 (mod 79164837199872), clock 43, endpoint 127215998543 + 282429536481 z. -/
def route1666 : Chain :=
  ⟨⟨35658571476754, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35658571476754 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 3779256 (mod 8388608): B = 35665536118546 (mod 79164837199872), clock 43, endpoint 14137871744 + 31381059609 z. -/
def route1667 : Chain :=
  ⟨⟨35665536118546, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35665536118546 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 3779407 (mod 8388608): B = 35666961133330 (mod 79164837199872), clock 43, endpoint 42415309865 + 94143178827 z. -/
def route1668 : Chain :=
  ⟨⟨35666961133330, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35666961133330 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 3779442 (mod 8388608): B = 35667291434770 (mod 79164837199872), clock 43, endpoint 42415702661 + 94143178827 z. -/
def route1669 : Chain :=
  ⟨⟨35667291434770, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35667291434770 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 3779826 (mod 8388608): B = 35670915313426 (mod 79164837199872), clock 43, endpoint 42420012194 + 94143178827 z. -/
def route1670 : Chain :=
  ⟨⟨35670915313426, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35670915313426 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 3780257 (mod 8388608): B = 35674982739730 (mod 79164837199872), clock 43, endpoint 1145470928258 + 2541865828329 z. -/
def route1671 : Chain :=
  ⟨⟨35674982739730, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35674982739730 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 3780349 (mod 8388608): B = 35675850960658 (mod 79164837199872), clock 43, endpoint 4713986855 + 10460353203 z. -/
def route1672 : Chain :=
  ⟨⟨35675850960658, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35675850960658 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 3780416 (mod 8388608): B = 35676483251986 (mod 79164837199872), clock 43, endpoint 42426633611 + 94143178827 z. -/
def route1673 : Chain :=
  ⟨⟨35676483251986, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35676483251986 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 3780466 (mod 8388608): B = 35676955111186 (mod 79164837199872), clock 43, endpoint 10309808323703 + 22876792454961 z. -/
def route1674 : Chain :=
  ⟨⟨35676955111186, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35676955111186 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 3781277 (mod 8388608): B = 35684608667410 (mod 79164837199872), clock 43, endpoint 14145432131 + 31381059609 z. -/
def route1675 : Chain :=
  ⟨⟨35684608667410, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35684608667410 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 3781667 (mod 8388608): B = 35688289169170 (mod 79164837199872), clock 43, endpoint 381966059342 + 847288609443 z. -/
def route1676 : Chain :=
  ⟨⟨35688289169170, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35688289169170 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 3781739 (mod 8388608): B = 35688968646418 (mod 79164837199872), clock 43, endpoint 42441481298 + 94143178827 z. -/
def route1677 : Chain :=
  ⟨⟨35688968646418, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35688968646418 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 3781748 (mod 8388608): B = 35689053581074 (mod 79164837199872), clock 43, endpoint 381974240720 + 847288609443 z. -/
def route1678 : Chain :=
  ⟨⟨35689053581074, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35689053581074 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 3782193 (mod 8388608): B = 35693253127954 (mod 79164837199872), clock 43, endpoint 14148858809 + 31381059609 z. -/
def route1679 : Chain :=
  ⟨⟨35693253127954, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35693253127954 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 3782272 (mod 8388608): B = 35693998665490 (mod 79164837199872), clock 43, endpoint 1146081501506 + 2541865828329 z. -/
def route1680 : Chain :=
  ⟨⟨35693998665490, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35693998665490 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 3783009 (mod 8388608): B = 35700953870098 (mod 79164837199872), clock 43, endpoint 127367202539 + 282429536481 z. -/
def route1681 : Chain :=
  ⟨⟨35700953870098, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35700953870098 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 3783101 (mod 8388608): B = 35701822091026 (mod 79164837199872), clock 43, endpoint 42456766673 + 94143178827 z. -/
def route1682 : Chain :=
  ⟨⟨35701822091026, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35701822091026 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 3783295 (mod 8388608): B = 35703652904722 (mod 79164837199872), clock 43, endpoint 14152981295 + 31381059609 z. -/
def route1683 : Chain :=
  ⟨⟨35703652904722, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35703652904722 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 3783330 (mod 8388608): B = 35703983206162 (mod 79164837199872), clock 43, endpoint 14153112227 + 31381059609 z. -/
def route1684 : Chain :=
  ⟨⟨35703983206162, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35703983206162 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 3783424 (mod 8388608): B = 35704870301458 (mod 79164837199872), clock 43, endpoint 382143524552 + 847288609443 z. -/
def route1685 : Chain :=
  ⟨⟨35704870301458, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35704870301458 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 3783792 (mod 8388608): B = 35708343185170 (mod 79164837199872), clock 43, endpoint 1146542082815 + 2541865828329 z. -/
def route1686 : Chain :=
  ⟨⟨35708343185170, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35708343185170 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 3783808 (mod 8388608): B = 35708494180114 (mod 79164837199872), clock 43, endpoint 1146546931043 + 2541865828329 z. -/
def route1687 : Chain :=
  ⟨⟨35708494180114, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35708494180114 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 3784123 (mod 8388608): B = 35711466893074 (mod 79164837199872), clock 43, endpoint 127404708941 + 282429536481 z. -/
def route1688 : Chain :=
  ⟨⟨35711466893074, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35711466893074 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 3785027 (mod 8388608): B = 35719998107410 (mod 79164837199872), clock 43, endpoint 127435145015 + 282429536481 z. -/
def route1689 : Chain :=
  ⟨⟨35719998107410, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35719998107410 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 3785558 (mod 8388608): B = 35725009252114 (mod 79164837199872), clock 43, endpoint 382359068525 + 847288609443 z. -/
def route1690 : Chain :=
  ⟨⟨35725009252114, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35725009252114 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 3786036 (mod 8388608): B = 35729520226066 (mod 79164837199872), clock 43, endpoint 127469116253 + 282429536481 z. -/
def route1691 : Chain :=
  ⟨⟨35729520226066, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35729520226066 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 3786045 (mod 8388608): B = 35729605160722 (mod 79164837199872), clock 43, endpoint 14163268808 + 31381059609 z. -/
def route1692 : Chain :=
  ⟨⟨35729605160722, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35729605160722 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 3786223 (mod 8388608): B = 35731284979474 (mod 79164837199872), clock 43, endpoint 14163934691 + 31381059609 z. -/
def route1693 : Chain :=
  ⟨⟨35731284979474, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35731284979474 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 3786529 (mod 8388608): B = 35734172757778 (mod 79164837199872), clock 43, endpoint 382457144063 + 847288609443 z. -/
def route1694 : Chain :=
  ⟨⟨35734172757778, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35734172757778 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 3786558 (mod 8388608): B = 35734446436114 (mod 79164837199872), clock 43, endpoint 1147380219596 + 2541865828329 z. -/
def route1695 : Chain :=
  ⟨⟨35734446436114, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35734446436114 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 3786977 (mod 8388608): B = 35738400616210 (mod 79164837199872), clock 43, endpoint 127500798053 + 282429536481 z. -/
def route1696 : Chain :=
  ⟨⟨35738400616210, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35738400616210 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 3787229 (mod 8388608): B = 35740778786578 (mod 79164837199872), clock 43, endpoint 14167698050 + 31381059609 z. -/
def route1697 : Chain :=
  ⟨⟨35740778786578, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35740778786578 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 3787522 (mod 8388608): B = 35743543881490 (mod 79164837199872), clock 43, endpoint 42506382413 + 94143178827 z. -/
def route1698 : Chain :=
  ⟨⟨35743543881490, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35743543881490 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 3787659 (mod 8388608): B = 35744836775698 (mod 79164837199872), clock 43, endpoint 42507919928 + 94143178827 z. -/
def route1699 : Chain :=
  ⟨⟨35744836775698, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35744836775698 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 3787939 (mod 8388608): B = 35747479187218 (mod 79164837199872), clock 43, endpoint 127533186884 + 282429536481 z. -/
def route1700 : Chain :=
  ⟨⟨35747479187218, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35747479187218 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 3787952 (mod 8388608): B = 35747601870610 (mod 79164837199872), clock 43, endpoint 127533624572 + 282429536481 z. -/
def route1701 : Chain :=
  ⟨⟨35747601870610, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35747601870610 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 3788267 (mod 8388608): B = 35750574583570 (mod 79164837199872), clock 43, endpoint 127544230064 + 282429536481 z. -/
def route1702 : Chain :=
  ⟨⟨35750574583570, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35750574583570 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 3788388 (mod 8388608): B = 35751716482834 (mod 79164837199872), clock 43, endpoint 42516101306 + 94143178827 z. -/
def route1703 : Chain :=
  ⟨⟨35751716482834, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35751716482834 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 3789085 (mod 8388608): B = 35758294200082 (mod 79164837199872), clock 43, endpoint 42523923557 + 94143178827 z. -/
def route1704 : Chain :=
  ⟨⟨35758294200082, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35758294200082 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 3789282 (mod 8388608): B = 35760153325330 (mod 79164837199872), clock 43, endpoint 14175378146 + 31381059609 z. -/
def route1705 : Chain :=
  ⟨⟨35760153325330, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35760153325330 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 3790250 (mod 8388608): B = 35769288519442 (mod 79164837199872), clock 43, endpoint 127610994152 + 282429536481 z. -/
def route1706 : Chain :=
  ⟨⟨35769288519442, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35769288519442 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 3790269 (mod 8388608): B = 35769467825938 (mod 79164837199872), clock 43, endpoint 42537211283 + 94143178827 z. -/
def route1707 : Chain :=
  ⟨⟨35769467825938, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35769467825938 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 3790532 (mod 8388608): B = 35771949805330 (mod 79164837199872), clock 43, endpoint 382861465769 + 847288609443 z. -/
def route1708 : Chain :=
  ⟨⟨35771949805330, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35771949805330 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 3790651 (mod 8388608): B = 35773072830226 (mod 79164837199872), clock 43, endpoint 42541498370 + 94143178827 z. -/
def route1709 : Chain :=
  ⟨⟨35773072830226, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35773072830226 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 3790678 (mod 8388608): B = 35773327634194 (mod 79164837199872), clock 43, endpoint 127625404151 + 282429536481 z. -/
def route1710 : Chain :=
  ⟨⟨35773327634194, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35773327634194 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 3790781 (mod 8388608): B = 35774299664146 (mod 79164837199872), clock 43, endpoint 14180985776 + 31381059609 z. -/
def route1711 : Chain :=
  ⟨⟨35774299664146, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35774299664146 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 3790806 (mod 8388608): B = 35774535593746 (mod 79164837199872), clock 43, endpoint 127629713684 + 282429536481 z. -/
def route1712 : Chain :=
  ⟨⟨35774535593746, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35774535593746 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 3790845 (mod 8388608): B = 35774903643922 (mod 79164837199872), clock 43, endpoint 127631026748 + 282429536481 z. -/
def route1713 : Chain :=
  ⟨⟨35774903643922, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35774903643922 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 3790912 (mod 8388608): B = 35775535935250 (mod 79164837199872), clock 43, endpoint 127633282517 + 282429536481 z. -/
def route1714 : Chain :=
  ⟨⟨35775535935250, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35775535935250 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 3790988 (mod 8388608): B = 35776253161234 (mod 79164837199872), clock 43, endpoint 14181760145 + 31381059609 z. -/
def route1715 : Chain :=
  ⟨⟨35776253161234, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35776253161234 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 3791209 (mod 8388608): B = 35778338778898 (mod 79164837199872), clock 43, endpoint 42547760660 + 94143178827 z. -/
def route1716 : Chain :=
  ⟨⟨35778338778898, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35778338778898 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 3791259 (mod 8388608): B = 35778810638098 (mod 79164837199872), clock 43, endpoint 127644965390 + 282429536481 z. -/
def route1717 : Chain :=
  ⟨⟨35778810638098, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35778810638098 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 3791548 (mod 8388608): B = 35781537984274 (mod 79164837199872), clock 43, endpoint 127654695506 + 282429536481 z. -/
def route1718 : Chain :=
  ⟨⟨35781537984274, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35781537984274 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 3791933 (mod 8388608): B = 35785171300114 (mod 79164837199872), clock 43, endpoint 14185295309 + 31381059609 z. -/
def route1719 : Chain :=
  ⟨⟨35785171300114, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35785171300114 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 3792180 (mod 8388608): B = 35787502284562 (mod 79164837199872), clock 43, endpoint 383027921471 + 847288609443 z. -/
def route1720 : Chain :=
  ⟨⟨35787502284562, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35787502284562 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 3792407 (mod 8388608): B = 35789644525330 (mod 79164837199872), clock 43, endpoint 127683616511 + 282429536481 z. -/
def route1721 : Chain :=
  ⟨⟨35789644525330, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35789644525330 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 3792443 (mod 8388608): B = 35789984263954 (mod 79164837199872), clock 43, endpoint 127684828568 + 282429536481 z. -/
def route1722 : Chain :=
  ⟨⟨35789984263954, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35789984263954 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 3792583 (mod 8388608): B = 35791305469714 (mod 79164837199872), clock 43, endpoint 127689542120 + 282429536481 z. -/
def route1723 : Chain :=
  ⟨⟨35791305469714, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35791305469714 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 3792795 (mod 8388608): B = 35793306152722 (mod 79164837199872), clock 43, endpoint 383090039345 + 847288609443 z. -/
def route1724 : Chain :=
  ⟨⟨35793306152722, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35793306152722 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 3793219 (mod 8388608): B = 35797307518738 (mod 79164837199872), clock 43, endpoint 127710955109 + 282429536481 z. -/
def route1725 : Chain :=
  ⟨⟨35797307518738, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35797307518738 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 3793289 (mod 8388608): B = 35797968121618 (mod 79164837199872), clock 43, endpoint 14190367988 + 31381059609 z. -/
def route1726 : Chain :=
  ⟨⟨35797968121618, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35797968121618 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 3793355 (mod 8388608): B = 35798590975762 (mod 79164837199872), clock 43, endpoint 4730204963 + 10460353203 z. -/
def route1727 : Chain :=
  ⟨⟨35798590975762, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35798590975762 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 3793591 (mod 8388608): B = 35800818151186 (mod 79164837199872), clock 43, endpoint 127723479689 + 282429536481 z. -/
def route1728 : Chain :=
  ⟨⟨35800818151186, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35800818151186 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 3793703 (mod 8388608): B = 35801875115794 (mod 79164837199872), clock 43, endpoint 14191916726 + 31381059609 z. -/
def route1729 : Chain :=
  ⟨⟨35801875115794, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35801875115794 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 3793821 (mod 8388608): B = 35802988703506 (mod 79164837199872), clock 43, endpoint 42577074461 + 94143178827 z. -/
def route1730 : Chain :=
  ⟨⟨35802988703506, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35802988703506 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 3793851 (mod 8388608): B = 35803271819026 (mod 79164837199872), clock 43, endpoint 383196700280 + 847288609443 z. -/
def route1731 : Chain :=
  ⟨⟨35803271819026, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35803271819026 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 3793889 (mod 8388608): B = 35803630432018 (mod 79164837199872), clock 43, endpoint 42577837607 + 94143178827 z. -/
def route1732 : Chain :=
  ⟨⟨35803630432018, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35803630432018 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 3793939 (mod 8388608): B = 35804102291218 (mod 79164837199872), clock 43, endpoint 127735196231 + 282429536481 z. -/
def route1733 : Chain :=
  ⟨⟨35804102291218, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35804102291218 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 3794473 (mod 8388608): B = 35809141747474 (mod 79164837199872), clock 43, endpoint 14194797230 + 31381059609 z. -/
def route1734 : Chain :=
  ⟨⟨35809141747474, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35809141747474 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 3795566 (mod 8388608): B = 35819456589586 (mod 79164837199872), clock 43, endpoint 1150109769881 + 2541865828329 z. -/
def route1735 : Chain :=
  ⟨⟨35819456589586, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35819456589586 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 3795819 (mod 8388608): B = 35821844197138 (mod 79164837199872), clock 43, endpoint 127798492493 + 282429536481 z. -/
def route1736 : Chain :=
  ⟨⟨35821844197138, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35821844197138 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 3796082 (mod 8388608): B = 35824326176530 (mod 79164837199872), clock 43, endpoint 42602449079 + 94143178827 z. -/
def route1737 : Chain :=
  ⟨⟨35824326176530, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35824326176530 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 3796700 (mod 8388608): B = 35830158356242 (mod 79164837199872), clock 43, endpoint 127828154198 + 282429536481 z. -/
def route1738 : Chain :=
  ⟨⟨35830158356242, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35830158356242 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 3797231 (mod 8388608): B = 35835169500946 (mod 79164837199872), clock 43, endpoint 42615344009 + 94143178827 z. -/
def route1739 : Chain :=
  ⟨⟨35835169500946, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35835169500946 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 3797564 (mod 8388608): B = 35838312083218 (mod 79164837199872), clock 43, endpoint 383571730631 + 847288609443 z. -/
def route1740 : Chain :=
  ⟨⟨35838312083218, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35838312083218 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 3797796 (mod 8388608): B = 35840501509906 (mod 79164837199872), clock 43, endpoint 383595163715 + 847288609443 z. -/
def route1741 : Chain :=
  ⟨⟨35840501509906, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35840501509906 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 3797872 (mod 8388608): B = 35841218735890 (mod 79164837199872), clock 43, endpoint 127867613357 + 282429536481 z. -/
def route1742 : Chain :=
  ⟨⟨35841218735890, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35841218735890 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 3797930 (mod 8388608): B = 35841766092562 (mod 79164837199872), clock 43, endpoint 42623188706 + 94143178827 z. -/
def route1743 : Chain :=
  ⟨⟨35841766092562, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35841766092562 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 3798232 (mod 8388608): B = 35844616122130 (mod 79164837199872), clock 43, endpoint 127879733918 + 282429536481 z. -/
def route1744 : Chain :=
  ⟨⟨35844616122130, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35844616122130 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 3798378 (mod 8388608): B = 35845993950994 (mod 79164837199872), clock 43, endpoint 14209405499 + 31381059609 z. -/
def route1745 : Chain :=
  ⟨⟨35845993950994, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35845993950994 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 3798487 (mod 8388608): B = 35847022604050 (mod 79164837199872), clock 43, endpoint 127888319315 + 282429536481 z. -/
def route1746 : Chain :=
  ⟨⟨35847022604050, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35847022604050 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 3798535 (mod 8388608): B = 35847475588882 (mod 79164837199872), clock 43, endpoint 127889935391 + 282429536481 z. -/
def route1747 : Chain :=
  ⟨⟨35847475588882, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35847475588882 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 3798611 (mod 8388608): B = 35848192814866 (mod 79164837199872), clock 43, endpoint 14210277131 + 31381059609 z. -/
def route1748 : Chain :=
  ⟨⟨35848192814866, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35848192814866 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 3798729 (mod 8388608): B = 35849306402578 (mod 79164837199872), clock 43, endpoint 42632155676 + 94143178827 z. -/
def route1749 : Chain :=
  ⟨⟨35849306402578, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35849306402578 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 3798793 (mod 8388608): B = 35849910382354 (mod 79164837199872), clock 43, endpoint 127898621792 + 282429536481 z. -/
def route1750 : Chain :=
  ⟨⟨35849910382354, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35849910382354 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 3799038 (mod 8388608): B = 35852222492434 (mod 79164837199872), clock 43, endpoint 3453485503682 + 7625597484987 z. -/
def route1751 : Chain :=
  ⟨⟨35852222492434, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35852222492434 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 3799102 (mod 8388608): B = 35852826472210 (mod 79164837199872), clock 43, endpoint 127909025273 + 282429536481 z. -/
def route1752 : Chain :=
  ⟨⟨35852826472210, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35852826472210 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 3799703 (mod 8388608): B = 35858498219794 (mod 79164837199872), clock 43, endpoint 42643086626 + 94143178827 z. -/
def route1753 : Chain :=
  ⟨⟨35858498219794, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35858498219794 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 3800240 (mod 8388608): B = 35863565987602 (mod 79164837199872), clock 43, endpoint 127947339713 + 282429536481 z. -/
def route1754 : Chain :=
  ⟨⟨35863565987602, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35863565987602 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 3800252 (mod 8388608): B = 35863679233810 (mod 79164837199872), clock 43, endpoint 383843231192 + 847288609443 z. -/
def route1755 : Chain :=
  ⟨⟨35863679233810, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35863679233810 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 3800398 (mod 8388608): B = 35865057062674 (mod 79164837199872), clock 43, endpoint 42650886431 + 94143178827 z. -/
def route1756 : Chain :=
  ⟨⟨35865057062674, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35865057062674 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 3800727 (mod 8388608): B = 35868161896210 (mod 79164837199872), clock 43, endpoint 127963736138 + 282429536481 z. -/
def route1757 : Chain :=
  ⟨⟨35868161896210, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35868161896210 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 3802096 (mod 8388608): B = 35881081401106 (mod 79164837199872), clock 43, endpoint 128009827937 + 282429536481 z. -/
def route1758 : Chain :=
  ⟨⟨35881081401106, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35881081401106 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 3802600 (mod 8388608): B = 35885837741842 (mod 79164837199872), clock 43, endpoint 384080390165 + 847288609443 z. -/
def route1759 : Chain :=
  ⟨⟨35885837741842, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35885837741842 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 3802862 (mod 8388608): B = 35888310284050 (mod 79164837199872), clock 43, endpoint 128035617797 + 282429536481 z. -/
def route1760 : Chain :=
  ⟨⟨35888310284050, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35888310284050 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 3803032 (mod 8388608): B = 35889914605330 (mod 79164837199872), clock 43, endpoint 14226815711 + 31381059609 z. -/
def route1761 : Chain :=
  ⟨⟨35889914605330, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35889914605330 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 3803214 (mod 8388608): B = 35891632172818 (mod 79164837199872), clock 43, endpoint 128047469012 + 282429536481 z. -/
def route1762 : Chain :=
  ⟨⟨35891632172818, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35891632172818 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 3803497 (mod 8388608): B = 35894302895890 (mod 79164837199872), clock 43, endpoint 384170991365 + 847288609443 z. -/
def route1763 : Chain :=
  ⟨⟨35894302895890, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35894302895890 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 3803523 (mod 8388608): B = 35894548262674 (mod 79164837199872), clock 43, endpoint 128057872493 + 282429536481 z. -/
def route1764 : Chain :=
  ⟨⟨35894548262674, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35894548262674 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 3803729 (mod 8388608): B = 35896492322578 (mod 79164837199872), clock 43, endpoint 14229423128 + 31381059609 z. -/
def route1765 : Chain :=
  ⟨⟨35896492322578, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35896492322578 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 3804115 (mod 8388608): B = 35900135075602 (mod 79164837199872), clock 43, endpoint 128077804082 + 282429536481 z. -/
def route1766 : Chain :=
  ⟨⟨35900135075602, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35900135075602 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 3804334 (mod 8388608): B = 35902201818898 (mod 79164837199872), clock 43, endpoint 42695059142 + 94143178827 z. -/
def route1767 : Chain :=
  ⟨⟨35902201818898, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35902201818898 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 3804402 (mod 8388608): B = 35902843547410 (mod 79164837199872), clock 43, endpoint 42695822288 + 94143178827 z. -/
def route1768 : Chain :=
  ⟨⟨35902843547410, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35902843547410 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 3804423 (mod 8388608): B = 35903041728274 (mod 79164837199872), clock 43, endpoint 128088173900 + 282429536481 z. -/
def route1769 : Chain :=
  ⟨⟨35903041728274, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35903041728274 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 3804715 (mod 8388608): B = 35905797386002 (mod 79164837199872), clock 43, endpoint 42699335006 + 94143178827 z. -/
def route1770 : Chain :=
  ⟨⟨35905797386002, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35905797386002 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 3804819 (mod 8388608): B = 35906778853138 (mod 79164837199872), clock 43, endpoint 42700502171 + 94143178827 z. -/
def route1771 : Chain :=
  ⟨⟨35906778853138, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35906778853138 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 3804944 (mod 8388608): B = 35907958501138 (mod 79164837199872), clock 43, endpoint 384317145119 + 847288609443 z. -/
def route1772 : Chain :=
  ⟨⟨35907958501138, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35907958501138 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 3804974 (mod 8388608): B = 35908241616658 (mod 79164837199872), clock 43, endpoint 128106725087 + 282429536481 z. -/
def route1773 : Chain :=
  ⟨⟨35908241616658, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35908241616658 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 3804993 (mod 8388608): B = 35908420923154 (mod 79164837199872), clock 43, endpoint 42702454928 + 94143178827 z. -/
def route1774 : Chain :=
  ⟨⟨35908420923154, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35908420923154 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 3805183 (mod 8388608): B = 35910213988114 (mod 79164837199872), clock 43, endpoint 128113761746 + 282429536481 z. -/
def route1775 : Chain :=
  ⟨⟨35910213988114, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35910213988114 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 3805343 (mod 8388608): B = 35911723937554 (mod 79164837199872), clock 43, endpoint 42706382888 + 94143178827 z. -/
def route1776 : Chain :=
  ⟨⟨35911723937554, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35911723937554 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 3805345 (mod 8388608): B = 35911742811922 (mod 79164837199872), clock 43, endpoint 128119215998 + 282429536481 z. -/
def route1777 : Chain :=
  ⟨⟨35911742811922, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35911742811922 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 3805379 (mod 8388608): B = 35912063676178 (mod 79164837199872), clock 43, endpoint 1153083246455 + 2541865828329 z. -/
def route1778 : Chain :=
  ⟨⟨35912063676178, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35912063676178 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 3805473 (mod 8388608): B = 35912950771474 (mod 79164837199872), clock 43, endpoint 128123525531 + 282429536481 z. -/
def route1779 : Chain :=
  ⟨⟨35912950771474, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35912950771474 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 3805756 (mod 8388608): B = 35915621494546 (mod 79164837199872), clock 43, endpoint 3459592448219 + 7625597484987 z. -/
def route1780 : Chain :=
  ⟨⟨35915621494546, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35915621494546 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 3806227 (mod 8388608): B = 35920066408210 (mod 79164837199872), clock 43, endpoint 128148911372 + 282429536481 z. -/
def route1781 : Chain :=
  ⟨⟨35920066408210, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35920066408210 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 3806418 (mod 8388608): B = 35921868910354 (mod 79164837199872), clock 43, endpoint 384466026008 + 847288609443 z. -/
def route1782 : Chain :=
  ⟨⟨35921868910354, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35921868910354 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 3806634 (mod 8388608): B = 35923907342098 (mod 79164837199872), clock 43, endpoint 128162614340 + 282429536481 z. -/
def route1783 : Chain :=
  ⟨⟨35923907342098, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35923907342098 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 3806785 (mod 8388608): B = 35925332356882 (mod 79164837199872), clock 43, endpoint 128167698242 + 282429536481 z. -/
def route1784 : Chain :=
  ⟨⟨35925332356882, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35925332356882 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 3806820 (mod 8388608): B = 35925662658322 (mod 79164837199872), clock 43, endpoint 128168876630 + 282429536481 z. -/
def route1785 : Chain :=
  ⟨⟨35925662658322, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35925662658322 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 3806873 (mod 8388608): B = 35926162829074 (mod 79164837199872), clock 43, endpoint 42723553682 + 94143178827 z. -/
def route1786 : Chain :=
  ⟨⟨35926162829074, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35926162829074 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 3807087 (mod 8388608): B = 35928182386450 (mod 79164837199872), clock 43, endpoint 384533598152 + 847288609443 z. -/
def route1787 : Chain :=
  ⟨⟨35928182386450, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35928182386450 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 3807184 (mod 8388608): B = 35929097793298 (mod 79164837199872), clock 43, endpoint 384543395588 + 847288609443 z. -/
def route1788 : Chain :=
  ⟨⟨35929097793298, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35929097793298 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 3807210 (mod 8388608): B = 35929343160082 (mod 79164837199872), clock 43, endpoint 4747481750 + 10460353203 z. -/
def route1789 : Chain :=
  ⟨⟨35929343160082, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35929343160082 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 3807211 (mod 8388608): B = 35929352597266 (mod 79164837199872), clock 43, endpoint 14242448990 + 31381059609 z. -/
def route1790 : Chain :=
  ⟨⟨35929352597266, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35929352597266 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 3807457 (mod 8388608): B = 35931674144530 (mod 79164837199872), clock 43, endpoint 128190323288 + 282429536481 z. -/
def route1791 : Chain :=
  ⟨⟨35931674144530, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35931674144530 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 3807593 (mod 8388608): B = 35932957601554 (mod 79164837199872), clock 43, endpoint 14243878019 + 31381059609 z. -/
def route1792 : Chain :=
  ⟨⟨35932957601554, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35932957601554 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 3808023 (mod 8388608): B = 35937015590674 (mod 79164837199872), clock 43, endpoint 42736459835 + 94143178827 z. -/
def route1793 : Chain :=
  ⟨⟨35937015590674, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35937015590674 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 3808507 (mod 8388608): B = 35941583187730 (mod 79164837199872), clock 43, endpoint 384677024771 + 847288609443 z. -/
def route1794 : Chain :=
  ⟨⟨35941583187730, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35941583187730 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 3808884 (mod 8388608): B = 35945141006098 (mod 79164837199872), clock 43, endpoint 128238367844 + 282429536481 z. -/
def route1795 : Chain :=
  ⟨⟨35945141006098, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35945141006098 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 3809035 (mod 8388608): B = 35946566020882 (mod 79164837199872), clock 43, endpoint 42747817250 + 94143178827 z. -/
def route1796 : Chain :=
  ⟨⟨35946566020882, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35946566020882 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 3809240 (mod 8388608): B = 35948500643602 (mod 79164837199872), clock 43, endpoint 42750117911 + 94143178827 z. -/
def route1797 : Chain :=
  ⟨⟨35948500643602, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35948500643602 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 3809569 (mod 8388608): B = 35951605477138 (mod 79164837199872), clock 43, endpoint 128261430578 + 282429536481 z. -/
def route1798 : Chain :=
  ⟨⟨35951605477138, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35951605477138 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 3810216 (mod 8388608): B = 35957711335186 (mod 79164837199872), clock 43, endpoint 42761071307 + 94143178827 z. -/
def route1799 : Chain :=
  ⟨⟨35957711335186, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35957711335186 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 3810321 (mod 8388608): B = 35958702239506 (mod 79164837199872), clock 43, endpoint 42762249695 + 94143178827 z. -/
def route1800 : Chain :=
  ⟨⟨35958702239506, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35958702239506 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 3810491 (mod 8388608): B = 35960306560786 (mod 79164837199872), clock 43, endpoint 384877418042 + 847288609443 z. -/
def route1801 : Chain :=
  ⟨⟨35960306560786, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35960306560786 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 3810770 (mod 8388608): B = 35962939535122 (mod 79164837199872), clock 43, endpoint 384905598347 + 847288609443 z. -/
def route1802 : Chain :=
  ⟨⟨35962939535122, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35962939535122 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 3810808 (mod 8388608): B = 35963298148114 (mod 79164837199872), clock 43, endpoint 42767715170 + 94143178827 z. -/
def route1803 : Chain :=
  ⟨⟨35963298148114, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35963298148114 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 3811288 (mod 8388608): B = 35967827996434 (mod 79164837199872), clock 43, endpoint 14257700696 + 31381059609 z. -/
def route1804 : Chain :=
  ⟨⟨35967827996434, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35967827996434 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 3811290 (mod 8388608): B = 35967846870802 (mod 79164837199872), clock 43, endpoint 128319373592 + 282429536481 z. -/
def route1805 : Chain :=
  ⟨⟨35967846870802, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35967846870802 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 3811451 (mod 8388608): B = 35969366257426 (mod 79164837199872), clock 43, endpoint 128324794178 + 282429536481 z. -/
def route1806 : Chain :=
  ⟨⟨35969366257426, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35969366257426 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 3811641 (mod 8388608): B = 35971159322386 (mod 79164837199872), clock 43, endpoint 14259021239 + 31381059609 z. -/
def route1807 : Chain :=
  ⟨⟨35971159322386, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35971159322386 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 3811644 (mod 8388608): B = 35971187633938 (mod 79164837199872), clock 43, endpoint 1154981629286 + 2541865828329 z. -/
def route1808 : Chain :=
  ⟨⟨35971187633938, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35971187633938 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 3811913 (mod 8388608): B = 35973726236434 (mod 79164837199872), clock 43, endpoint 128340348896 + 282429536481 z. -/
def route1809 : Chain :=
  ⟨⟨35973726236434, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35973726236434 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 3812041 (mod 8388608): B = 35974934195986 (mod 79164837199872), clock 43, endpoint 128344658429 + 282429536481 z. -/
def route1810 : Chain :=
  ⟨⟨35974934195986, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35974934195986 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 3812056 (mod 8388608): B = 35975075753746 (mod 79164837199872), clock 43, endpoint 128345163452 + 282429536481 z. -/
def route1811 : Chain :=
  ⟨⟨35975075753746, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35975075753746 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 3812208 (mod 8388608): B = 35976510205714 (mod 79164837199872), clock 43, endpoint 385050843065 + 847288609443 z. -/
def route1812 : Chain :=
  ⟨⟨35976510205714, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35976510205714 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 3812399 (mod 8388608): B = 35978312707858 (mod 79164837199872), clock 43, endpoint 14261856851 + 31381059609 z. -/
def route1813 : Chain :=
  ⟨⟨35978312707858, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35978312707858 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 3813046 (mod 8388608): B = 35984418565906 (mod 79164837199872), clock 43, endpoint 42792831665 + 94143178827 z. -/
def route1814 : Chain :=
  ⟨⟨35984418565906, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35984418565906 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 3813071 (mod 8388608): B = 35984654495506 (mod 79164837199872), clock 43, endpoint 42793112234 + 94143178827 z. -/
def route1815 : Chain :=
  ⟨⟨35984654495506, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35984654495506 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 3813373 (mod 8388608): B = 35987504525074 (mod 79164837199872), clock 43, endpoint 14265500501 + 31381059609 z. -/
def route1816 : Chain :=
  ⟨⟨35987504525074, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35987504525074 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 3813956 (mod 8388608): B = 35993006403346 (mod 79164837199872), clock 43, endpoint 128409133079 + 282429536481 z. -/
def route1817 : Chain :=
  ⟨⟨35993006403346, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35993006403346 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 3814315 (mod 8388608): B = 35996394352402 (mod 79164837199872), clock 43, endpoint 14269024442 + 31381059609 z. -/
def route1818 : Chain :=
  ⟨⟨35996394352402, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35996394352402 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 3814512 (mod 8388608): B = 35998253477650 (mod 79164837199872), clock 43, endpoint 128427852611 + 282429536481 z. -/
def route1819 : Chain :=
  ⟨⟨35998253477650, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35998253477650 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 3814845 (mod 8388608): B = 36001396059922 (mod 79164837199872), clock 43, endpoint 42813021377 + 94143178827 z. -/
def route1820 : Chain :=
  ⟨⟨36001396059922, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36001396059922 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 3815595 (mod 8388608): B = 36008473947922 (mod 79164837199872), clock 43, endpoint 128464315301 + 282429536481 z. -/
def route1821 : Chain :=
  ⟨⟨36008473947922, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36008473947922 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 3815678 (mod 8388608): B = 36009257234194 (mod 79164837199872), clock 43, endpoint 385401329282 + 847288609443 z. -/
def route1822 : Chain :=
  ⟨⟨36009257234194, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36009257234194 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 3815742 (mod 8388608): B = 36009861213970 (mod 79164837199872), clock 43, endpoint 128469264527 + 282429536481 z. -/
def route1823 : Chain :=
  ⟨⟨36009861213970, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36009861213970 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 3815775 (mod 8388608): B = 36010172641042 (mod 79164837199872), clock 43, endpoint 4758162059 + 10460353203 z. -/
def route1824 : Chain :=
  ⟨⟨36010172641042, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36010172641042 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 3815808 (mod 8388608): B = 36010484068114 (mod 79164837199872), clock 43, endpoint 14274609626 + 31381059609 z. -/
def route1825 : Chain :=
  ⟨⟨36010484068114, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36010484068114 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 3816887 (mod 8388608): B = 36020666789650 (mod 79164837199872), clock 43, endpoint 14278646072 + 31381059609 z. -/
def route1826 : Chain :=
  ⟨⟨36020666789650, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36020666789650 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 3817070 (mod 8388608): B = 36022393794322 (mod 79164837199872), clock 43, endpoint 385541927786 + 847288609443 z. -/
def route1827 : Chain :=
  ⟨⟨36022393794322, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36022393794322 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 3817298 (mod 8388608): B = 36024545472274 (mod 79164837199872), clock 43, endpoint 128521652285 + 282429536481 z. -/
def route1828 : Chain :=
  ⟨⟨36024545472274, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36024545472274 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 3817551 (mod 8388608): B = 36026933079826 (mod 79164837199872), clock 43, endpoint 4760376680 + 10460353203 z. -/
def route1829 : Chain :=
  ⟨⟨36026933079826, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36026933079826 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 3817661 (mod 8388608): B = 36027971170066 (mod 79164837199872), clock 43, endpoint 128533873850 + 282429536481 z. -/
def route1830 : Chain :=
  ⟨⟨36027971170066, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36027971170066 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 3817890 (mod 8388608): B = 36030132285202 (mod 79164837199872), clock 43, endpoint 128541583874 + 282429536481 z. -/
def route1831 : Chain :=
  ⟨⟨36030132285202, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36030132285202 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 3817970 (mod 8388608): B = 36030887259922 (mod 79164837199872), clock 43, endpoint 128544277331 + 282429536481 z. -/
def route1832 : Chain :=
  ⟨⟨36030887259922, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36030887259922 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 3818154 (mod 8388608): B = 36032623701778 (mod 79164837199872), clock 43, endpoint 42850157429 + 94143178827 z. -/
def route1833 : Chain :=
  ⟨⟨36032623701778, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36032623701778 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 3818781 (mod 8388608): B = 36038540816146 (mod 79164837199872), clock 43, endpoint 42857194088 + 94143178827 z. -/
def route1834 : Chain :=
  ⟨⟨36038540816146, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36038540816146 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 3818813 (mod 8388608): B = 36038842806034 (mod 79164837199872), clock 43, endpoint 385717978937 + 847288609443 z. -/
def route1835 : Chain :=
  ⟨⟨36038842806034, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36038842806034 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 3819293 (mod 8388608): B = 36043372654354 (mod 79164837199872), clock 43, endpoint 128588820392 + 282429536481 z. -/
def route1836 : Chain :=
  ⟨⟨36043372654354, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36043372654354 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 3819375 (mod 8388608): B = 36044146503442 (mod 79164837199872), clock 43, endpoint 14287953467 + 31381059609 z. -/
def route1837 : Chain :=
  ⟨⟨36044146503442, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36044146503442 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 3819491 (mod 8388608): B = 36045241216786 (mod 79164837199872), clock 43, endpoint 128595486701 + 282429536481 z. -/
def route1838 : Chain :=
  ⟨⟨36045241216786, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36045241216786 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 3820242 (mod 8388608): B = 36052328541970 (mod 79164837199872), clock 43, endpoint 42873590513 + 94143178827 z. -/
def route1839 : Chain :=
  ⟨⟨36052328541970, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36052328541970 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 3820288 (mod 8388608): B = 36052762652434 (mod 79164837199872), clock 43, endpoint 385866960824 + 847288609443 z. -/
def route1840 : Chain :=
  ⟨⟨36052762652434, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36052762652434 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 3820427 (mod 8388608): B = 36054074421010 (mod 79164837199872), clock 43, endpoint 42875666720 + 94143178827 z. -/
def route1841 : Chain :=
  ⟨⟨36054074421010, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36054074421010 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 3820450 (mod 8388608): B = 36054291476242 (mod 79164837199872), clock 43, endpoint 42875924843 + 94143178827 z. -/
def route1842 : Chain :=
  ⟨⟨36054291476242, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36054291476242 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 3820745 (mod 8388608): B = 36057075445522 (mod 79164837199872), clock 43, endpoint 128637706655 + 282429536481 z. -/
def route1843 : Chain :=
  ⟨⟨36057075445522, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36057075445522 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 3820834 (mod 8388608): B = 36057915354898 (mod 79164837199872), clock 43, endpoint 42880234376 + 94143178827 z. -/
def route1844 : Chain :=
  ⟨⟨36057915354898, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36057915354898 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 3820865 (mod 8388608): B = 36058207907602 (mod 79164837199872), clock 43, endpoint 385925240522 + 847288609443 z. -/
def route1845 : Chain :=
  ⟨⟨36058207907602, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36058207907602 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 3821022 (mod 8388608): B = 36059689545490 (mod 79164837199872), clock 43, endpoint 128647032752 + 282429536481 z. -/
def route1846 : Chain :=
  ⟨⟨36059689545490, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36059689545490 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 3821103 (mod 8388608): B = 36060453957394 (mod 79164837199872), clock 43, endpoint 4764805922 + 10460353203 z. -/
def route1847 : Chain :=
  ⟨⟨36060453957394, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36060453957394 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 3821266 (mod 8388608): B = 36061992218386 (mod 79164837199872), clock 43, endpoint 128655247799 + 282429536481 z. -/
def route1848 : Chain :=
  ⟨⟨36061992218386, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36061992218386 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 3821300 (mod 8388608): B = 36062313082642 (mod 79164837199872), clock 43, endpoint 128656392518 + 282429536481 z. -/
def route1849 : Chain :=
  ⟨⟨36062313082642, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36062313082642 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 3821657 (mod 8388608): B = 36065682157330 (mod 79164837199872), clock 43, endpoint 4765496744 + 10460353203 z. -/
def route1850 : Chain :=
  ⟨⟨36065682157330, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36065682157330 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 3821878 (mod 8388608): B = 36067767774994 (mod 79164837199872), clock 43, endpoint 42891950918 + 94143178827 z. -/
def route1851 : Chain :=
  ⟨⟨36067767774994, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36067767774994 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 3821913 (mod 8388608): B = 36068098076434 (mod 79164837199872), clock 43, endpoint 42892343714 + 94143178827 z. -/
def route1852 : Chain :=
  ⟨⟨36068098076434, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36068098076434 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 3822050 (mod 8388608): B = 36069390970642 (mod 79164837199872), clock 43, endpoint 386044931063 + 847288609443 z. -/
def route1853 : Chain :=
  ⟨⟨36069390970642, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36069390970642 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 3822190 (mod 8388608): B = 36070712176402 (mod 79164837199872), clock 43, endpoint 42895452413 + 94143178827 z. -/
def route1854 : Chain :=
  ⟨⟨36070712176402, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36070712176402 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 3822255 (mod 8388608): B = 36071325593362 (mod 79164837199872), clock 43, endpoint 529582493 + 1162261467 z. -/
def route1855 : Chain :=
  ⟨⟨36071325593362, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36071325593362 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 3822451 (mod 8388608): B = 36073175281426 (mod 79164837199872), clock 43, endpoint 128695144646 + 282429536481 z. -/
def route1856 : Chain :=
  ⟨⟨36073175281426, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36073175281426 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 3823584 (mod 8388608): B = 36083867610898 (mod 79164837199872), clock 43, endpoint 42911096915 + 94143178827 z. -/
def route1857 : Chain :=
  ⟨⟨36083867610898, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36083867610898 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 3824016 (mod 8388608): B = 36087944474386 (mod 79164837199872), clock 43, endpoint 128747835416 + 282429536481 z. -/
def route1858 : Chain :=
  ⟨⟨36087944474386, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36087944474386 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 3824217 (mod 8388608): B = 36089841348370 (mod 79164837199872), clock 43, endpoint 42918200912 + 94143178827 z. -/
def route1859 : Chain :=
  ⟨⟨36089841348370, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36089841348370 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 3824580 (mod 8388608): B = 36093267046162 (mod 79164837199872), clock 43, endpoint 14307424922 + 31381059609 z. -/
def route1860 : Chain :=
  ⟨⟨36093267046162, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36093267046162 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 3824727 (mod 8388608): B = 36094654312210 (mod 79164837199872), clock 43, endpoint 128771773523 + 282429536481 z. -/
def route1861 : Chain :=
  ⟨⟨36094654312210, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36094654312210 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 3824895 (mod 8388608): B = 36096239759122 (mod 79164837199872), clock 43, endpoint 14308603310 + 31381059609 z. -/
def route1862 : Chain :=
  ⟨⟨36096239759122, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36096239759122 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 3825026 (mod 8388608): B = 36097476030226 (mod 79164837199872), clock 43, endpoint 128781840323 + 282429536481 z. -/
def route1863 : Chain :=
  ⟨⟨36097476030226, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36097476030226 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 3825462 (mod 8388608): B = 36101590642450 (mod 79164837199872), clock 43, endpoint 42932173223 + 94143178827 z. -/
def route1864 : Chain :=
  ⟨⟨36101590642450, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36101590642450 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 3825629 (mod 8388608): B = 36103166652178 (mod 79164837199872), clock 43, endpoint 128802142262 + 282429536481 z. -/
def route1865 : Chain :=
  ⟨⟨36103166652178, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36103166652178 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 3825869 (mod 8388608): B = 36105431576338 (mod 79164837199872), clock 43, endpoint 14312246960 + 31381059609 z. -/
def route1866 : Chain :=
  ⟨⟨36105431576338, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36105431576338 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 3826174 (mod 8388608): B = 36108309917458 (mod 79164837199872), clock 43, endpoint 128820491444 + 282429536481 z. -/
def route1867 : Chain :=
  ⟨⟨36108309917458, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36108309917458 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 3826471 (mod 8388608): B = 36111112761106 (mod 79164837199872), clock 43, endpoint 386491472723 + 847288609443 z. -/
def route1868 : Chain :=
  ⟨⟨36111112761106, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36111112761106 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 3826528 (mod 8388608): B = 36111650680594 (mod 79164837199872), clock 43, endpoint 128832410000 + 282429536481 z. -/
def route1869 : Chain :=
  ⟨⟨36111650680594, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36111650680594 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 3827018 (mod 8388608): B = 36116274900754 (mod 79164837199872), clock 43, endpoint 14316545270 + 31381059609 z. -/
def route1870 : Chain :=
  ⟨⟨36116274900754, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36116274900754 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 3827328 (mod 8388608): B = 36119200427794 (mod 79164837199872), clock 43, endpoint 386578033724 + 847288609443 z. -/
def route1871 : Chain :=
  ⟨⟨36119200427794, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36119200427794 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 3827378 (mod 8388608): B = 36119672286994 (mod 79164837199872), clock 43, endpoint 386583083966 + 847288609443 z. -/
def route1872 : Chain :=
  ⟨⟨36119672286994, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36119672286994 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 3827508 (mod 8388608): B = 36120899120914 (mod 79164837199872), clock 43, endpoint 128865404855 + 282429536481 z. -/
def route1873 : Chain :=
  ⟨⟨36120899120914, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36120899120914 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 3827543 (mod 8388608): B = 36121229422354 (mod 79164837199872), clock 43, endpoint 128866583243 + 282429536481 z. -/
def route1874 : Chain :=
  ⟨⟨36121229422354, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36121229422354 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 3827551 (mod 8388608): B = 36121304919826 (mod 79164837199872), clock 43, endpoint 42955617530 + 94143178827 z. -/
def route1875 : Chain :=
  ⟨⟨36121304919826, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36121304919826 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 3827671 (mod 8388608): B = 36122437381906 (mod 79164837199872), clock 43, endpoint 128870892776 + 282429536481 z. -/
def route1876 : Chain :=
  ⟨⟨36122437381906, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36122437381906 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 3827926 (mod 8388608): B = 36124843863826 (mod 79164837199872), clock 43, endpoint 128879478173 + 282429536481 z. -/
def route1877 : Chain :=
  ⟨⟨36124843863826, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36124843863826 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 3829087 (mod 8388608): B = 36135800434450 (mod 79164837199872), clock 43, endpoint 42972855662 + 94143178827 z. -/
def route1878 : Chain :=
  ⟨⟨36135800434450, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36135800434450 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 3829214 (mod 8388608): B = 36136998956818 (mod 79164837199872), clock 43, endpoint 128922842846 + 282429536481 z. -/
def route1879 : Chain :=
  ⟨⟨36136998956818, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36136998956818 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 3829463 (mod 8388608): B = 36139348815634 (mod 79164837199872), clock 43, endpoint 386793678701 + 847288609443 z. -/
def route1880 : Chain :=
  ⟨⟨36139348815634, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36139348815634 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 3829558 (mod 8388608): B = 36140245348114 (mod 79164837199872), clock 43, endpoint 14326047191 + 31381059609 z. -/
def route1881 : Chain :=
  ⟨⟨36140245348114, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36140245348114 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 3829663 (mod 8388608): B = 36141236252434 (mod 79164837199872), clock 43, endpoint 14326439987 + 31381059609 z. -/
def route1882 : Chain :=
  ⟨⟨36141236252434, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36141236252434 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 3829794 (mod 8388608): B = 36142472523538 (mod 79164837199872), clock 43, endpoint 1160481333746 + 2541865828329 z. -/
def route1883 : Chain :=
  ⟨⟨36142472523538, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36142472523538 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 3830175 (mod 8388608): B = 36146068090642 (mod 79164837199872), clock 43, endpoint 42985066007 + 94143178827 z. -/
def route1884 : Chain :=
  ⟨⟨36146068090642, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36146068090642 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 3830223 (mod 8388608): B = 36146521075474 (mod 79164837199872), clock 43, endpoint 14328534899 + 31381059609 z. -/
def route1885 : Chain :=
  ⟨⟨36146521075474, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36146521075474 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 3830231 (mod 8388608): B = 36146596572946 (mod 79164837199872), clock 43, endpoint 42985694477 + 94143178827 z. -/
def route1886 : Chain :=
  ⟨⟨36146596572946, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36146596572946 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 3830403 (mod 8388608): B = 36148219768594 (mod 79164837199872), clock 43, endpoint 386888623094 + 847288609443 z. -/
def route1887 : Chain :=
  ⟨⟨36148219768594, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36148219768594 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 3830863 (mod 8388608): B = 36152560873234 (mod 79164837199872), clock 43, endpoint 42992787251 + 94143178827 z. -/
def route1888 : Chain :=
  ⟨⟨36152560873234, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36152560873234 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 3830960 (mod 8388608): B = 36153476280082 (mod 79164837199872), clock 43, endpoint 386944882697 + 847288609443 z. -/
def route1889 : Chain :=
  ⟨⟨36153476280082, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36153476280082 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 3831369 (mod 8388608): B = 36157336088338 (mod 79164837199872), clock 43, endpoint 14332821986 + 31381059609 z. -/
def route1890 : Chain :=
  ⟨⟨36157336088338, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36157336088338 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 3831640 (mod 8388608): B = 36159893565202 (mod 79164837199872), clock 43, endpoint 129004521959 + 282429536481 z. -/
def route1891 : Chain :=
  ⟨⟨36159893565202, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36159893565202 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 3831790 (mod 8388608): B = 36161309142802 (mod 79164837199872), clock 43, endpoint 129009572192 + 282429536481 z. -/
def route1892 : Chain :=
  ⟨⟨36161309142802, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36161309142802 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 3832591 (mod 8388608): B = 36168868327186 (mod 79164837199872), clock 43, endpoint 14337393383 + 31381059609 z. -/
def route1893 : Chain :=
  ⟨⟨36168868327186, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36168868327186 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 3832644 (mod 8388608): B = 36169368497938 (mod 79164837199872), clock 43, endpoint 1161344923697 + 2541865828329 z. -/
def route1894 : Chain :=
  ⟨⟨36169368497938, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36169368497938 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 3832820 (mod 8388608): B = 36171029442322 (mod 79164837199872), clock 43, endpoint 387132751388 + 847288609443 z. -/
def route1895 : Chain :=
  ⟨⟨36171029442322, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36171029442322 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 3832939 (mod 8388608): B = 36172152467218 (mod 79164837199872), clock 43, endpoint 129048256982 + 282429536481 z. -/
def route1896 : Chain :=
  ⟨⟨36172152467218, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36172152467218 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 3833021 (mod 8388608): B = 36172926316306 (mod 79164837199872), clock 43, endpoint 43017005927 + 94143178827 z. -/
def route1897 : Chain :=
  ⟨⟨36172926316306, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36172926316306 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 3833252 (mod 8388608): B = 36175106305810 (mod 79164837199872), clock 43, endpoint 129058795136 + 282429536481 z. -/
def route1898 : Chain :=
  ⟨⟨36175106305810, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36175106305810 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 3833279 (mod 8388608): B = 36175361109778 (mod 79164837199872), clock 43, endpoint 129059704181 + 282429536481 z. -/
def route1899 : Chain :=
  ⟨⟨36175361109778, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36175361109778 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 3833588 (mod 8388608): B = 36178277199634 (mod 79164837199872), clock 43, endpoint 1161630968933 + 2541865828329 z. -/
def route1900 : Chain :=
  ⟨⟨36178277199634, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36178277199634 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 3833597 (mod 8388608): B = 36178362134290 (mod 79164837199872), clock 43, endpoint 14341156742 + 31381059609 z. -/
def route1901 : Chain :=
  ⟨⟨36178362134290, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36178362134290 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 3834097 (mod 8388608): B = 36183080726290 (mod 79164837199872), clock 43, endpoint 43029081596 + 94143178827 z. -/
def route1902 : Chain :=
  ⟨⟨36183080726290, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36183080726290 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 3834221 (mod 8388608): B = 36184250937106 (mod 79164837199872), clock 43, endpoint 4781163692 + 10460353203 z. -/
def route1903 : Chain :=
  ⟨⟨36184250937106, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36184250937106 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 3834366 (mod 8388608): B = 36185619328786 (mod 79164837199872), clock 43, endpoint 129096301538 + 282429536481 z. -/
def route1904 : Chain :=
  ⟨⟨36185619328786, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36185619328786 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 3834530 (mod 8388608): B = 36187167026962 (mod 79164837199872), clock 43, endpoint 129101823128 + 282429536481 z. -/
def route1905 : Chain :=
  ⟨⟨36187167026962, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36187167026962 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 3834845 (mod 8388608): B = 36190139739922 (mod 79164837199872), clock 43, endpoint 129112428620 + 282429536481 z. -/
def route1906 : Chain :=
  ⟨⟨36190139739922, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36190139739922 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 3834886 (mod 8388608): B = 36190526664466 (mod 79164837199872), clock 43, endpoint 14345978780 + 31381059609 z. -/
def route1907 : Chain :=
  ⟨⟨36190526664466, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36190526664466 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 3834894 (mod 8388608): B = 36190602161938 (mod 79164837199872), clock 43, endpoint 387342235082 + 847288609443 z. -/
def route1908 : Chain :=
  ⟨⟨36190602161938, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36190602161938 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 3834910 (mod 8388608): B = 36190753156882 (mod 79164837199872), clock 43, endpoint 387343851155 + 847288609443 z. -/
def route1909 : Chain :=
  ⟨⟨36190753156882, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36190753156882 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 3835268 (mod 8388608): B = 36194131668754 (mod 79164837199872), clock 43, endpoint 14347407809 + 31381059609 z. -/
def route1910 : Chain :=
  ⟨⟨36194131668754, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36194131668754 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 3835667 (mod 8388608): B = 36197897105170 (mod 79164837199872), clock 43, endpoint 387420311693 + 847288609443 z. -/
def route1911 : Chain :=
  ⟨⟨36197897105170, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36197897105170 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 3835766 (mod 8388608): B = 36198831386386 (mod 79164837199872), clock 43, endpoint 43047812351 + 94143178827 z. -/
def route1912 : Chain :=
  ⟨⟨36198831386386, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36198831386386 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 3835863 (mod 8388608): B = 36199746793234 (mod 79164837199872), clock 43, endpoint 129146702870 + 282429536481 z. -/
def route1913 : Chain :=
  ⟨⟨36199746793234, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36199746793234 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 3835899 (mod 8388608): B = 36200086531858 (mod 79164837199872), clock 43, endpoint 387443744777 + 847288609443 z. -/
def route1914 : Chain :=
  ⟨⟨36200086531858, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36200086531858 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 3835906 (mod 8388608): B = 36200152592146 (mod 79164837199872), clock 43, endpoint 43049383535 + 94143178827 z. -/
def route1915 : Chain :=
  ⟨⟨36200152592146, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36200152592146 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 3836096 (mod 8388608): B = 36201945657106 (mod 79164837199872), clock 43, endpoint 129154547567 + 282429536481 z. -/
def route1916 : Chain :=
  ⟨⟨36201945657106, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36201945657106 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 3836737 (mod 8388608): B = 36207994892050 (mod 79164837199872), clock 43, endpoint 129176128898 + 282429536481 z. -/
def route1917 : Chain :=
  ⟨⟨36207994892050, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36207994892050 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 3836764 (mod 8388608): B = 36208249696018 (mod 79164837199872), clock 43, endpoint 14353004216 + 31381059609 z. -/
def route1918 : Chain :=
  ⟨⟨36208249696018, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36208249696018 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 3837044 (mod 8388608): B = 36210892107538 (mod 79164837199872), clock 43, endpoint 387559395128 + 847288609443 z. -/
def route1919 : Chain :=
  ⟨⟨36210892107538, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36210892107538 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 3837075 (mod 8388608): B = 36211184660242 (mod 79164837199872), clock 43, endpoint 387562526273 + 847288609443 z. -/
def route1920 : Chain :=
  ⟨⟨36211184660242, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36211184660242 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 3837079 (mod 8388608): B = 36211222408978 (mod 79164837199872), clock 43, endpoint 387562930292 + 847288609443 z. -/
def route1921 : Chain :=
  ⟨⟨36211222408978, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36211222408978 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 3837321 (mod 8388608): B = 36213506207506 (mod 79164837199872), clock 43, endpoint 14355087905 + 31381059609 z. -/
def route1922 : Chain :=
  ⟨⟨36213506207506, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36213506207506 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 3837490 (mod 8388608): B = 36215101091602 (mod 79164837199872), clock 43, endpoint 129201481073 + 282429536481 z. -/
def route1923 : Chain :=
  ⟨⟨36215101091602, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36215101091602 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 3838018 (mod 8388608): B = 36220083924754 (mod 79164837199872), clock 43, endpoint 14357695322 + 31381059609 z. -/
def route1924 : Chain :=
  ⟨⟨36220083924754, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36220083924754 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 3838111 (mod 8388608): B = 36220961582866 (mod 79164837199872), clock 43, endpoint 43074129680 + 94143178827 z. -/
def route1925 : Chain :=
  ⟨⟨36220961582866, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36220961582866 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 3838123 (mod 8388608): B = 36221074829074 (mod 79164837199872), clock 43, endpoint 14358088118 + 31381059609 z. -/
def route1926 : Chain :=
  ⟨⟨36221074829074, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36221074829074 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 3838166 (mod 8388608): B = 36221480627986 (mod 79164837199872), clock 43, endpoint 387672722372 + 847288609443 z. -/
def route1927 : Chain :=
  ⟨⟨36221480627986, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36221480627986 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 3838623 (mod 8388608): B = 36225793421074 (mod 79164837199872), clock 43, endpoint 43079875724 + 94143178827 z. -/
def route1928 : Chain :=
  ⟨⟨36225793421074, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36225793421074 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 3838642 (mod 8388608): B = 36225972727570 (mod 79164837199872), clock 43, endpoint 4786676552 + 10460353203 z. -/
def route1929 : Chain :=
  ⟨⟨36225972727570, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36225972727570 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 3838825 (mod 8388608): B = 36227699732242 (mod 79164837199872), clock 43, endpoint 4786904747 + 10460353203 z. -/
def route1930 : Chain :=
  ⟨⟨36227699732242, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36227699732242 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 3838967 (mod 8388608): B = 36229039812370 (mod 79164837199872), clock 43, endpoint 387753627116 + 847288609443 z. -/
def route1931 : Chain :=
  ⟨⟨36229039812370, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36229039812370 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 3839215 (mod 8388608): B = 36231380234002 (mod 79164837199872), clock 43, endpoint 43086519587 + 94143178827 z. -/
def route1932 : Chain :=
  ⟨⟨36231380234002, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36231380234002 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 3839419 (mod 8388608): B = 36233305419538 (mod 79164837199872), clock 43, endpoint 3490193531045 + 7625597484987 z. -/
def route1933 : Chain :=
  ⟨⟨36233305419538, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36233305419538 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 3839460 (mod 8388608): B = 36233692344082 (mod 79164837199872), clock 43, endpoint 129267807473 + 282429536481 z. -/
def route1934 : Chain :=
  ⟨⟨36233692344082, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36233692344082 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 3839614 (mod 8388608): B = 36235145670418 (mod 79164837199872), clock 43, endpoint 1163456931413 + 2541865828329 z. -/
def route1935 : Chain :=
  ⟨⟨36235145670418, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36235145670418 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 3839689 (mod 8388608): B = 36235853459218 (mod 79164837199872), clock 43, endpoint 14363946389 + 31381059609 z. -/
def route1936 : Chain :=
  ⟨⟨36235853459218, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36235853459218 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 3840281 (mod 8388608): B = 36241440272146 (mod 79164837199872), clock 43, endpoint 14366161010 + 31381059609 z. -/
def route1937 : Chain :=
  ⟨⟨36241440272146, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36241440272146 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 3840382 (mod 8388608): B = 36242393427730 (mod 79164837199872), clock 43, endpoint 387896548727 + 847288609443 z. -/
def route1938 : Chain :=
  ⟨⟨36242393427730, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36242393427730 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 3840879 (mod 8388608): B = 36247083708178 (mod 79164837199872), clock 43, endpoint 14368398077 + 31381059609 z. -/
def route1939 : Chain :=
  ⟨⟨36247083708178, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36247083708178 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 3840916 (mod 8388608): B = 36247432883986 (mod 79164837199872), clock 43, endpoint 387950485223 + 847288609443 z. -/
def route1940 : Chain :=
  ⟨⟨36247432883986, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36247432883986 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 3841058 (mod 8388608): B = 36248772964114 (mod 79164837199872), clock 43, endpoint 43107203099 + 94143178827 z. -/
def route1941 : Chain :=
  ⟨⟨36248772964114, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36248772964114 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 3841224 (mod 8388608): B = 36250339536658 (mod 79164837199872), clock 43, endpoint 129327198221 + 282429536481 z. -/
def route1942 : Chain :=
  ⟨⟨36250339536658, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36250339536658 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 3841911 (mod 8388608): B = 36256822882066 (mod 79164837199872), clock 43, endpoint 129350328293 + 282429536481 z. -/
def route1943 : Chain :=
  ⟨⟨36256822882066, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36256822882066 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 3842188 (mod 8388608): B = 36259436982034 (mod 79164837199872), clock 43, endpoint 129359654390 + 282429536481 z. -/
def route1944 : Chain :=
  ⟨⟨36259436982034, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36259436982034 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 3842292 (mod 8388608): B = 36260418449170 (mod 79164837199872), clock 43, endpoint 129363155885 + 282429536481 z. -/
def route1945 : Chain :=
  ⟨⟨36260418449170, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36260418449170 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 3842446 (mod 8388608): B = 36261871775506 (mod 79164837199872), clock 43, endpoint 129368340791 + 282429536481 z. -/
def route1946 : Chain :=
  ⟨⟨36261871775506, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36261871775506 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 3842850 (mod 8388608): B = 36265684397842 (mod 79164837199872), clock 43, endpoint 129381942755 + 282429536481 z. -/
def route1947 : Chain :=
  ⟨⟨36265684397842, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36265684397842 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 3843179 (mod 8388608): B = 36268789231378 (mod 79164837199872), clock 43, endpoint 388179058799 + 847288609443 z. -/
def route1948 : Chain :=
  ⟨⟨36268789231378, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36268789231378 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 3843362 (mod 8388608): B = 36270516236050 (mod 79164837199872), clock 43, endpoint 43133060297 + 94143178827 z. -/
def route1949 : Chain :=
  ⟨⟨36270516236050, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36270516236050 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 3843531 (mod 8388608): B = 36272111120146 (mod 79164837199872), clock 43, endpoint 43134956939 + 94143178827 z. -/
def route1950 : Chain :=
  ⟨⟨36272111120146, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36272111120146 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 3843553 (mod 8388608): B = 36272318738194 (mod 79164837199872), clock 43, endpoint 14378401280 + 31381059609 z. -/
def route1951 : Chain :=
  ⟨⟨36272318738194, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36272318738194 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 3843634 (mod 8388608): B = 36273083150098 (mod 79164837199872), clock 43, endpoint 43136112881 + 94143178827 z. -/
def route1952 : Chain :=
  ⟨⟨36273083150098, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36273083150098 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 3843928 (mod 8388608): B = 36275857682194 (mod 79164837199872), clock 43, endpoint 129418237100 + 282429536481 z. -/
def route1953 : Chain :=
  ⟨⟨36275857682194, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36275857682194 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 3844057 (mod 8388608): B = 36277075078930 (mod 79164837199872), clock 43, endpoint 4793428901 + 10460353203 z. -/
def route1954 : Chain :=
  ⟨⟨36277075078930, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36277075078930 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 3844416 (mod 8388608): B = 36280463027986 (mod 79164837199872), clock 43, endpoint 129434667194 + 282429536481 z. -/
def route1955 : Chain :=
  ⟨⟨36280463027986, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36280463027986 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 3845008 (mod 8388608): B = 36286049840914 (mod 79164837199872), clock 43, endpoint 129454598783 + 282429536481 z. -/
def route1956 : Chain :=
  ⟨⟨36286049840914, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36286049840914 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 3845234 (mod 8388608): B = 36288182644498 (mod 79164837199872), clock 43, endpoint 388386623405 + 847288609443 z. -/
def route1957 : Chain :=
  ⟨⟨36288182644498, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36288182644498 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 3845409 (mod 8388608): B = 36289834151698 (mod 79164837199872), clock 43, endpoint 43156033247 + 94143178827 z. -/
def route1958 : Chain :=
  ⟨⟨36289834151698, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36289834151698 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 3845495 (mod 8388608): B = 36290645749522 (mod 79164837199872), clock 43, endpoint 129470995208 + 282429536481 z. -/
def route1959 : Chain :=
  ⟨⟨36290645749522, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36290645749522 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 3845627 (mod 8388608): B = 36291891457810 (mod 79164837199872), clock 43, endpoint 388426318238 + 847288609443 z. -/
def route1960 : Chain :=
  ⟨⟨36291891457810, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36291891457810 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 3846383 (mod 8388608): B = 36299025968914 (mod 79164837199872), clock 43, endpoint 388502677775 + 847288609443 z. -/
def route1961 : Chain :=
  ⟨⟨36299025968914, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36299025968914 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 3846662 (mod 8388608): B = 36301658943250 (mod 79164837199872), clock 43, endpoint 43170095342 + 94143178827 z. -/
def route1962 : Chain :=
  ⟨⟨36301658943250, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36301658943250 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 3846818 (mod 8388608): B = 36303131143954 (mod 79164837199872), clock 43, endpoint 129515538269 + 282429536481 z. -/
def route1963 : Chain :=
  ⟨⟨36303131143954, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36303131143954 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 3847305 (mod 8388608): B = 36307727052562 (mod 79164837199872), clock 43, endpoint 129531934694 + 282429536481 z. -/
def route1964 : Chain :=
  ⟨⟨36307727052562, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36307727052562 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 3847314 (mod 8388608): B = 36307811987218 (mod 79164837199872), clock 43, endpoint 4797490286 + 10460353203 z. -/
def route1965 : Chain :=
  ⟨⟨36307811987218, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36307811987218 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 3847428 (mod 8388608): B = 36308887826194 (mod 79164837199872), clock 43, endpoint 43178691962 + 94143178827 z. -/
def route1966 : Chain :=
  ⟨⟨36308887826194, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36308887826194 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 3847465 (mod 8388608): B = 36309237002002 (mod 79164837199872), clock 43, endpoint 43179107204 + 94143178827 z. -/
def route1967 : Chain :=
  ⟨⟨36309237002002, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36309237002002 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 3847568 (mod 8388608): B = 36310209031954 (mod 79164837199872), clock 43, endpoint 43180263146 + 94143178827 z. -/
def route1968 : Chain :=
  ⟨⟨36310209031954, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36310209031954 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 3847630 (mod 8388608): B = 36310794137362 (mod 79164837199872), clock 43, endpoint 14393652986 + 31381059609 z. -/
def route1969 : Chain :=
  ⟨⟨36310794137362, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36310794137362 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 3848001 (mod 8388608): B = 36314295332626 (mod 79164837199872), clock 43, endpoint 129555367778 + 282429536481 z. -/
def route1970 : Chain :=
  ⟨⟨36314295332626, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36314295332626 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 3848384 (mod 8388608): B = 36317909774098 (mod 79164837199872), clock 43, endpoint 129568262708 + 282429536481 z. -/
def route1971 : Chain :=
  ⟨⟨36317909774098, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36317909774098 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 3848507 (mod 8388608): B = 36319070547730 (mod 79164837199872), clock 43, endpoint 43190801300 + 94143178827 z. -/
def route1972 : Chain :=
  ⟨⟨36319070547730, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36319070547730 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 3848702 (mod 8388608): B = 36320910798610 (mod 79164837199872), clock 43, endpoint 388736907608 + 847288609443 z. -/
def route1973 : Chain :=
  ⟨⟨36320910798610, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36320910798610 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 3848993 (mod 8388608): B = 36323657019154 (mod 79164837199872), clock 43, endpoint 388766299970 + 847288609443 z. -/
def route1974 : Chain :=
  ⟨⟨36323657019154, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36323657019154 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 3849053 (mod 8388608): B = 36324223250194 (mod 79164837199872), clock 43, endpoint 14398976306 + 31381059609 z. -/
def route1975 : Chain :=
  ⟨⟨36324223250194, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36324223250194 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 3849195 (mod 8388608): B = 36325563330322 (mod 79164837199872), clock 43, endpoint 4799835839 + 10460353203 z. -/
def route1976 : Chain :=
  ⟨⟨36325563330322, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36325563330322 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 3849480 (mod 8388608): B = 36328252927762 (mod 79164837199872), clock 43, endpoint 388815489245 + 847288609443 z. -/
def route1977 : Chain :=
  ⟨⟨36328252927762, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36328252927762 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 3849693 (mod 8388608): B = 36330263047954 (mod 79164837199872), clock 43, endpoint 43204111472 + 94143178827 z. -/
def route1978 : Chain :=
  ⟨⟨36330263047954, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36330263047954 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 3850097 (mod 8388608): B = 36334075670290 (mod 79164837199872), clock 43, endpoint 14402881820 + 31381059609 z. -/
def route1979 : Chain :=
  ⟨⟨36334075670290, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36334075670290 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 3850409 (mod 8388608): B = 36337020071698 (mod 79164837199872), clock 43, endpoint 129636440867 + 282429536481 z. -/
def route1980 : Chain :=
  ⟨⟨36337020071698, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36337020071698 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 3850713 (mod 8388608): B = 36339888975634 (mod 79164837199872), clock 43, endpoint 14405186225 + 31381059609 z. -/
def route1981 : Chain :=
  ⟨⟨36339888975634, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36339888975634 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 3850785 (mod 8388608): B = 36340568452882 (mod 79164837199872), clock 43, endpoint 1166841901028 + 2541865828329 z. -/
def route1982 : Chain :=
  ⟨⟨36340568452882, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36340568452882 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 3850900 (mod 8388608): B = 36341653729042 (mod 79164837199872), clock 43, endpoint 388958915879 + 847288609443 z. -/
def route1983 : Chain :=
  ⟨⟨36341653729042, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36341653729042 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 3851100 (mod 8388608): B = 36343541165842 (mod 79164837199872), clock 43, endpoint 129659705606 + 282429536481 z. -/
def route1984 : Chain :=
  ⟨⟨36343541165842, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36343541165842 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 3851497 (mod 8388608): B = 36347287727890 (mod 79164837199872), clock 43, endpoint 14408119100 + 31381059609 z. -/
def route1985 : Chain :=
  ⟨⟨36347287727890, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36347287727890 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 3852290 (mod 8388608): B = 36354771414802 (mod 79164837199872), clock 43, endpoint 14411085644 + 31381059609 z. -/
def route1986 : Chain :=
  ⟨⟨36354771414802, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36354771414802 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 3852538 (mod 8388608): B = 36357111836434 (mod 79164837199872), clock 43, endpoint 14412013391 + 31381059609 z. -/
def route1987 : Chain :=
  ⟨⟨36357111836434, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36357111836434 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 3853439 (mod 8388608): B = 36365614739218 (mod 79164837199872), clock 43, endpoint 14415383954 + 31381059609 z. -/
def route1988 : Chain :=
  ⟨⟨36365614739218, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36365614739218 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 3853520 (mod 8388608): B = 36366379151122 (mod 79164837199872), clock 43, endpoint 43247060903 + 94143178827 z. -/
def route1989 : Chain :=
  ⟨⟨36366379151122, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36366379151122 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 3854139 (mod 8388608): B = 36372220768018 (mod 79164837199872), clock 43, endpoint 129762023339 + 282429536481 z. -/
def route1990 : Chain :=
  ⟨⟨36372220768018, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36372220768018 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 3854326 (mod 8388608): B = 36373985521426 (mod 79164837199872), clock 43, endpoint 389304957890 + 847288609443 z. -/
def route1991 : Chain :=
  ⟨⟨36373985521426, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36373985521426 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 3854476 (mod 8388608): B = 36375401099026 (mod 79164837199872), clock 43, endpoint 129773369531 + 282429536481 z. -/
def route1992 : Chain :=
  ⟨⟨36375401099026, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36375401099026 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 3854487 (mod 8388608): B = 36375504908050 (mod 79164837199872), clock 43, endpoint 129773739881 + 282429536481 z. -/
def route1993 : Chain :=
  ⟨⟨36375504908050, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36375504908050 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 3854658 (mod 8388608): B = 36377118666514 (mod 79164837199872), clock 43, endpoint 14419944128 + 31381059609 z. -/
def route1994 : Chain :=
  ⟨⟨36377118666514, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36377118666514 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 3854739 (mod 8388608): B = 36377883078418 (mod 79164837199872), clock 43, endpoint 43260741425 + 94143178827 z. -/
def route1995 : Chain :=
  ⟨⟨36377883078418, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36377883078418 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 3854771 (mod 8388608): B = 36378185068306 (mod 79164837199872), clock 43, endpoint 389349904970 + 847288609443 z. -/
def route1996 : Chain :=
  ⟨⟨36378185068306, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36378185068306 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 3855257 (mod 8388608): B = 36382771539730 (mod 79164837199872), clock 43, endpoint 129799664414 + 282429536481 z. -/
def route1997 : Chain :=
  ⟨⟨36382771539730, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36382771539730 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 3855346 (mod 8388608): B = 36383611449106 (mod 79164837199872), clock 43, endpoint 1168223947976 + 2541865828329 z. -/
def route1998 : Chain :=
  ⟨⟨36383611449106, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36383611449106 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 3856112 (mod 8388608): B = 36390840332050 (mod 79164837199872), clock 43, endpoint 129828450746 + 282429536481 z. -/
def route1999 : Chain :=
  ⟨⟨36390840332050, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36390840332050 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 3856224 (mod 8388608): B = 36391897296658 (mod 79164837199872), clock 43, endpoint 14425802399 + 31381059609 z. -/
def route2000 : Chain :=
  ⟨⟨36391897296658, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36391897296658 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 3856897 (mod 8388608): B = 36398248521490 (mod 79164837199872), clock 43, endpoint 43284960101 + 94143178827 z. -/
def route2001 : Chain :=
  ⟨⟨36398248521490, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36398248521490 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 3857384 (mod 8388608): B = 36402844430098 (mod 79164837199872), clock 43, endpoint 43290425576 + 94143178827 z. -/
def route2002 : Chain :=
  ⟨⟨36402844430098, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36402844430098 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 3857771 (mod 8388608): B = 36406496620306 (mod 79164837199872), clock 43, endpoint 43294768778 + 94143178827 z. -/
def route2003 : Chain :=
  ⟨⟨36406496620306, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36406496620306 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 3857783 (mod 8388608): B = 36406609866514 (mod 79164837199872), clock 43, endpoint 129884710349 + 282429536481 z. -/
def route2004 : Chain :=
  ⟨⟨36406609866514, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36406609866514 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 3857853 (mod 8388608): B = 36407270469394 (mod 79164837199872), clock 43, endpoint 129887067125 + 282429536481 z. -/
def route2005 : Chain :=
  ⟨⟨36407270469394, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36407270469394 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 3858143 (mod 8388608): B = 36410007252754 (mod 79164837199872), clock 43, endpoint 14432981213 + 31381059609 z. -/
def route2006 : Chain :=
  ⟨⟨36410007252754, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36410007252754 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 3858430 (mod 8388608): B = 36412715724562 (mod 79164837199872), clock 43, endpoint 43302164564 + 94143178827 z. -/
def route2007 : Chain :=
  ⟨⟨36412715724562, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36412715724562 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 3858602 (mod 8388608): B = 36414338920210 (mod 79164837199872), clock 43, endpoint 389736853877 + 847288609443 z. -/
def route2008 : Chain :=
  ⟨⟨36414338920210, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36414338920210 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 3858708 (mod 8388608): B = 36415339261714 (mod 79164837199872), clock 43, endpoint 389747560367 + 847288609443 z. -/
def route2009 : Chain :=
  ⟨⟨36415339261714, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36415339261714 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 3858767 (mod 8388608): B = 36415896055570 (mod 79164837199872), clock 43, endpoint 14435315543 + 31381059609 z. -/
def route2010 : Chain :=
  ⟨⟨36415896055570, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36415896055570 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 3859094 (mod 8388608): B = 36418982014738 (mod 79164837199872), clock 43, endpoint 129928849391 + 282429536481 z. -/
def route2011 : Chain :=
  ⟨⟨36418982014738, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36418982014738 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 3859183 (mod 8388608): B = 36419821924114 (mod 79164837199872), clock 43, endpoint 4812290588 + 10460353203 z. -/
def route2012 : Chain :=
  ⟨⟨36419821924114, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36419821924114 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 3859350 (mod 8388608): B = 36421397933842 (mod 79164837199872), clock 43, endpoint 129937468457 + 282429536481 z. -/
def route2013 : Chain :=
  ⟨⟨36421397933842, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36421397933842 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 3860541 (mod 8388608): B = 36432637619986 (mod 79164837199872), clock 43, endpoint 14441951924 + 31381059609 z. -/
def route2014 : Chain :=
  ⟨⟨36432637619986, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36432637619986 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 3860577 (mod 8388608): B = 36432977358610 (mod 79164837199872), clock 43, endpoint 4814028866 + 10460353203 z. -/
def route2015 : Chain :=
  ⟨⟨36432977358610, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36432977358610 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 3860898 (mod 8388608): B = 36436006694674 (mod 79164837199872), clock 43, endpoint 389968760603 + 847288609443 z. -/
def route2016 : Chain :=
  ⟨⟨36436006694674, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36436006694674 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 3861153 (mod 8388608): B = 36438413176594 (mod 79164837199872), clock 43, endpoint 389994516794 + 847288609443 z. -/
def route2017 : Chain :=
  ⟨⟨36438413176594, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36438413176594 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 3861202 (mod 8388608): B = 36438875598610 (mod 79164837199872), clock 43, endpoint 14444424668 + 31381059609 z. -/
def route2018 : Chain :=
  ⟨⟨36438875598610, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36438875598610 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 3861266 (mod 8388608): B = 36439479578386 (mod 79164837199872), clock 43, endpoint 130001976776 + 282429536481 z. -/
def route2019 : Chain :=
  ⟨⟨36439479578386, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36439479578386 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 3861298 (mod 8388608): B = 36439781568274 (mod 79164837199872), clock 43, endpoint 1170027487415 + 2541865828329 z. -/
def route2020 : Chain :=
  ⟨⟨36439781568274, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36439781568274 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 3861318 (mod 8388608): B = 36439970311954 (mod 79164837199872), clock 43, endpoint 43334575841 + 94143178827 z. -/
def route2021 : Chain :=
  ⟨⟨36439970311954, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36439970311954 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 3861551 (mod 8388608): B = 36442169175826 (mod 79164837199872), clock 43, endpoint 4815243416 + 10460353203 z. -/
def route2022 : Chain :=
  ⟨⟨36442169175826, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36442169175826 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 3861664 (mod 8388608): B = 36443235577618 (mod 79164837199872), clock 43, endpoint 390046130183 + 847288609443 z. -/
def route2023 : Chain :=
  ⟨⟨36443235577618, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36443235577618 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 3861840 (mod 8388608): B = 36444896522002 (mod 79164837199872), clock 43, endpoint 43340434112 + 94143178827 z. -/
def route2024 : Chain :=
  ⟨⟨36444896522002, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36444896522002 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 3862014 (mod 8388608): B = 36446538592018 (mod 79164837199872), clock 43, endpoint 43342386869 + 94143178827 z. -/
def route2025 : Chain :=
  ⟨⟨36446538592018, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36446538592018 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 3862116 (mod 8388608): B = 36447501184786 (mod 79164837199872), clock 43, endpoint 3510826058648 + 7625597484987 z. -/
def route2026 : Chain :=
  ⟨⟨36447501184786, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36447501184786 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 3862458 (mod 8388608): B = 36450728701714 (mod 79164837199872), clock 43, endpoint 4816374419 + 10460353203 z. -/
def route2027 : Chain :=
  ⟨⟨36450728701714, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36450728701714 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 3862772 (mod 8388608): B = 36453691977490 (mod 79164837199872), clock 43, endpoint 130052681120 + 282429536481 z. -/
def route2028 : Chain :=
  ⟨⟨36453691977490, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36453691977490 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 3863163 (mod 8388608): B = 36457381916434 (mod 79164837199872), clock 43, endpoint 43355281799 + 94143178827 z. -/
def route2029 : Chain :=
  ⟨⟨36457381916434, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36457381916434 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 3863271 (mod 8388608): B = 36458401132306 (mod 79164837199872), clock 43, endpoint 43356493856 + 94143178827 z. -/
def route2030 : Chain :=
  ⟨⟨36458401132306, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36458401132306 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 3863616 (mod 8388608): B = 36461656960786 (mod 79164837199872), clock 43, endpoint 43360365701 + 94143178827 z. -/
def route2031 : Chain :=
  ⟨⟨36461656960786, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36461656960786 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 3863636 (mod 8388608): B = 36461845704466 (mod 79164837199872), clock 43, endpoint 390245311397 + 847288609443 z. -/
def route2032 : Chain :=
  ⟨⟨36461845704466, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36461845704466 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 3864048 (mod 8388608): B = 36465733824274 (mod 79164837199872), clock 43, endpoint 1170860775968 + 2541865828329 z. -/
def route2033 : Chain :=
  ⟨⟨36465733824274, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36465733824274 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 3864068 (mod 8388608): B = 36465922567954 (mod 79164837199872), clock 43, endpoint 43365438380 + 94143178827 z. -/
def route2034 : Chain :=
  ⟨⟨36465922567954, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36465922567954 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 3864167 (mod 8388608): B = 36466856849170 (mod 79164837199872), clock 43, endpoint 4818505493 + 10460353203 z. -/
def route2035 : Chain :=
  ⟨⟨36466856849170, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36466856849170 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 3864576 (mod 8388608): B = 36470716657426 (mod 79164837199872), clock 43, endpoint 390340255790 + 847288609443 z. -/
def route2036 : Chain :=
  ⟨⟨36470716657426, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36470716657426 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 3864594 (mod 8388608): B = 36470886526738 (mod 79164837199872), clock 43, endpoint 130114024625 + 282429536481 z. -/
def route2037 : Chain :=
  ⟨⟨36470886526738, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36470886526738 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 3864754 (mod 8388608): B = 36472396476178 (mod 79164837199872), clock 43, endpoint 14457712394 + 31381059609 z. -/
def route2038 : Chain :=
  ⟨⟨36472396476178, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36472396476178 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 3865629 (mod 8388608): B = 36480654012178 (mod 79164837199872), clock 43, endpoint 14460985694 + 31381059609 z. -/
def route2039 : Chain :=
  ⟨⟨36480654012178, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36480654012178 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 3865905 (mod 8388608): B = 36483258674962 (mod 79164837199872), clock 43, endpoint 4820672729 + 10460353203 z. -/
def route2040 : Chain :=
  ⟨⟨36483258674962, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36483258674962 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 3866002 (mod 8388608): B = 36484174081810 (mod 79164837199872), clock 43, endpoint 130161429488 + 282429536481 z. -/
def route2041 : Chain :=
  ⟨⟨36484174081810, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36484174081810 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 3866110 (mod 8388608): B = 36485193297682 (mod 79164837199872), clock 43, endpoint 14462785073 + 31381059609 z. -/
def route2042 : Chain :=
  ⟨⟨36485193297682, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36485193297682 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 3866317 (mod 8388608): B = 36487146794770 (mod 79164837199872), clock 43, endpoint 130172034980 + 282429536481 z. -/
def route2043 : Chain :=
  ⟨⟨36487146794770, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36487146794770 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 3866401 (mod 8388608): B = 36487939518226 (mod 79164837199872), clock 43, endpoint 43391621036 + 94143178827 z. -/
def route2044 : Chain :=
  ⟨⟨36487939518226, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36487939518226 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 3866462 (mod 8388608): B = 36488515186450 (mod 79164837199872), clock 43, endpoint 130176916868 + 282429536481 z. -/
def route2045 : Chain :=
  ⟨⟨36488515186450, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36488515186450 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 3866680 (mod 8388608): B = 36490572492562 (mod 79164837199872), clock 43, endpoint 43394752181 + 94143178827 z. -/
def route2046 : Chain :=
  ⟨⟨36490572492562, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36490572492562 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 3866785 (mod 8388608): B = 36491563396882 (mod 79164837199872), clock 43, endpoint 43395930569 + 94143178827 z. -/
def route2047 : Chain :=
  ⟨⟨36491563396882, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36491563396882 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 3867390 (mod 8388608): B = 36497272893202 (mod 79164837199872), clock 43, endpoint 1171873448822 + 2541865828329 z. -/
def route2048 : Chain :=
  ⟨⟨36497272893202, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36497272893202 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 3867399 (mod 8388608): B = 36497357827858 (mod 79164837199872), clock 43, endpoint 14467607111 + 31381059609 z. -/
def route2049 : Chain :=
  ⟨⟨36497357827858, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36497357827858 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 3867794 (mod 8388608): B = 36501085515538 (mod 79164837199872), clock 43, endpoint 43407254315 + 94143178827 z. -/
def route2050 : Chain :=
  ⟨⟨36501085515538, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36501085515538 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 3867879 (mod 8388608): B = 36501887676178 (mod 79164837199872), clock 43, endpoint 130224624743 + 282429536481 z. -/
def route2051 : Chain :=
  ⟨⟨36501887676178, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36501887676178 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 3867967 (mod 8388608): B = 36502718148370 (mod 79164837199872), clock 43, endpoint 43409195849 + 94143178827 z. -/
def route2052 : Chain :=
  ⟨⟨36502718148370, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36502718148370 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 3868036 (mod 8388608): B = 36503369314066 (mod 79164837199872), clock 43, endpoint 390689731964 + 847288609443 z. -/
def route2053 : Chain :=
  ⟨⟨36503369314066, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36503369314066 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 3868201 (mod 8388608): B = 36504926449426 (mod 79164837199872), clock 43, endpoint 14470607324 + 31381059609 z. -/
def route2054 : Chain :=
  ⟨⟨36504926449426, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36504926449426 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 3868386 (mod 8388608): B = 36506672328466 (mod 79164837199872), clock 43, endpoint 43413898178 + 94143178827 z. -/
def route2055 : Chain :=
  ⟨⟨36506672328466, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36506672328466 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 3868512 (mod 8388608): B = 36507861413650 (mod 79164837199872), clock 43, endpoint 4823923583 + 10460353203 z. -/
def route2056 : Chain :=
  ⟨⟨36507861413650, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36507861413650 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 3868583 (mod 8388608): B = 36508531453714 (mod 79164837199872), clock 43, endpoint 14472036353 + 31381059609 z. -/
def route2057 : Chain :=
  ⟨⟨36508531453714, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36508531453714 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 3868594 (mod 8388608): B = 36508635262738 (mod 79164837199872), clock 43, endpoint 43416232508 + 94143178827 z. -/
def route2058 : Chain :=
  ⟨⟨36508635262738, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36508635262738 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 3869070 (mod 8388608): B = 36513127362322 (mod 79164837199872), clock 43, endpoint 14473858178 + 31381059609 z. -/
def route2059 : Chain :=
  ⟨⟨36513127362322, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36513127362322 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 3869376 (mod 8388608): B = 36516015140626 (mod 79164837199872), clock 43, endpoint 130275026075 + 282429536481 z. -/
def route2060 : Chain :=
  ⟨⟨36516015140626, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36516015140626 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 3869831 (mod 8388608): B = 36520309059346 (mod 79164837199872), clock 43, endpoint 130290345119 + 282429536481 z. -/
def route2061 : Chain :=
  ⟨⟨36520309059346, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36520309059346 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 3870022 (mod 8388608): B = 36522111561490 (mod 79164837199872), clock 43, endpoint 43432258583 + 94143178827 z. -/
def route2062 : Chain :=
  ⟨⟨36522111561490, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36522111561490 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 3870088 (mod 8388608): B = 36522734415634 (mod 79164837199872), clock 43, endpoint 390896993549 + 847288609443 z. -/
def route2063 : Chain :=
  ⟨⟨36522734415634, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36522734415634 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 3870160 (mod 8388608): B = 36523413892882 (mod 79164837199872), clock 43, endpoint 43433807321 + 94143178827 z. -/
def route2064 : Chain :=
  ⟨⟨36523413892882, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36523413892882 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 3870230 (mod 8388608): B = 36524074495762 (mod 79164837199872), clock 43, endpoint 43434592913 + 94143178827 z. -/
def route2065 : Chain :=
  ⟨⟨36524074495762, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36524074495762 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 3870337 (mod 8388608): B = 36525084274450 (mod 79164837199872), clock 43, endpoint 43435793747 + 94143178827 z. -/
def route2066 : Chain :=
  ⟨⟨36525084274450, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36525084274450 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 3870523 (mod 8388608): B = 36526839590674 (mod 79164837199872), clock 43, endpoint 1172822791745 + 2541865828329 z. -/
def route2067 : Chain :=
  ⟨⟨36526839590674, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36526839590674 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 3870883 (mod 8388608): B = 36530236976914 (mod 79164837199872), clock 43, endpoint 130325764088 + 282429536481 z. -/
def route2068 : Chain :=
  ⟨⟨36530236976914, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36530236976914 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 3871376 (mod 8388608): B = 36534889508626 (mod 79164837199872), clock 43, endpoint 391027087568 + 847288609443 z. -/
def route2069 : Chain :=
  ⟨⟨36534889508626, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36534889508626 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 3871406 (mod 8388608): B = 36535172624146 (mod 79164837199872), clock 43, endpoint 14482596953 + 31381059609 z. -/
def route2070 : Chain :=
  ⟨⟨36535172624146, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36535172624146 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 3872169 (mod 8388608): B = 36542373195538 (mod 79164837199872), clock 43, endpoint 4828483757 + 10460353203 z. -/
def route2071 : Chain :=
  ⟨⟨36542373195538, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36542373195538 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 3872285 (mod 8388608): B = 36543467908882 (mod 79164837199872), clock 43, endpoint 43457655647 + 94143178827 z. -/
def route2072 : Chain :=
  ⟨⟨36543467908882, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36543467908882 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 3872369 (mod 8388608): B = 36544260632338 (mod 79164837199872), clock 43, endpoint 130375795070 + 282429536481 z. -/
def route2073 : Chain :=
  ⟨⟨36544260632338, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36544260632338 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 3872457 (mod 8388608): B = 36545091104530 (mod 79164837199872), clock 43, endpoint 391136273624 + 847288609443 z. -/
def route2074 : Chain :=
  ⟨⟨36545091104530, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36545091104530 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 3872768 (mod 8388608): B = 36548026068754 (mod 79164837199872), clock 43, endpoint 3520509174650 + 7625597484987 z. -/
def route2075 : Chain :=
  ⟨⟨36548026068754, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36548026068754 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 3872910 (mod 8388608): B = 36549366148882 (mod 79164837199872), clock 43, endpoint 43464669860 + 94143178827 z. -/
def route2076 : Chain :=
  ⟨⟨36549366148882, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36549366148882 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 3873006 (mod 8388608): B = 36550272118546 (mod 79164837199872), clock 43, endpoint 1173575175554 + 2541865828329 z. -/
def route2077 : Chain :=
  ⟨⟨36550272118546, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36550272118546 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 3873258 (mod 8388608): B = 36552650288914 (mod 79164837199872), clock 43, endpoint 14489525126 + 31381059609 z. -/
def route2078 : Chain :=
  ⟨⟨36552650288914, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36552650288914 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 3873978 (mod 8388608): B = 36559445061394 (mod 79164837199872), clock 43, endpoint 14492218583 + 31381059609 z. -/
def route2079 : Chain :=
  ⟨⟨36559445061394, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36559445061394 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 3874269 (mod 8388608): B = 36562191281938 (mod 79164837199872), clock 43, endpoint 43479921566 + 94143178827 z. -/
def route2080 : Chain :=
  ⟨⟨36562191281938, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36562191281938 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 3875070 (mod 8388608): B = 36569750466322 (mod 79164837199872), clock 43, endpoint 43488910982 + 94143178827 z. -/
def route2081 : Chain :=
  ⟨⟨36569750466322, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36569750466322 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 3875268 (mod 8388608): B = 36571619028754 (mod 79164837199872), clock 43, endpoint 391420197755 + 847288609443 z. -/
def route2082 : Chain :=
  ⟨⟨36571619028754, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36571619028754 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 3875583 (mod 8388608): B = 36574591741714 (mod 79164837199872), clock 43, endpoint 130484004743 + 282429536481 z. -/
def route2083 : Chain :=
  ⟨⟨36574591741714, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36574591741714 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 3875662 (mod 8388608): B = 36575337279250 (mod 79164837199872), clock 43, endpoint 43495554845 + 94143178827 z. -/
def route2084 : Chain :=
  ⟨⟨36575337279250, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36575337279250 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 3875767 (mod 8388608): B = 36576328183570 (mod 79164837199872), clock 43, endpoint 43496733233 + 94143178827 z. -/
def route2085 : Chain :=
  ⟨⟨36576328183570, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36576328183570 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 3876009 (mod 8388608): B = 36578611982098 (mod 79164837199872), clock 43, endpoint 391495042226 + 847288609443 z. -/
def route2086 : Chain :=
  ⟨⟨36578611982098, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36578611982098 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 3876627 (mod 8388608): B = 36584444161810 (mod 79164837199872), clock 43, endpoint 130519154369 + 282429536481 z. -/
def route2087 : Chain :=
  ⟨⟨36584444161810, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36584444161810 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 3876833 (mod 8388608): B = 36586388221714 (mod 79164837199872), clock 43, endpoint 14502898892 + 31381059609 z. -/
def route2088 : Chain :=
  ⟨⟨36586388221714, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36586388221714 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 3877108 (mod 8388608): B = 36588983447314 (mod 79164837199872), clock 43, endpoint 391606046354 + 847288609443 z. -/
def route2089 : Chain :=
  ⟨⟨36588983447314, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36588983447314 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 3877331 (mod 8388608): B = 36591087939346 (mod 79164837199872), clock 43, endpoint 43514285600 + 94143178827 z. -/
def route2090 : Chain :=
  ⟨⟨36591087939346, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36591087939346 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 3877425 (mod 8388608): B = 36591975034642 (mod 79164837199872), clock 43, endpoint 14505113513 + 31381059609 z. -/
def route2091 : Chain :=
  ⟨⟨36591975034642, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36591975034642 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 3878619 (mod 8388608): B = 36603243032338 (mod 79164837199872), clock 43, endpoint 43528740491 + 94143178827 z. -/
def route2092 : Chain :=
  ⟨⟨36603243032338, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36603243032338 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 3878793 (mod 8388608): B = 36604885102354 (mod 79164837199872), clock 43, endpoint 43530693248 + 94143178827 z. -/
def route2093 : Chain :=
  ⟨⟨36604885102354, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36604885102354 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 3878844 (mod 8388608): B = 36605366398738 (mod 79164837199872), clock 43, endpoint 130593796823 + 282429536481 z. -/
def route2094 : Chain :=
  ⟨⟨36605366398738, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36605366398738 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 3878921 (mod 8388608): B = 36606093061906 (mod 79164837199872), clock 43, endpoint 14510709920 + 31381059609 z. -/
def route2095 : Chain :=
  ⟨⟨36606093061906, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36606093061906 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 3878980 (mod 8388608): B = 36606649855762 (mod 79164837199872), clock 43, endpoint 391795127102 + 847288609443 z. -/
def route2096 : Chain :=
  ⟨⟨36606649855762, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36606649855762 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 3879715 (mod 8388608): B = 36613586186002 (mod 79164837199872), clock 43, endpoint 391869365537 + 847288609443 z. -/
def route2097 : Chain :=
  ⟨⟨36613586186002, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36613586186002 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 3880000 (mod 8388608): B = 36616275783442 (mod 79164837199872), clock 43, endpoint 14514746366 + 31381059609 z. -/
def route2098 : Chain :=
  ⟨⟨36616275783442, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36616275783442 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 3880105 (mod 8388608): B = 36617266687762 (mod 79164837199872), clock 43, endpoint 14515139162 + 31381059609 z. -/
def route2099 : Chain :=
  ⟨⟨36617266687762, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36617266687762 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 3880147 (mod 8388608): B = 36617663049490 (mod 79164837199872), clock 43, endpoint 130637666519 + 282429536481 z. -/
def route2100 : Chain :=
  ⟨⟨36617663049490, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36617663049490 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 3881057 (mod 8388608): B = 36626250886930 (mod 79164837199872), clock 43, endpoint 43556101535 + 94143178827 z. -/
def route2101 : Chain :=
  ⟨⟨36626250886930, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36626250886930 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 3881072 (mod 8388608): B = 36626392444690 (mod 79164837199872), clock 43, endpoint 130668809627 + 282429536481 z. -/
def route2102 : Chain :=
  ⟨⟨36626392444690, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36626392444690 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 3881396 (mod 8388608): B = 36629450092306 (mod 79164837199872), clock 43, endpoint 130679718131 + 282429536481 z. -/
def route2103 : Chain :=
  ⟨⟨36629450092306, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36629450092306 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 3881547 (mod 8388608): B = 36630875107090 (mod 79164837199872), clock 43, endpoint 130684802033 + 282429536481 z. -/
def route2104 : Chain :=
  ⟨⟨36630875107090, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36630875107090 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 3881560 (mod 8388608): B = 36630997790482 (mod 79164837199872), clock 43, endpoint 130685239721 + 282429536481 z. -/
def route2105 : Chain :=
  ⟨⟨36630997790482, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36630997790482 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 3881575 (mod 8388608): B = 36631139348242 (mod 79164837199872), clock 43, endpoint 14520638306 + 31381059609 z. -/
def route2106 : Chain :=
  ⟨⟨36631139348242, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36631139348242 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 3882017 (mod 8388608): B = 36635310583570 (mod 79164837199872), clock 43, endpoint 1176305634884 + 2541865828329 z. -/
def route2107 : Chain :=
  ⟨⟨36635310583570, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36635310583570 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 3882368 (mod 8388608): B = 36638623035154 (mod 79164837199872), clock 43, endpoint 14523604850 + 31381059609 z. -/
def route2108 : Chain :=
  ⟨⟨36638623035154, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36638623035154 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 3882496 (mod 8388608): B = 36639830994706 (mod 79164837199872), clock 43, endpoint 392150259533 + 847288609443 z. -/
def route2109 : Chain :=
  ⟨⟨36639830994706, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36639830994706 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 3882532 (mod 8388608): B = 36640170733330 (mod 79164837199872), clock 43, endpoint 392153895701 + 847288609443 z. -/
def route2110 : Chain :=
  ⟨⟨36640170733330, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36640170733330 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 3882715 (mod 8388608): B = 36641897738002 (mod 79164837199872), clock 43, endpoint 14524902947 + 31381059609 z. -/
def route2111 : Chain :=
  ⟨⟨36641897738002, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36641897738002 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 3883274 (mod 8388608): B = 36647173123858 (mod 79164837199872), clock 43, endpoint 4842331373 + 10460353203 z. -/
def route2112 : Chain :=
  ⟨⟨36647173123858, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36647173123858 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 3883320 (mod 8388608): B = 36647607234322 (mod 79164837199872), clock 43, endpoint 43581498599 + 94143178827 z. -/
def route2113 : Chain :=
  ⟨⟨36647607234322, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36647607234322 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 3883822 (mod 8388608): B = 36652344700690 (mod 79164837199872), clock 43, endpoint 130761397244 + 282429536481 z. -/
def route2114 : Chain :=
  ⟨⟨36652344700690, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36652344700690 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 3884030 (mod 8388608): B = 36654307634962 (mod 79164837199872), clock 43, endpoint 1176915602108 + 2541865828329 z. -/
def route2115 : Chain :=
  ⟨⟨36654307634962, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36654307634962 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 3884051 (mod 8388608): B = 36654505815826 (mod 79164837199872), clock 43, endpoint 392307321800 + 847288609443 z. -/
def route2116 : Chain :=
  ⟨⟨36654505815826, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36654505815826 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 3884297 (mod 8388608): B = 36656827363090 (mod 79164837199872), clock 43, endpoint 43592463218 + 94143178827 z. -/
def route2117 : Chain :=
  ⟨⟨36656827363090, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36656827363090 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 3884504 (mod 8388608): B = 36658780860178 (mod 79164837199872), clock 43, endpoint 43594786325 + 94143178827 z. -/
def route2118 : Chain :=
  ⟨⟨36658780860178, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36658780860178 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 3885028 (mod 8388608): B = 36663725944594 (mod 79164837199872), clock 43, endpoint 130802001122 + 282429536481 z. -/
def route2119 : Chain :=
  ⟨⟨36663725944594, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36663725944594 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 3885293 (mod 8388608): B = 36666226798354 (mod 79164837199872), clock 43, endpoint 14534547023 + 31381059609 z. -/
def route2120 : Chain :=
  ⟨⟨36666226798354, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36666226798354 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 3885327 (mod 8388608): B = 36666547662610 (mod 79164837199872), clock 43, endpoint 4844891405 + 10460353203 z. -/
def route2121 : Chain :=
  ⟨⟨36666547662610, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36666547662610 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 3885609 (mod 8388608): B = 36669208948498 (mod 79164837199872), clock 43, endpoint 130821562361 + 282429536481 z. -/
def route2122 : Chain :=
  ⟨⟨36669208948498, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36669208948498 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 3885675 (mod 8388608): B = 36669831802642 (mod 79164837199872), clock 43, endpoint 14535976052 + 31381059609 z. -/
def route2123 : Chain :=
  ⟨⟨36669831802642, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36669831802642 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 3885885 (mod 8388608): B = 36671813611282 (mod 79164837199872), clock 43, endpoint 14536761644 + 31381059609 z. -/
def route2124 : Chain :=
  ⟨⟨36671813611282, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36671813611282 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 3886121 (mod 8388608): B = 36674040786706 (mod 79164837199872), clock 43, endpoint 130838800493 + 282429536481 z. -/
def route2125 : Chain :=
  ⟨⟨36674040786706, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36674040786706 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 3886278 (mod 8388608): B = 36675522424594 (mod 79164837199872), clock 43, endpoint 43614695468 + 94143178827 z. -/
def route2126 : Chain :=
  ⟨⟨36675522424594, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36675522424594 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 3886382 (mod 8388608): B = 36676503891730 (mod 79164837199872), clock 43, endpoint 43615862633 + 94143178827 z. -/
def route2127 : Chain :=
  ⟨⟨36676503891730, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36676503891730 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 3886649 (mod 8388608): B = 36679023619858 (mod 79164837199872), clock 43, endpoint 14539619702 + 31381059609 z. -/
def route2128 : Chain :=
  ⟨⟨36679023619858, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36679023619858 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 3886754 (mod 8388608): B = 36680014524178 (mod 79164837199872), clock 43, endpoint 14540012498 + 31381059609 z. -/
def route2129 : Chain :=
  ⟨⟨36680014524178, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36680014524178 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 3886859 (mod 8388608): B = 36681005428498 (mod 79164837199872), clock 43, endpoint 14540405294 + 31381059609 z. -/
def route2130 : Chain :=
  ⟨⟨36681005428498, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36681005428498 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 3887037 (mod 8388608): B = 36682685247250 (mod 79164837199872), clock 43, endpoint 14541071177 + 31381059609 z. -/
def route2131 : Chain :=
  ⟨⟨36682685247250, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36682685247250 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 3887291 (mod 8388608): B = 36685082291986 (mod 79164837199872), clock 43, endpoint 130878192314 + 282429536481 z. -/
def route2132 : Chain :=
  ⟨⟨36685082291986, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36685082291986 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 3887336 (mod 8388608): B = 36685506965266 (mod 79164837199872), clock 43, endpoint 392639122151 + 847288609443 z. -/
def route2133 : Chain :=
  ⟨⟨36685506965266, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36685506965266 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 3887472 (mod 8388608): B = 36686790422290 (mod 79164837199872), clock 43, endpoint 1177958576360 + 2541865828329 z. -/
def route2134 : Chain :=
  ⟨⟨36686790422290, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36686790422290 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 3887531 (mod 8388608): B = 36687347216146 (mod 79164837199872), clock 43, endpoint 43628757563 + 94143178827 z. -/
def route2135 : Chain :=
  ⟨⟨36687347216146, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36687347216146 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 3887705 (mod 8388608): B = 36688989286162 (mod 79164837199872), clock 43, endpoint 14543570108 + 31381059609 z. -/
def route2136 : Chain :=
  ⟨⟨36688989286162, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36688989286162 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 3888349 (mod 8388608): B = 36695066832658 (mod 79164837199872), clock 43, endpoint 130913813297 + 282429536481 z. -/
def route2137 : Chain :=
  ⟨⟨36695066832658, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36695066832658 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 3888697 (mod 8388608): B = 36698350972690 (mod 79164837199872), clock 43, endpoint 130925529839 + 282429536481 z. -/
def route2138 : Chain :=
  ⟨⟨36698350972690, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36698350972690 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 3888845 (mod 8388608): B = 36699747675922 (mod 79164837199872), clock 43, endpoint 14547834749 + 31381059609 z. -/
def route2139 : Chain :=
  ⟨⟨36699747675922, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36699747675922 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 3888976 (mod 8388608): B = 36700983947026 (mod 79164837199872), clock 43, endpoint 130934923274 + 282429536481 z. -/
def route2140 : Chain :=
  ⟨⟨36700983947026, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36700983947026 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 3889443 (mod 8388608): B = 36705391111954 (mod 79164837199872), clock 43, endpoint 392851938998 + 847288609443 z. -/
def route2141 : Chain :=
  ⟨⟨36705391111954, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36705391111954 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 3889714 (mod 8388608): B = 36707948588818 (mod 79164837199872), clock 43, endpoint 14551085603 + 31381059609 z. -/
def route2142 : Chain :=
  ⟨⟨36707948588818, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36707948588818 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 3890308 (mod 8388608): B = 36713554276114 (mod 79164837199872), clock 43, endpoint 130979769347 + 282429536481 z. -/
def route2143 : Chain :=
  ⟨⟨36713554276114, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36713554276114 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 3890491 (mod 8388608): B = 36715281280786 (mod 79164837199872), clock 43, endpoint 43661976878 + 94143178827 z. -/
def route2144 : Chain :=
  ⟨⟨36715281280786, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36715281280786 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 3890734 (mod 8388608): B = 36717574516498 (mod 79164837199872), clock 43, endpoint 1178947008092 + 2541865828329 z. -/
def route2145 : Chain :=
  ⟨⟨36717574516498, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36717574516498 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 3890994 (mod 8388608): B = 36720028184338 (mod 79164837199872), clock 43, endpoint 131002865750 + 282429536481 z. -/
def route2146 : Chain :=
  ⟨⟨36720028184338, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36720028184338 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 3891256 (mod 8388608): B = 36722500726546 (mod 79164837199872), clock 43, endpoint 43670562275 + 94143178827 z. -/
def route2147 : Chain :=
  ⟨⟨36722500726546, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36722500726546 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 3891323 (mod 8388608): B = 36723133017874 (mod 79164837199872), clock 43, endpoint 393041827784 + 847288609443 z. -/
def route2148 : Chain :=
  ⟨⟨36723133017874, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36723133017874 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 3891466 (mod 8388608): B = 36724482535186 (mod 79164837199872), clock 43, endpoint 4852546562 + 10460353203 z. -/
def route2149 : Chain :=
  ⟨⟨36724482535186, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36724482535186 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 3891490 (mod 8388608): B = 36724709027602 (mod 79164837199872), clock 43, endpoint 14557729466 + 31381059609 z. -/
def route2150 : Chain :=
  ⟨⟨36724709027602, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36724709027602 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 3891550 (mod 8388608): B = 36725275258642 (mod 79164837199872), clock 43, endpoint 131021585282 + 282429536481 z. -/
def route2151 : Chain :=
  ⟨⟨36725275258642, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36725275258642 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 3891839 (mod 8388608): B = 36728002604818 (mod 79164837199872), clock 43, endpoint 4853011682 + 10460353203 z. -/
def route2152 : Chain :=
  ⟨⟨36728002604818, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36728002604818 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 3891883 (mod 8388608): B = 36728417840914 (mod 79164837199872), clock 43, endpoint 43677598934 + 94143178827 z. -/
def route2153 : Chain :=
  ⟨⟨36728417840914, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36728417840914 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 3892394 (mod 8388608): B = 36733240241938 (mod 79164837199872), clock 43, endpoint 14561111252 + 31381059609 z. -/
def route2154 : Chain :=
  ⟨⟨36733240241938, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36733240241938 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 3892675 (mod 8388608): B = 36735892090642 (mod 79164837199872), clock 43, endpoint 131059462034 + 282429536481 z. -/
def route2155 : Chain :=
  ⟨⟨36735892090642, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36735892090642 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 3893450 (mod 8388608): B = 36743205908242 (mod 79164837199872), clock 43, endpoint 43695184970 + 94143178827 z. -/
def route2156 : Chain :=
  ⟨⟨36743205908242, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36743205908242 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 3893464 (mod 8388608): B = 36743338028818 (mod 79164837199872), clock 43, endpoint 1179774236369 + 2541865828329 z. -/
def route2157 : Chain :=
  ⟨⟨36743338028818, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36743338028818 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 3893748 (mod 8388608): B = 36746018189074 (mod 79164837199872), clock 43, endpoint 393286764116 + 847288609443 z. -/
def route2158 : Chain :=
  ⟨⟨36746018189074, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36746018189074 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 3894110 (mod 8388608): B = 36749434449682 (mod 79164837199872), clock 43, endpoint 43702591979 + 94143178827 z. -/
def route2159 : Chain :=
  ⟨⟨36749434449682, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36749434449682 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 3894418 (mod 8388608): B = 36752341102354 (mod 79164837199872), clock 43, endpoint 14568682862 + 31381059609 z. -/
def route2160 : Chain :=
  ⟨⟨36752341102354, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36752341102354 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 3894635 (mod 8388608): B = 36754388971282 (mod 79164837199872), clock 43, endpoint 43708483919 + 94143178827 z. -/
def route2161 : Chain :=
  ⟨⟨36754388971282, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36754388971282 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 3895028 (mod 8388608): B = 36758097784594 (mod 79164837199872), clock 43, endpoint 393416050097 + 847288609443 z. -/
def route2162 : Chain :=
  ⟨⟨36758097784594, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36758097784594 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 3895039 (mod 8388608): B = 36758201593618 (mod 79164837199872), clock 43, endpoint 14571005969 + 31381059609 z. -/
def route2163 : Chain :=
  ⟨⟨36758201593618, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36758201593618 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 3895049 (mod 8388608): B = 36758295965458 (mod 79164837199872), clock 43, endpoint 393418171199 + 847288609443 z. -/
def route2164 : Chain :=
  ⟨⟨36758295965458, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36758295965458 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 3895114 (mod 8388608): B = 36758909382418 (mod 79164837199872), clock 43, endpoint 4857095513 + 10460353203 z. -/
def route2165 : Chain :=
  ⟨⟨36758909382418, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36758909382418 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 3895262 (mod 8388608): B = 36760306085650 (mod 79164837199872), clock 43, endpoint 1180319055572 + 2541865828329 z. -/
def route2166 : Chain :=
  ⟨⟨36760306085650, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36760306085650 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 3895504 (mod 8388608): B = 36762589884178 (mod 79164837199872), clock 43, endpoint 43718236481 + 94143178827 z. -/
def route2167 : Chain :=
  ⟨⟨36762589884178, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36762589884178 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 3895603 (mod 8388608): B = 36763524165394 (mod 79164837199872), clock 43, endpoint 131158042595 + 282429536481 z. -/
def route2168 : Chain :=
  ⟨⟨36763524165394, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36763524165394 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 3895642 (mod 8388608): B = 36763892215570 (mod 79164837199872), clock 43, endpoint 43719785219 + 94143178827 z. -/
def route2169 : Chain :=
  ⟨⟨36763892215570, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36763892215570 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 3895681 (mod 8388608): B = 36764260265746 (mod 79164837199872), clock 43, endpoint 131160668717 + 282429536481 z. -/
def route2170 : Chain :=
  ⟨⟨36764260265746, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36764260265746 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 3896150 (mod 8388608): B = 36768686305042 (mod 79164837199872), clock 43, endpoint 393529377341 + 847288609443 z. -/
def route2171 : Chain :=
  ⟨⟨36768686305042, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36768686305042 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 3896324 (mod 8388608): B = 36770328375058 (mod 79164837199872), clock 43, endpoint 393546952154 + 847288609443 z. -/
def route2172 : Chain :=
  ⟨⟨36770328375058, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36770328375058 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 3896563 (mod 8388608): B = 36772583862034 (mod 79164837199872), clock 43, endpoint 131190364091 + 282429536481 z. -/
def route2173 : Chain :=
  ⟨⟨36772583862034, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36772583862034 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 3896609 (mod 8388608): B = 36773017972498 (mod 79164837199872), clock 43, endpoint 131191912829 + 282429536481 z. -/
def route2174 : Chain :=
  ⟨⟨36773017972498, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36773017972498 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 3896861 (mod 8388608): B = 36775396142866 (mod 79164837199872), clock 43, endpoint 43733465741 + 94143178827 z. -/
def route2175 : Chain :=
  ⟨⟨36775396142866, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36775396142866 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 3896911 (mod 8388608): B = 36775868002066 (mod 79164837199872), clock 43, endpoint 1180818725699 + 2541865828329 z. -/
def route2176 : Chain :=
  ⟨⟨36775868002066, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36775868002066 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 3897086 (mod 8388608): B = 36777519509266 (mod 79164837199872), clock 43, endpoint 131207972573 + 282429536481 z. -/
def route2177 : Chain :=
  ⟨⟨36777519509266, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36777519509266 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 3897278 (mod 8388608): B = 36779331448594 (mod 79164837199872), clock 43, endpoint 43738145624 + 94143178827 z. -/
def route2178 : Chain :=
  ⟨⟨36779331448594, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36779331448594 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 3897438 (mod 8388608): B = 36780841398034 (mod 79164837199872), clock 43, endpoint 393659471360 + 847288609443 z. -/
def route2179 : Chain :=
  ⟨⟨36780841398034, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36780841398034 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 3897678 (mod 8388608): B = 36783106322194 (mod 79164837199872), clock 43, endpoint 131227904162 + 282429536481 z. -/
def route2180 : Chain :=
  ⟨⟨36783106322194, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36783106322194 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 3897767 (mod 8388608): B = 36783946231570 (mod 79164837199872), clock 43, endpoint 43743633545 + 94143178827 z. -/
def route2181 : Chain :=
  ⟨⟨36783946231570, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36783946231570 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 3897789 (mod 8388608): B = 36784153849618 (mod 79164837199872), clock 43, endpoint 14581293482 + 31381059609 z. -/
def route2182 : Chain :=
  ⟨⟨36784153849618, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36784153849618 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 3897998 (mod 8388608): B = 36786126221074 (mod 79164837199872), clock 43, endpoint 4860691778 + 10460353203 z. -/
def route2183 : Chain :=
  ⟨⟨36786126221074, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36786126221074 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 3898044 (mod 8388608): B = 36786560331538 (mod 79164837199872), clock 43, endpoint 43746742244 + 94143178827 z. -/
def route2184 : Chain :=
  ⟨⟨36786560331538, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36786560331538 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 3898566 (mod 8388608): B = 36791486541586 (mod 79164837199872), clock 43, endpoint 43752600515 + 94143178827 z. -/
def route2185 : Chain :=
  ⟨⟨36791486541586, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36791486541586 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 3898628 (mod 8388608): B = 36792071646994 (mod 79164837199872), clock 43, endpoint 131259888974 + 282429536481 z. -/
def route2186 : Chain :=
  ⟨⟨36792071646994, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36792071646994 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 3899324 (mod 8388608): B = 36798639927058 (mod 79164837199872), clock 43, endpoint 131283322058 + 282429536481 z. -/
def route2187 : Chain :=
  ⟨⟨36798639927058, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36798639927058 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 3899486 (mod 8388608): B = 36800168750866 (mod 79164837199872), clock 43, endpoint 1181598986792 + 2541865828329 z. -/
def route2188 : Chain :=
  ⟨⟨36800168750866, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36800168750866 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 3900014 (mod 8388608): B = 36805151584018 (mod 79164837199872), clock 43, endpoint 393919659398 + 847288609443 z. -/
def route2189 : Chain :=
  ⟨⟨36805151584018, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36805151584018 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 3900055 (mod 8388608): B = 36805538508562 (mod 79164837199872), clock 43, endpoint 131307933530 + 282429536481 z. -/
def route2190 : Chain :=
  ⟨⟨36805538508562, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36805538508562 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 3900122 (mod 8388608): B = 36806170799890 (mod 79164837199872), clock 43, endpoint 14590021034 + 31381059609 z. -/
def route2191 : Chain :=
  ⟨⟨36806170799890, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36806170799890 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 3900167 (mod 8388608): B = 36806595473170 (mod 79164837199872), clock 43, endpoint 393935113118 + 847288609443 z. -/
def route2192 : Chain :=
  ⟨⟨36806595473170, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36806595473170 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 3900462 (mod 8388608): B = 36809379442450 (mod 79164837199872), clock 43, endpoint 131321636498 + 282429536481 z. -/
def route2193 : Chain :=
  ⟨⟨36809379442450, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36809379442450 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 3900714 (mod 8388608): B = 36811757612818 (mod 79164837199872), clock 43, endpoint 14592235655 + 31381059609 z. -/
def route2194 : Chain :=
  ⟨⟨36811757612818, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36811757612818 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 3900991 (mod 8388608): B = 36814371712786 (mod 79164837199872), clock 43, endpoint 14593271888 + 31381059609 z. -/
def route2195 : Chain :=
  ⟨⟨36814371712786, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36814371712786 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 3901599 (mod 8388608): B = 36820109520658 (mod 79164837199872), clock 43, endpoint 43786639091 + 94143178827 z. -/
def route2196 : Chain :=
  ⟨⟨36820109520658, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36820109520658 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 3901793 (mod 8388608): B = 36821940334354 (mod 79164837199872), clock 43, endpoint 14596272101 + 31381059609 z. -/
def route2197 : Chain :=
  ⟨⟨36821940334354, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36821940334354 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 3902191 (mod 8388608): B = 36825696333586 (mod 79164837199872), clock 43, endpoint 43793282954 + 94143178827 z. -/
def route2198 : Chain :=
  ⟨⟨36825696333586, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36825696333586 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 3902236 (mod 8388608): B = 36826121006866 (mod 79164837199872), clock 43, endpoint 1182432275345 + 2541865828329 z. -/
def route2199 : Chain :=
  ⟨⟨36826121006866, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36826121006866 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 3902622 (mod 8388608): B = 36829763759890 (mod 79164837199872), clock 43, endpoint 394183079585 + 847288609443 z. -/
def route2200 : Chain :=
  ⟨⟨36829763759890, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36829763759890 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 3903087 (mod 8388608): B = 36834152050450 (mod 79164837199872), clock 43, endpoint 4867037615 + 10460353203 z. -/
def route2201 : Chain :=
  ⟨⟨36834152050450, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36834152050450 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 3903146 (mod 8388608): B = 36834708844306 (mod 79164837199872), clock 43, endpoint 131412002015 + 282429536481 z. -/
def route2202 : Chain :=
  ⟨⟨36834708844306, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36834708844306 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 3903254 (mod 8388608): B = 36835728060178 (mod 79164837199872), clock 43, endpoint 14601737576 + 31381059609 z. -/
def route2203 : Chain :=
  ⟨⟨36835728060178, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36835728060178 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 3903284 (mod 8388608): B = 36836011175698 (mod 79164837199872), clock 43, endpoint 1182749834036 + 2541865828329 z. -/
def route2204 : Chain :=
  ⟨⟨36836011175698, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36836011175698 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 3903507 (mod 8388608): B = 36838115667730 (mod 79164837199872), clock 43, endpoint 394272468722 + 847288609443 z. -/
def route2205 : Chain :=
  ⟨⟨36838115667730, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36838115667730 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 3903582 (mod 8388608): B = 36838823456530 (mod 79164837199872), clock 43, endpoint 1182840132215 + 2541865828329 z. -/
def route2206 : Chain :=
  ⟨⟨36838823456530, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36838823456530 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 3903951 (mod 8388608): B = 36842305777426 (mod 79164837199872), clock 43, endpoint 14604344993 + 31381059609 z. -/
def route2207 : Chain :=
  ⟨⟨36842305777426, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36842305777426 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 3904052 (mod 8388608): B = 36843258933010 (mod 79164837199872), clock 43, endpoint 394327516268 + 847288609443 z. -/
def route2208 : Chain :=
  ⟨⟨36843258933010, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36843258933010 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 3904342 (mod 8388608): B = 36845995716370 (mod 79164837199872), clock 43, endpoint 3549211268609 + 7625597484987 z. -/
def route2209 : Chain :=
  ⟨⟨36845995716370, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36845995716370 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 3904546 (mod 8388608): B = 36847920901906 (mod 79164837199872), clock 43, endpoint 131459137526 + 282429536481 z. -/
def route2210 : Chain :=
  ⟨⟨36847920901906, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36847920901906 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 3904559 (mod 8388608): B = 36848043585298 (mod 79164837199872), clock 43, endpoint 43819858406 + 94143178827 z. -/
def route2211 : Chain :=
  ⟨⟨36848043585298, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36848043585298 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 3904728 (mod 8388608): B = 36849638469394 (mod 79164837199872), clock 43, endpoint 43821755048 + 94143178827 z. -/
def route2212 : Chain :=
  ⟨⟨36849638469394, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36849638469394 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 3904788 (mod 8388608): B = 36850204700434 (mod 79164837199872), clock 43, endpoint 394401855707 + 847288609443 z. -/
def route2213 : Chain :=
  ⟨⟨36850204700434, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36850204700434 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 3905065 (mod 8388608): B = 36852818800402 (mod 79164837199872), clock 43, endpoint 14608512371 + 31381059609 z. -/
def route2214 : Chain :=
  ⟨⟨36852818800402, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36852818800402 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 3905979 (mod 8388608): B = 36861444386578 (mod 79164837199872), clock 43, endpoint 394522152275 + 847288609443 z. -/
def route2215 : Chain :=
  ⟨⟨36861444386578, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36861444386578 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 3906158 (mod 8388608): B = 36863133642514 (mod 79164837199872), clock 43, endpoint 1183620696329 + 2541865828329 z. -/
def route2216 : Chain :=
  ⟨⟨36863133642514, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36863133642514 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 3906520 (mod 8388608): B = 36866549903122 (mod 79164837199872), clock 43, endpoint 131525598602 + 282429536481 z. -/
def route2217 : Chain :=
  ⟨⟨36866549903122, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36866549903122 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 3906814 (mod 8388608): B = 36869324435218 (mod 79164837199872), clock 43, endpoint 394606491176 + 847288609443 z. -/
def route2218 : Chain :=
  ⟨⟨36869324435218, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36869324435218 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 3906849 (mod 8388608): B = 36869654736658 (mod 79164837199872), clock 43, endpoint 394610026340 + 847288609443 z. -/
def route2219 : Chain :=
  ⟨⟨36869654736658, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36869654736658 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 3906866 (mod 8388608): B = 36869815168786 (mod 79164837199872), clock 43, endpoint 1183835230256 + 2541865828329 z. -/
def route2220 : Chain :=
  ⟨⟨36869815168786, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36869815168786 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 3907032 (mod 8388608): B = 36871381741330 (mod 79164837199872), clock 43, endpoint 43847612246 + 94143178827 z. -/
def route2221 : Chain :=
  ⟨⟨36871381741330, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36871381741330 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 3907201 (mod 8388608): B = 36872976625426 (mod 79164837199872), clock 43, endpoint 43849508888 + 94143178827 z. -/
def route2222 : Chain :=
  ⟨⟨36872976625426, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36872976625426 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 3907598 (mod 8388608): B = 36876723187474 (mod 79164837199872), clock 43, endpoint 131561892947 + 282429536481 z. -/
def route2223 : Chain :=
  ⟨⟨36876723187474, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36876723187474 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 3907681 (mod 8388608): B = 36877506473746 (mod 79164837199872), clock 43, endpoint 14618298602 + 31381059609 z. -/
def route2224 : Chain :=
  ⟨⟨36877506473746, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36877506473746 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 3907758 (mod 8388608): B = 36878233136914 (mod 79164837199872), clock 43, endpoint 43855759955 + 94143178827 z. -/
def route2225 : Chain :=
  ⟨⟨36878233136914, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36878233136914 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 3907857 (mod 8388608): B = 36879167418130 (mod 79164837199872), clock 43, endpoint 131570613017 + 282429536481 z. -/
def route2226 : Chain :=
  ⟨⟨36879167418130, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36879167418130 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 3907928 (mod 8388608): B = 36879837458194 (mod 79164837199872), clock 43, endpoint 394719010382 + 847288609443 z. -/
def route2227 : Chain :=
  ⟨⟨36879837458194, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36879837458194 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 3908655 (mod 8388608): B = 36886698290962 (mod 79164837199872), clock 43, endpoint 14621942252 + 31381059609 z. -/
def route2228 : Chain :=
  ⟨⟨36886698290962, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36886698290962 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 3908665 (mod 8388608): B = 36886792662802 (mod 79164837199872), clock 43, endpoint 43865938982 + 94143178827 z. -/
def route2229 : Chain :=
  ⟨⟨36886792662802, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36886792662802 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 3908852 (mod 8388608): B = 36888557416210 (mod 79164837199872), clock 43, endpoint 394812338699 + 847288609443 z. -/
def route2230 : Chain :=
  ⟨⟨36888557416210, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36888557416210 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 3909060 (mod 8388608): B = 36890520350482 (mod 79164837199872), clock 43, endpoint 131611115891 + 282429536481 z. -/
def route2231 : Chain :=
  ⟨⟨36890520350482, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36890520350482 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 3909559 (mod 8388608): B = 36895229505298 (mod 79164837199872), clock 43, endpoint 131627916335 + 282429536481 z. -/
def route2232 : Chain :=
  ⟨⟨36895229505298, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36895229505298 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 3909601 (mod 8388608): B = 36895625867026 (mod 79164837199872), clock 43, endpoint 394887991205 + 847288609443 z. -/
def route2233 : Chain :=
  ⟨⟨36895625867026, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36895625867026 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 3909801 (mod 8388608): B = 36897513303826 (mod 79164837199872), clock 43, endpoint 14626229339 + 31381059609 z. -/
def route2234 : Chain :=
  ⟨⟨36897513303826, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36897513303826 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 3909849 (mod 8388608): B = 36897966288658 (mod 79164837199872), clock 43, endpoint 43879226708 + 94143178827 z. -/
def route2235 : Chain :=
  ⟨⟨36897966288658, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36897966288658 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 3909954 (mod 8388608): B = 36898957192978 (mod 79164837199872), clock 43, endpoint 43880405096 + 94143178827 z. -/
def route2236 : Chain :=
  ⟨⟨36898957192978, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36898957192978 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 3910002 (mod 8388608): B = 36899410177810 (mod 79164837199872), clock 43, endpoint 131642831360 + 282429536481 z. -/
def route2237 : Chain :=
  ⟨⟨36899410177810, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36899410177810 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 3910046 (mod 8388608): B = 36899825413906 (mod 79164837199872), clock 43, endpoint 131644312760 + 282429536481 z. -/
def route2238 : Chain :=
  ⟨⟨36899825413906, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36899825413906 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 3910077 (mod 8388608): B = 36900117966610 (mod 79164837199872), clock 43, endpoint 4875753944 + 10460353203 z. -/
def route2239 : Chain :=
  ⟨⟨36900117966610, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36900117966610 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 3910255 (mod 8388608): B = 36901797785362 (mod 79164837199872), clock 43, endpoint 1625325302 + 3486784401 z. -/
def route2240 : Chain :=
  ⟨⟨36901797785362, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36901797785362 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 3910510 (mod 8388608): B = 36904204267282 (mod 79164837199872), clock 43, endpoint 131659934816 + 282429536481 z. -/
def route2241 : Chain :=
  ⟨⟨36904204267282, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36904204267282 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 3911135 (mod 8388608): B = 36910102507282 (mod 79164837199872), clock 43, endpoint 43893659153 + 94143178827 z. -/
def route2242 : Chain :=
  ⟨⟨36910102507282, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36910102507282 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 3911316 (mod 8388608): B = 36911810637586 (mod 79164837199872), clock 43, endpoint 395061214214 + 847288609443 z. -/
def route2243 : Chain :=
  ⟨⟨36911810637586, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36911810637586 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 3911497 (mod 8388608): B = 36913518767890 (mod 79164837199872), clock 43, endpoint 131693165354 + 282429536481 z. -/
def route2244 : Chain :=
  ⟨⟨36913518767890, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36913518767890 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 3911725 (mod 8388608): B = 36915670445842 (mod 79164837199872), clock 43, endpoint 43900280570 + 94143178827 z. -/
def route2245 : Chain :=
  ⟨⟨36915670445842, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36915670445842 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 3911792 (mod 8388608): B = 36916302737170 (mod 79164837199872), clock 43, endpoint 395109292439 + 847288609443 z. -/
def route2246 : Chain :=
  ⟨⟨36916302737170, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36916302737170 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 3912637 (mod 8388608): B = 36924277157650 (mod 79164837199872), clock 43, endpoint 43910515712 + 94143178827 z. -/
def route2247 : Chain :=
  ⟨⟨36924277157650, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36924277157650 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 3912790 (mod 8388608): B = 36925721046802 (mod 79164837199872), clock 43, endpoint 395210095103 + 847288609443 z. -/
def route2248 : Chain :=
  ⟨⟨36925721046802, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36925721046802 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 3913213 (mod 8388608): B = 36929712975634 (mod 79164837199872), clock 43, endpoint 14638993337 + 31381059609 z. -/
def route2249 : Chain :=
  ⟨⟨36929712975634, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36929712975634 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 3913385 (mod 8388608): B = 36931336171282 (mod 79164837199872), clock 43, endpoint 14639636774 + 31381059609 z. -/
def route2250 : Chain :=
  ⟨⟨36931336171282, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36931336171282 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 3913629 (mod 8388608): B = 36933638844178 (mod 79164837199872), clock 43, endpoint 4880183186 + 10460353203 z. -/
def route2251 : Chain :=
  ⟨⟨36933638844178, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36933638844178 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 3913917 (mod 8388608): B = 36936356753170 (mod 79164837199872), clock 43, endpoint 395323927373 + 847288609443 z. -/
def route2252 : Chain :=
  ⟨⟨36936356753170, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36936356753170 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 3913988 (mod 8388608): B = 36937026793234 (mod 79164837199872), clock 43, endpoint 43925677634 + 94143178827 z. -/
def route2253 : Chain :=
  ⟨⟨36937026793234, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36937026793234 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 3914079 (mod 8388608): B = 36937885576978 (mod 79164837199872), clock 43, endpoint 131780096714 + 282429536481 z. -/
def route2254 : Chain :=
  ⟨⟨36937885576978, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36937885576978 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 3914475 (mod 8388608): B = 36941622701842 (mod 79164837199872), clock 43, endpoint 43931143109 + 94143178827 z. -/
def route2255 : Chain :=
  ⟨⟨36941622701842, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36941622701842 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 3914689 (mod 8388608): B = 36943642259218 (mod 79164837199872), clock 43, endpoint 395401902977 + 847288609443 z. -/
def route2256 : Chain :=
  ⟨⟨36943642259218, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36943642259218 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 3915134 (mod 8388608): B = 36947841806098 (mod 79164837199872), clock 43, endpoint 395446850057 + 847288609443 z. -/
def route2257 : Chain :=
  ⟨⟨36947841806098, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36947841806098 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 3915855 (mod 8388608): B = 36954646015762 (mod 79164837199872), clock 43, endpoint 131839891481 + 282429536481 z. -/
def route2258 : Chain :=
  ⟨⟨36954646015762, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36954646015762 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 3915888 (mod 8388608): B = 36954957442834 (mod 79164837199872), clock 43, endpoint 395523007580 + 847288609443 z. -/
def route2259 : Chain :=
  ⟨⟨36954957442834, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36954957442834 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 3916529 (mod 8388608): B = 36961006677778 (mod 79164837199872), clock 43, endpoint 43954194620 + 94143178827 z. -/
def route2260 : Chain :=
  ⟨⟨36961006677778, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36961006677778 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 3916622 (mod 8388608): B = 36961884335890 (mod 79164837199872), clock 43, endpoint 14651746112 + 31381059609 z. -/
def route2261 : Chain :=
  ⟨⟨36961884335890, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36961884335890 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 3916660 (mod 8388608): B = 36962242948882 (mod 79164837199872), clock 43, endpoint 131866994396 + 282429536481 z. -/
def route2262 : Chain :=
  ⟨⟨36962242948882, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36962242948882 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 3916915 (mod 8388608): B = 36964649430802 (mod 79164837199872), clock 43, endpoint 43958526599 + 94143178827 z. -/
def route2263 : Chain :=
  ⟨⟨36964649430802, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36964649430802 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 3917070 (mod 8388608): B = 36966112194322 (mod 79164837199872), clock 43, endpoint 131880798368 + 282429536481 z. -/
def route2264 : Chain :=
  ⟨⟨36966112194322, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36966112194322 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 3917252 (mod 8388608): B = 36967829761810 (mod 79164837199872), clock 43, endpoint 131886925985 + 282429536481 z. -/
def route2265 : Chain :=
  ⟨⟨36967829761810, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36967829761810 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 3917291 (mod 8388608): B = 36968197811986 (mod 79164837199872), clock 43, endpoint 131888239046 + 282429536481 z. -/
def route2266 : Chain :=
  ⟨⟨36968197811986, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36968197811986 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 3917746 (mod 8388608): B = 36972491730706 (mod 79164837199872), clock 43, endpoint 395710674266 + 847288609443 z. -/
def route2267 : Chain :=
  ⟨⟨36972491730706, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36972491730706 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 3918185 (mod 8388608): B = 36976634654482 (mod 79164837199872), clock 43, endpoint 131918338442 + 282429536481 z. -/
def route2268 : Chain :=
  ⟨⟨36976634654482, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36976634654482 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 3918304 (mod 8388608): B = 36977757679378 (mod 79164837199872), clock 43, endpoint 43974114986 + 94143178827 z. -/
def route2269 : Chain :=
  ⟨⟨36977757679378, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36977757679378 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 3918409 (mod 8388608): B = 36978748583698 (mod 79164837199872), clock 43, endpoint 43975293374 + 94143178827 z. -/
def route2270 : Chain :=
  ⟨⟨36978748583698, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36978748583698 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 3919086 (mod 8388608): B = 36985137557266 (mod 79164837199872), clock 43, endpoint 131948673509 + 282429536481 z. -/
def route2271 : Chain :=
  ⟨⟨36985137557266, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36985137557266 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 3919273 (mod 8388608): B = 36986902310674 (mod 79164837199872), clock 43, endpoint 14661663275 + 31381059609 z. -/
def route2272 : Chain :=
  ⟨⟨36986902310674, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36986902310674 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 3919383 (mod 8388608): B = 36987940400914 (mod 79164837199872), clock 43, endpoint 43986224324 + 94143178827 z. -/
def route2273 : Chain :=
  ⟨⟨36987940400914, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36987940400914 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 3920142 (mod 8388608): B = 36995103223570 (mod 79164837199872), clock 43, endpoint 14664914129 + 31381059609 z. -/
def route2274 : Chain :=
  ⟨⟨36995103223570, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36995103223570 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 3920174 (mod 8388608): B = 36995405213458 (mod 79164837199872), clock 43, endpoint 14665033838 + 31381059609 z. -/
def route2275 : Chain :=
  ⟨⟨36995405213458, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36995405213458 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 3920235 (mod 8388608): B = 36995980881682 (mod 79164837199872), clock 43, endpoint 131987358299 + 282429536481 z. -/
def route2276 : Chain :=
  ⟨⟨36995980881682, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36995980881682 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 3920496 (mod 8388608): B = 36998443986706 (mod 79164837199872), clock 43, endpoint 395988437117 + 847288609443 z. -/
def route2277 : Chain :=
  ⟨⟨36998443986706, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36998443986706 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23G
