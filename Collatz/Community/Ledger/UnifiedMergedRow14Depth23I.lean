import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 I: 2278 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23I
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 4471535 (mod 8388608): B = 42198700420882 (mod 79164837199872), clock 43, endpoint 50182883471 + 94143178827 z. -/
def route0 : Chain :=
  ⟨⟨42198700420882, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42198700420882 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 4471745 (mod 8388608): B = 42200682229522 (mod 79164837199872), clock 43, endpoint 451667162198 + 847288609443 z. -/
def route1 : Chain :=
  ⟨⟨42200682229522, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42200682229522 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 4472065 (mod 8388608): B = 42203702128402 (mod 79164837199872), clock 43, endpoint 150566494565 + 282429536481 z. -/
def route2 : Chain :=
  ⟨⟨42203702128402, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42203702128402 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 4472178 (mod 8388608): B = 42204768530194 (mod 79164837199872), clock 43, endpoint 16730033231 + 31381059609 z. -/
def route3 : Chain :=
  ⟨⟨42204768530194, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42204768530194 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 4472379 (mod 8388608): B = 42206665404178 (mod 79164837199872), clock 43, endpoint 150577066388 + 282429536481 z. -/
def route4 : Chain :=
  ⟨⟨42206665404178, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42206665404178 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 4473092 (mod 8388608): B = 42213394116370 (mod 79164837199872), clock 43, endpoint 451803215495 + 847288609443 z. -/
def route5 : Chain :=
  ⟨⟨42213394116370, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42213394116370 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 4473639 (mod 8388608): B = 42218556256018 (mod 79164837199872), clock 43, endpoint 16735498706 + 31381059609 z. -/
def route6 : Chain :=
  ⟨⟨42218556256018, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42218556256018 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 4473711 (mod 8388608): B = 42219235733266 (mod 79164837199872), clock 43, endpoint 5578589351 + 10460353203 z. -/
def route7 : Chain :=
  ⟨⟨42219235733266, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42219235733266 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 4473755 (mod 8388608): B = 42219650969362 (mod 79164837199872), clock 43, endpoint 50207797955 + 94143178827 z. -/
def route8 : Chain :=
  ⟨⟨42219650969362, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42219650969362 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4474652 (mod 8388608): B = 42228116123410 (mod 79164837199872), clock 43, endpoint 150653594261 + 282429536481 z. -/
def route9 : Chain :=
  ⟨⟨42228116123410, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42228116123410 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4474812 (mod 8388608): B = 42229626072850 (mod 79164837199872), clock 43, endpoint 451976943530 + 847288609443 z. -/
def route10 : Chain :=
  ⟨⟨42229626072850, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42229626072850 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4475198 (mod 8388608): B = 42233268825874 (mod 79164837199872), clock 43, endpoint 150671977112 + 282429536481 z. -/
def route11 : Chain :=
  ⟨⟨42233268825874, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42233268825874 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4476018 (mod 8388608): B = 42241007316754 (mod 79164837199872), clock 43, endpoint 50233195019 + 94143178827 z. -/
def route12 : Chain :=
  ⟨⟨42241007316754, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42241007316754 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4476100 (mod 8388608): B = 42241781165842 (mod 79164837199872), clock 43, endpoint 452107037549 + 847288609443 z. -/
def route13 : Chain :=
  ⟨⟨42241781165842, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42241781165842 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4476486 (mod 8388608): B = 42245423918866 (mod 79164837199872), clock 43, endpoint 150715341785 + 282429536481 z. -/
def route14 : Chain :=
  ⟨⟨42245423918866, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42245423918866 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4476669 (mod 8388608): B = 42247150923538 (mod 79164837199872), clock 43, endpoint 16746833675 + 31381059609 z. -/
def route15 : Chain :=
  ⟨⟨42247150923538, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42247150923538 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4476688 (mod 8388608): B = 42247330230034 (mod 79164837199872), clock 43, endpoint 452166428297 + 847288609443 z. -/
def route16 : Chain :=
  ⟨⟨42247330230034, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42247330230034 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4477099 (mod 8388608): B = 42251208912658 (mod 79164837199872), clock 43, endpoint 50245326803 + 94143178827 z. -/
def route17 : Chain :=
  ⟨⟨42251208912658, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42251208912658 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4477793 (mod 8388608): B = 42257758318354 (mod 79164837199872), clock 43, endpoint 50253115385 + 94143178827 z. -/
def route18 : Chain :=
  ⟨⟨42257758318354, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42257758318354 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4477879 (mod 8388608): B = 42258569916178 (mod 79164837199872), clock 43, endpoint 150762241622 + 282429536481 z. -/
def route19 : Chain :=
  ⟨⟨42258569916178, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42258569916178 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4478471 (mod 8388608): B = 42264156729106 (mod 79164837199872), clock 43, endpoint 150782173211 + 282429536481 z. -/
def route20 : Chain :=
  ⟨⟨42264156729106, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42264156729106 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4478947 (mod 8388608): B = 42268648828690 (mod 79164837199872), clock 43, endpoint 452394597854 + 847288609443 z. -/
def route21 : Chain :=
  ⟨⟨42268648828690, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42268648828690 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4479009 (mod 8388608): B = 42269233934098 (mod 79164837199872), clock 43, endpoint 452400860144 + 847288609443 z. -/
def route22 : Chain :=
  ⟨⟨42269233934098, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42269233934098 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4479585 (mod 8388608): B = 42274669752082 (mod 79164837199872), clock 43, endpoint 150819679613 + 282429536481 z. -/
def route23 : Chain :=
  ⟨⟨42274669752082, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42274669752082 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4479966 (mod 8388608): B = 42278265319186 (mod 79164837199872), clock 43, endpoint 1357492564847 + 2541865828329 z. -/
def route24 : Chain :=
  ⟨⟨42278265319186, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42278265319186 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4480048 (mod 8388608): B = 42279039168274 (mod 79164837199872), clock 43, endpoint 150835268000 + 282429536481 z. -/
def route25 : Chain :=
  ⟨⟨42279039168274, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42279039168274 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4480231 (mod 8388608): B = 42280766172946 (mod 79164837199872), clock 43, endpoint 50280476429 + 94143178827 z. -/
def route26 : Chain :=
  ⟨⟨42280766172946, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42280766172946 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4480657 (mod 8388608): B = 42284786413330 (mod 79164837199872), clock 43, endpoint 452567315846 + 847288609443 z. -/
def route27 : Chain :=
  ⟨⟨42284786413330, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42284786413330 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4480744 (mod 8388608): B = 42285607448338 (mod 79164837199872), clock 43, endpoint 150858701084 + 282429536481 z. -/
def route28 : Chain :=
  ⟨⟨42285607448338, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42285607448338 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4480750 (mod 8388608): B = 42285664071442 (mod 79164837199872), clock 43, endpoint 452576709281 + 847288609443 z. -/
def route29 : Chain :=
  ⟨⟨42285664071442, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42285664071442 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4481326 (mod 8388608): B = 42291099889426 (mod 79164837199872), clock 43, endpoint 150878295992 + 282429536481 z. -/
def route30 : Chain :=
  ⟨⟨42291099889426, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42291099889426 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4481437 (mod 8388608): B = 42292147416850 (mod 79164837199872), clock 43, endpoint 16764670352 + 31381059609 z. -/
def route31 : Chain :=
  ⟨⟨42292147416850, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42292147416850 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4481518 (mod 8388608): B = 42292911828754 (mod 79164837199872), clock 43, endpoint 50294920097 + 94143178827 z. -/
def route32 : Chain :=
  ⟨⟨42292911828754, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42292911828754 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4481743 (mod 8388608): B = 42295035195154 (mod 79164837199872), clock 43, endpoint 1358031020771 + 2541865828329 z. -/
def route33 : Chain :=
  ⟨⟨42295035195154, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42295035195154 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4482106 (mod 8388608): B = 42298460892946 (mod 79164837199872), clock 43, endpoint 150904557206 + 282429536481 z. -/
def route34 : Chain :=
  ⟨⟨42298460892946, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42298460892946 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4482179 (mod 8388608): B = 42299149807378 (mod 79164837199872), clock 43, endpoint 50302338329 + 94143178827 z. -/
def route35 : Chain :=
  ⟨⟨42299149807378, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42299149807378 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4482287 (mod 8388608): B = 42300169023250 (mod 79164837199872), clock 43, endpoint 50303550386 + 94143178827 z. -/
def route36 : Chain :=
  ⟨⟨42300169023250, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42300169023250 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4482426 (mod 8388608): B = 42301480791826 (mod 79164837199872), clock 43, endpoint 50305110347 + 94143178827 z. -/
def route37 : Chain :=
  ⟨⟨42301480791826, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42301480791826 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4483242 (mod 8388608): B = 42309181533970 (mod 79164837199872), clock 43, endpoint 150942804311 + 282429536481 z. -/
def route38 : Chain :=
  ⟨⟨42309181533970, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42309181533970 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4483259 (mod 8388608): B = 42309341966098 (mod 79164837199872), clock 43, endpoint 50314458890 + 94143178827 z. -/
def route39 : Chain :=
  ⟨⟨42309341966098, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42309341966098 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4483815 (mod 8388608): B = 42314589040402 (mod 79164837199872), clock 43, endpoint 452886288608 + 847288609443 z. -/
def route40 : Chain :=
  ⟨⟨42314589040402, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42314589040402 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4484110 (mod 8388608): B = 42317373009682 (mod 79164837199872), clock 43, endpoint 150972028328 + 282429536481 z. -/
def route41 : Chain :=
  ⟨⟨42317373009682, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42317373009682 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 4484329 (mod 8388608): B = 42319439752978 (mod 79164837199872), clock 43, endpoint 5591829692 + 10460353203 z. -/
def route42 : Chain :=
  ⟨⟨42319439752978, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42319439752978 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 4484639 (mod 8388608): B = 42322365280018 (mod 79164837199872), clock 43, endpoint 16776648758 + 31381059609 z. -/
def route43 : Chain :=
  ⟨⟨42322365280018, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42322365280018 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 4485004 (mod 8388608): B = 42325809852178 (mod 79164837199872), clock 43, endpoint 453006383159 + 847288609443 z. -/
def route44 : Chain :=
  ⟨⟨42325809852178, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42325809852178 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 4485780 (mod 8388608): B = 42333133106962 (mod 79164837199872), clock 43, endpoint 151028254262 + 282429536481 z. -/
def route45 : Chain :=
  ⟨⟨42333133106962, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42333133106962 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 4485867 (mod 8388608): B = 42333954141970 (mod 79164837199872), clock 43, endpoint 453093550193 + 847288609443 z. -/
def route46 : Chain :=
  ⟨⟨42333954141970, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42333954141970 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 4486105 (mod 8388608): B = 42336200191762 (mod 79164837199872), clock 43, endpoint 5594044313 + 10460353203 z. -/
def route47 : Chain :=
  ⟨⟨42336200191762, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42336200191762 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 4486395 (mod 8388608): B = 42338936975122 (mod 79164837199872), clock 43, endpoint 151048960220 + 282429536481 z. -/
def route48 : Chain :=
  ⟨⟨42338936975122, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42338936975122 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 4486625 (mod 8388608): B = 42341107527442 (mod 79164837199872), clock 43, endpoint 16784078213 + 31381059609 z. -/
def route49 : Chain :=
  ⟨⟨42341107527442, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42341107527442 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 4486670 (mod 8388608): B = 42341532200722 (mod 79164837199872), clock 43, endpoint 50352739661 + 94143178827 z. -/
def route50 : Chain :=
  ⟨⟨42341532200722, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42341532200722 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 4486941 (mod 8388608): B = 42344089677586 (mod 79164837199872), clock 43, endpoint 151067343071 + 282429536481 z. -/
def route51 : Chain :=
  ⟨⟨42344089677586, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42344089677586 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 4487088 (mod 8388608): B = 42345476943634 (mod 79164837199872), clock 43, endpoint 50357430767 + 94143178827 z. -/
def route52 : Chain :=
  ⟨⟨42345476943634, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42345476943634 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 4487230 (mod 8388608): B = 42346817023762 (mod 79164837199872), clock 43, endpoint 1359693658685 + 2541865828329 z. -/
def route53 : Chain :=
  ⟨⟨42346817023762, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42346817023762 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 4487555 (mod 8388608): B = 42349884108562 (mod 79164837199872), clock 43, endpoint 1359792138242 + 2541865828329 z. -/
def route54 : Chain :=
  ⟨⟨42349884108562, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42349884108562 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 4488124 (mod 8388608): B = 42355253866258 (mod 79164837199872), clock 43, endpoint 151107172580 + 282429536481 z. -/
def route55 : Chain :=
  ⟨⟨42355253866258, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42355253866258 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 4488427 (mod 8388608): B = 42358113333010 (mod 79164837199872), clock 43, endpoint 151117374053 + 282429536481 z. -/
def route56 : Chain :=
  ⟨⟨42358113333010, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42358113333010 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 4489060 (mod 8388608): B = 42364087070482 (mod 79164837199872), clock 43, endpoint 16793187338 + 31381059609 z. -/
def route57 : Chain :=
  ⟨⟨42364087070482, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42364087070482 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 4489066 (mod 8388608): B = 42364143693586 (mod 79164837199872), clock 43, endpoint 16793209784 + 31381059609 z. -/
def route58 : Chain :=
  ⟨⟨42364143693586, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42364143693586 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 4489215 (mod 8388608): B = 42365549834002 (mod 79164837199872), clock 43, endpoint 151143904613 + 282429536481 z. -/
def route59 : Chain :=
  ⟨⟨42365549834002, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42365549834002 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 4489386 (mod 8388608): B = 42367163592466 (mod 79164837199872), clock 43, endpoint 50383220627 + 94143178827 z. -/
def route60 : Chain :=
  ⟨⟨42367163592466, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42367163592466 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 4489412 (mod 8388608): B = 42367408959250 (mod 79164837199872), clock 43, endpoint 151150537253 + 282429536481 z. -/
def route61 : Chain :=
  ⟨⟨42367408959250, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42367408959250 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 4489627 (mod 8388608): B = 42369437953810 (mod 79164837199872), clock 43, endpoint 453473327765 + 847288609443 z. -/
def route62 : Chain :=
  ⟨⟨42369437953810, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42369437953810 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 4490257 (mod 8388608): B = 42375383379730 (mod 79164837199872), clock 43, endpoint 50392995635 + 94143178827 z. -/
def route63 : Chain :=
  ⟨⟨42375383379730, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42375383379730 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 4490526 (mod 8388608): B = 42377921982226 (mod 79164837199872), clock 43, endpoint 151188043655 + 282429536481 z. -/
def route64 : Chain :=
  ⟨⟨42377921982226, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42377921982226 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 4490849 (mod 8388608): B = 42380970192658 (mod 79164837199872), clock 43, endpoint 50399639498 + 94143178827 z. -/
def route65 : Chain :=
  ⟨⟨42380970192658, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42380970192658 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 4490957 (mod 8388608): B = 42381989408530 (mod 79164837199872), clock 43, endpoint 50400851555 + 94143178827 z. -/
def route66 : Chain :=
  ⟨⟨42381989408530, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42381989408530 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 4491131 (mod 8388608): B = 42383631478546 (mod 79164837199872), clock 43, endpoint 453625238792 + 847288609443 z. -/
def route67 : Chain :=
  ⟨⟨42383631478546, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42383631478546 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 4491246 (mod 8388608): B = 42384716754706 (mod 79164837199872), clock 43, endpoint 151212284777 + 282429536481 z. -/
def route68 : Chain :=
  ⟨⟨42384716754706, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42384716754706 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 4491375 (mod 8388608): B = 42385934151442 (mod 79164837199872), clock 43, endpoint 5600615852 + 10460353203 z. -/
def route69 : Chain :=
  ⟨⟨42385934151442, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42385934151442 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 4491433 (mod 8388608): B = 42386481508114 (mod 79164837199872), clock 43, endpoint 5600688176 + 10460353203 z. -/
def route70 : Chain :=
  ⟨⟨42386481508114, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42386481508114 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 4491651 (mod 8388608): B = 42388538814226 (mod 79164837199872), clock 43, endpoint 1361033283665 + 2541865828329 z. -/
def route71 : Chain :=
  ⟨⟨42388538814226, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42388538814226 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 4491826 (mod 8388608): B = 42390190321426 (mod 79164837199872), clock 43, endpoint 50410604117 + 94143178827 z. -/
def route72 : Chain :=
  ⟨⟨42390190321426, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42390190321426 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 4491873 (mod 8388608): B = 42390633869074 (mod 79164837199872), clock 43, endpoint 151233394754 + 282429536481 z. -/
def route73 : Chain :=
  ⟨⟨42390633869074, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42390633869074 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 4491950 (mod 8388608): B = 42391360532242 (mod 79164837199872), clock 43, endpoint 16803998579 + 31381059609 z. -/
def route74 : Chain :=
  ⟨⟨42391360532242, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42391360532242 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 4491960 (mod 8388608): B = 42391454904082 (mod 79164837199872), clock 43, endpoint 453708971669 + 847288609443 z. -/
def route75 : Chain :=
  ⟨⟨42391454904082, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42391454904082 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 4492148 (mod 8388608): B = 42393229094674 (mod 79164837199872), clock 43, endpoint 453727960544 + 847288609443 z. -/
def route76 : Chain :=
  ⟨⟨42393229094674, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42393229094674 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 4492313 (mod 8388608): B = 42394786230034 (mod 79164837199872), clock 43, endpoint 50416069592 + 94143178827 z. -/
def route77 : Chain :=
  ⟨⟨42394786230034, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42394786230034 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 4492580 (mod 8388608): B = 42397305958162 (mod 79164837199872), clock 43, endpoint 151257198188 + 282429536481 z. -/
def route78 : Chain :=
  ⟨⟨42397305958162, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42397305958162 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 4492615 (mod 8388608): B = 42397636259602 (mod 79164837199872), clock 43, endpoint 151258376576 + 282429536481 z. -/
def route79 : Chain :=
  ⟨⟨42397636259602, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42397636259602 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 4492708 (mod 8388608): B = 42398513917714 (mod 79164837199872), clock 43, endpoint 151261507721 + 282429536481 z. -/
def route80 : Chain :=
  ⟨⟨42398513917714, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42398513917714 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 4492727 (mod 8388608): B = 42398693224210 (mod 79164837199872), clock 43, endpoint 50420715806 + 94143178827 z. -/
def route81 : Chain :=
  ⟨⟨42398693224210, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42398693224210 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 4493277 (mod 8388608): B = 42403883675410 (mod 79164837199872), clock 43, endpoint 151280664941 + 282429536481 z. -/
def route82 : Chain :=
  ⟨⟨42403883675410, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42403883675410 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 4493300 (mod 8388608): B = 42404100730642 (mod 79164837199872), clock 43, endpoint 151281439310 + 282429536481 z. -/
def route83 : Chain :=
  ⟨⟨42404100730642, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42404100730642 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 4493520 (mod 8388608): B = 42406176911122 (mod 79164837199872), clock 43, endpoint 151288846319 + 282429536481 z. -/
def route84 : Chain :=
  ⟨⟨42406176911122, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42406176911122 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 4493602 (mod 8388608): B = 42406950760210 (mod 79164837199872), clock 43, endpoint 50430535706 + 94143178827 z. -/
def route85 : Chain :=
  ⟨⟨42406950760210, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42406950760210 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 4493654 (mod 8388608): B = 42407441493778 (mod 79164837199872), clock 43, endpoint 453880073582 + 847288609443 z. -/
def route86 : Chain :=
  ⟨⟨42407441493778, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42407441493778 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 4493691 (mod 8388608): B = 42407790669586 (mod 79164837199872), clock 43, endpoint 16810511510 + 31381059609 z. -/
def route87 : Chain :=
  ⟨⟨42407790669586, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42407790669586 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 4493694 (mod 8388608): B = 42407818981138 (mod 79164837199872), clock 43, endpoint 151294704590 + 282429536481 z. -/
def route88 : Chain :=
  ⟨⟨42407818981138, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42407818981138 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 4493725 (mod 8388608): B = 42408111533842 (mod 79164837199872), clock 43, endpoint 5603546234 + 10460353203 z. -/
def route89 : Chain :=
  ⟨⟨42408111533842, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42408111533842 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 4494089 (mod 8388608): B = 42411546668818 (mod 79164837199872), clock 43, endpoint 50436001181 + 94143178827 z. -/
def route90 : Chain :=
  ⟨⟨42411546668818, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42411546668818 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 4494178 (mod 8388608): B = 42412386578194 (mod 79164837199872), clock 43, endpoint 16812333335 + 31381059609 z. -/
def route91 : Chain :=
  ⟨⟨42412386578194, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42412386578194 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 4494294 (mod 8388608): B = 42413481291538 (mod 79164837199872), clock 43, endpoint 50438301842 + 94143178827 z. -/
def route92 : Chain :=
  ⟨⟨42413481291538, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42413481291538 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 4495552 (mod 8388608): B = 42425353269010 (mod 79164837199872), clock 43, endpoint 454071780452 + 847288609443 z. -/
def route93 : Chain :=
  ⟨⟨42425353269010, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42425353269010 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 4495702 (mod 8388608): B = 42426768846610 (mod 79164837199872), clock 43, endpoint 151362310385 + 282429536481 z. -/
def route94 : Chain :=
  ⟨⟨42426768846610, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42426768846610 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 4495855 (mod 8388608): B = 42428212735762 (mod 79164837199872), clock 43, endpoint 16818606848 + 31381059609 z. -/
def route95 : Chain :=
  ⟨⟨42428212735762, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42428212735762 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 4495895 (mod 8388608): B = 42428590223122 (mod 79164837199872), clock 43, endpoint 50456269451 + 94143178827 z. -/
def route96 : Chain :=
  ⟨⟨42428590223122, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42428590223122 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 4495926 (mod 8388608): B = 42428882775826 (mod 79164837199872), clock 43, endpoint 151369852067 + 282429536481 z. -/
def route97 : Chain :=
  ⟨⟨42428882775826, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42428882775826 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 4496016 (mod 8388608): B = 42429732122386 (mod 79164837199872), clock 43, endpoint 454118646620 + 847288609443 z. -/
def route98 : Chain :=
  ⟨⟨42429732122386, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42429732122386 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 4496285 (mod 8388608): B = 42432270724882 (mod 79164837199872), clock 43, endpoint 50460646322 + 94143178827 z. -/
def route99 : Chain :=
  ⟨⟨42432270724882, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42432270724882 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 4496314 (mod 8388608): B = 42432544403218 (mod 79164837199872), clock 43, endpoint 50460971780 + 94143178827 z. -/
def route100 : Chain :=
  ⟨⟨42432544403218, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42432544403218 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 4496430 (mod 8388608): B = 42433639116562 (mod 79164837199872), clock 43, endpoint 454160462555 + 847288609443 z. -/
def route101 : Chain :=
  ⟨⟨42433639116562, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42433639116562 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 4496665 (mod 8388608): B = 42435856854802 (mod 79164837199872), clock 43, endpoint 5607212330 + 10460353203 z. -/
def route102 : Chain :=
  ⟨⟨42435856854802, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42435856854802 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 4497033 (mod 8388608): B = 42439329738514 (mod 79164837199872), clock 43, endpoint 16823013644 + 31381059609 z. -/
def route103 : Chain :=
  ⟨⟨42439329738514, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42439329738514 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 4497138 (mod 8388608): B = 42440320642834 (mod 79164837199872), clock 43, endpoint 454231973864 + 847288609443 z. -/
def route104 : Chain :=
  ⟨⟨42440320642834, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42440320642834 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 4497531 (mod 8388608): B = 42444029456146 (mod 79164837199872), clock 43, endpoint 50474629856 + 94143178827 z. -/
def route105 : Chain :=
  ⟨⟨42444029456146, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42444029456146 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 4497937 (mod 8388608): B = 42447860952850 (mod 79164837199872), clock 43, endpoint 16826395430 + 31381059609 z. -/
def route106 : Chain :=
  ⟨⟨42447860952850, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42447860952850 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 4498227 (mod 8388608): B = 42450597736210 (mod 79164837199872), clock 43, endpoint 50482440884 + 94143178827 z. -/
def route107 : Chain :=
  ⟨⟨42450597736210, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42450597736210 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 4498579 (mod 8388608): B = 42453919624978 (mod 79164837199872), clock 43, endpoint 151459173866 + 282429536481 z. -/
def route108 : Chain :=
  ⟨⟨42453919624978, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42453919624978 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 4498663 (mod 8388608): B = 42454712348434 (mod 79164837199872), clock 43, endpoint 151462001999 + 282429536481 z. -/
def route109 : Chain :=
  ⟨⟨42454712348434, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42454712348434 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 4498672 (mod 8388608): B = 42454797283090 (mod 79164837199872), clock 43, endpoint 151462305011 + 282429536481 z. -/
def route110 : Chain :=
  ⟨⟨42454797283090, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42454797283090 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 4499252 (mod 8388608): B = 42460270849810 (mod 79164837199872), clock 43, endpoint 151481832581 + 282429536481 z. -/
def route111 : Chain :=
  ⟨⟨42460270849810, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42460270849810 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 4499255 (mod 8388608): B = 42460299161362 (mod 79164837199872), clock 43, endpoint 151481933588 + 282429536481 z. -/
def route112 : Chain :=
  ⟨⟨42460299161362, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42460299161362 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 4499272 (mod 8388608): B = 42460459593490 (mod 79164837199872), clock 43, endpoint 50494168649 + 94143178827 z. -/
def route113 : Chain :=
  ⟨⟨42460459593490, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42460459593490 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 4499968 (mod 8388608): B = 42467027873554 (mod 79164837199872), clock 43, endpoint 50501979677 + 94143178827 z. -/
def route114 : Chain :=
  ⟨⟨42467027873554, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42467027873554 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 4500057 (mod 8388608): B = 42467867782930 (mod 79164837199872), clock 43, endpoint 151508935505 + 282429536481 z. -/
def route115 : Chain :=
  ⟨⟨42467867782930, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42467867782930 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 4500819 (mod 8388608): B = 42475058917138 (mod 79164837199872), clock 43, endpoint 151534590689 + 282429536481 z. -/
def route116 : Chain :=
  ⟨⟨42475058917138, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42475058917138 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 4500900 (mod 8388608): B = 42475823329042 (mod 79164837199872), clock 43, endpoint 151537317815 + 282429536481 z. -/
def route117 : Chain :=
  ⟨⟨42475823329042, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42475823329042 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 4501202 (mod 8388608): B = 42478673358610 (mod 79164837199872), clock 43, endpoint 151547485619 + 282429536481 z. -/
def route118 : Chain :=
  ⟨⟨42478673358610, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42478673358610 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 4501248 (mod 8388608): B = 42479107469074 (mod 79164837199872), clock 43, endpoint 151549034357 + 282429536481 z. -/
def route119 : Chain :=
  ⟨⟨42479107469074, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42479107469074 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 4501257 (mod 8388608): B = 42479192403730 (mod 79164837199872), clock 43, endpoint 50516445791 + 94143178827 z. -/
def route120 : Chain :=
  ⟨⟨42479192403730, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42479192403730 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 4501327 (mod 8388608): B = 42479853006610 (mod 79164837199872), clock 43, endpoint 50517231383 + 94143178827 z. -/
def route121 : Chain :=
  ⟨⟨42479853006610, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42479853006610 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 4501454 (mod 8388608): B = 42481051528978 (mod 79164837199872), clock 43, endpoint 16839552224 + 31381059609 z. -/
def route122 : Chain :=
  ⟨⟨42481051528978, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42481051528978 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 4501644 (mod 8388608): B = 42482844593938 (mod 79164837199872), clock 43, endpoint 454687100921 + 847288609443 z. -/
def route123 : Chain :=
  ⟨⟨42482844593938, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42482844593938 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 4501769 (mod 8388608): B = 42484024241938 (mod 79164837199872), clock 43, endpoint 16840730612 + 31381059609 z. -/
def route124 : Chain :=
  ⟨⟨42484024241938, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42484024241938 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 4501976 (mod 8388608): B = 42485977739026 (mod 79164837199872), clock 43, endpoint 16841504981 + 31381059609 z. -/
def route125 : Chain :=
  ⟨⟨42485977739026, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42485977739026 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 4502605 (mod 8388608): B = 42491913727762 (mod 79164837199872), clock 43, endpoint 5614619339 + 10460353203 z. -/
def route126 : Chain :=
  ⟨⟨42491913727762, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42491913727762 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 4502723 (mod 8388608): B = 42493027315474 (mod 79164837199872), clock 43, endpoint 454796084963 + 847288609443 z. -/
def route127 : Chain :=
  ⟨⟨42493027315474, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42493027315474 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 4503017 (mod 8388608): B = 42495801847570 (mod 79164837199872), clock 43, endpoint 151608593450 + 282429536481 z. -/
def route128 : Chain :=
  ⟨⟨42495801847570, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42495801847570 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 4504215 (mod 8388608): B = 42507107594002 (mod 79164837199872), clock 43, endpoint 50549642660 + 94143178827 z. -/
def route129 : Chain :=
  ⟨⟨42507107594002, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42507107594002 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 4504217 (mod 8388608): B = 42507126468370 (mod 79164837199872), clock 43, endpoint 50549665106 + 94143178827 z. -/
def route130 : Chain :=
  ⟨⟨42507126468370, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42507126468370 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 4504590 (mod 8388608): B = 42510646538002 (mod 79164837199872), clock 43, endpoint 151661553563 + 282429536481 z. -/
def route131 : Chain :=
  ⟨⟨42510646538002, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42510646538002 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 4504688 (mod 8388608): B = 42511571382034 (mod 79164837199872), clock 43, endpoint 454994559146 + 847288609443 z. -/
def route132 : Chain :=
  ⟨⟨42511571382034, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42511571382034 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 4504935 (mod 8388608): B = 42513902366482 (mod 79164837199872), clock 43, endpoint 5617524782 + 10460353203 z. -/
def route133 : Chain :=
  ⟨⟨42513902366482, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42513902366482 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 4505355 (mod 8388608): B = 42517865983762 (mod 79164837199872), clock 43, endpoint 5618048510 + 10460353203 z. -/
def route134 : Chain :=
  ⟨⟨42517865983762, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42517865983762 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 4505396 (mod 8388608): B = 42518252908306 (mod 79164837199872), clock 43, endpoint 455066070455 + 847288609443 z. -/
def route135 : Chain :=
  ⟨⟨42518252908306, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42518252908306 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 4505937 (mod 8388608): B = 42523358424850 (mod 79164837199872), clock 43, endpoint 151706904662 + 282429536481 z. -/
def route136 : Chain :=
  ⟨⟨42523358424850, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42523358424850 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 4506321 (mod 8388608): B = 42526982303506 (mod 79164837199872), clock 43, endpoint 151719833261 + 282429536481 z. -/
def route137 : Chain :=
  ⟨⟨42526982303506, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42526982303506 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 4506375 (mod 8388608): B = 42527491911442 (mod 79164837199872), clock 43, endpoint 50573883782 + 94143178827 z. -/
def route138 : Chain :=
  ⟨⟨42527491911442, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42527491911442 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 4506913 (mod 8388608): B = 42532569116434 (mod 79164837199872), clock 43, endpoint 151739764850 + 282429536481 z. -/
def route139 : Chain :=
  ⟨⟨42532569116434, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42532569116434 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 4506992 (mod 8388608): B = 42533314653970 (mod 79164837199872), clock 43, endpoint 151742424638 + 282429536481 z. -/
def route140 : Chain :=
  ⟨⟨42533314653970, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42533314653970 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 4507120 (mod 8388608): B = 42534522613522 (mod 79164837199872), clock 43, endpoint 151746734171 + 282429536481 z. -/
def route141 : Chain :=
  ⟨⟨42534522613522, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42534522613522 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 4507155 (mod 8388608): B = 42534852914962 (mod 79164837199872), clock 43, endpoint 151747912559 + 282429536481 z. -/
def route142 : Chain :=
  ⟨⟨42534852914962, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42534852914962 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 4507410 (mod 8388608): B = 42537259396882 (mod 79164837199872), clock 43, endpoint 151756497956 + 282429536481 z. -/
def route143 : Chain :=
  ⟨⟨42537259396882, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42537259396882 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 4508211 (mod 8388608): B = 42544818581266 (mod 79164837199872), clock 43, endpoint 16864829579 + 31381059609 z. -/
def route144 : Chain :=
  ⟨⟨42544818581266, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42544818581266 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 4508498 (mod 8388608): B = 42547527053074 (mod 79164837199872), clock 43, endpoint 50597709662 + 94143178827 z. -/
def route145 : Chain :=
  ⟨⟨42547527053074, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42547527053074 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 4508555 (mod 8388608): B = 42548064972562 (mod 79164837199872), clock 43, endpoint 16866116453 + 31381059609 z. -/
def route146 : Chain :=
  ⟨⟨42548064972562, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42548064972562 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 4508706 (mod 8388608): B = 42549489987346 (mod 79164837199872), clock 43, endpoint 50600043992 + 94143178827 z. -/
def route147 : Chain :=
  ⟨⟨42549489987346, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42549489987346 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 4508999 (mod 8388608): B = 42552255082258 (mod 79164837199872), clock 43, endpoint 1366289970878 + 2541865828329 z. -/
def route148 : Chain :=
  ⟨⟨42552255082258, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42552255082258 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 4509090 (mod 8388608): B = 42553113866002 (mod 79164837199872), clock 43, endpoint 50604353525 + 94143178827 z. -/
def route149 : Chain :=
  ⟨⟨42553113866002, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42553113866002 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 4509394 (mod 8388608): B = 42555982769938 (mod 79164837199872), clock 43, endpoint 151823295713 + 282429536481 z. -/
def route150 : Chain :=
  ⟨⟨42555982769938, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42555982769938 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 4509592 (mod 8388608): B = 42557851332370 (mod 79164837199872), clock 43, endpoint 151829962022 + 282429536481 z. -/
def route151 : Chain :=
  ⟨⟨42557851332370, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42557851332370 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 4509773 (mod 8388608): B = 42559559462674 (mod 79164837199872), clock 43, endpoint 1874519210 + 3486784401 z. -/
def route152 : Chain :=
  ⟨⟨42559559462674, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42559559462674 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 4509889 (mod 8388608): B = 42560654176018 (mod 79164837199872), clock 43, endpoint 50613320495 + 94143178827 z. -/
def route153 : Chain :=
  ⟨⟨42560654176018, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42560654176018 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 4510148 (mod 8388608): B = 42563098406674 (mod 79164837199872), clock 43, endpoint 151848681554 + 282429536481 z. -/
def route154 : Chain :=
  ⟨⟨42563098406674, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42563098406674 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 4510239 (mod 8388608): B = 42563957190418 (mod 79164837199872), clock 43, endpoint 50617248455 + 94143178827 z. -/
def route155 : Chain :=
  ⟨⟨42563957190418, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42563957190418 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 4510506 (mod 8388608): B = 42566476918546 (mod 79164837199872), clock 43, endpoint 16873414976 + 31381059609 z. -/
def route156 : Chain :=
  ⟨⟨42566476918546, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42566476918546 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 4510761 (mod 8388608): B = 42568883400466 (mod 79164837199872), clock 43, endpoint 50623106726 + 94143178827 z. -/
def route157 : Chain :=
  ⟨⟨42568883400466, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42568883400466 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 4510780 (mod 8388608): B = 42569062706962 (mod 79164837199872), clock 43, endpoint 455609879615 + 847288609443 z. -/
def route158 : Chain :=
  ⟨⟨42569062706962, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42569062706962 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 4511351 (mod 8388608): B = 42574451339026 (mod 79164837199872), clock 43, endpoint 50629728143 + 94143178827 z. -/
def route159 : Chain :=
  ⟨⟨42574451339026, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42574451339026 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 4511409 (mod 8388608): B = 42574998695698 (mod 79164837199872), clock 43, endpoint 5625597674 + 10460353203 z. -/
def route160 : Chain :=
  ⟨⟨42574998695698, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42574998695698 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 4511425 (mod 8388608): B = 42575149690642 (mod 79164837199872), clock 43, endpoint 151891675877 + 282429536481 z. -/
def route161 : Chain :=
  ⟨⟨42575149690642, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42575149690642 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 4511488 (mod 8388608): B = 42575744233234 (mod 79164837199872), clock 43, endpoint 455681390924 + 847288609443 z. -/
def route162 : Chain :=
  ⟨⟨42575744233234, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42575744233234 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 4511506 (mod 8388608): B = 42575914102546 (mod 79164837199872), clock 43, endpoint 1367049627029 + 2541865828329 z. -/
def route163 : Chain :=
  ⟨⟨42575914102546, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42575914102546 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 4511785 (mod 8388608): B = 42578547076882 (mod 79164837199872), clock 43, endpoint 151903796438 + 282429536481 z. -/
def route164 : Chain :=
  ⟨⟨42578547076882, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42578547076882 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 4511881 (mod 8388608): B = 42579453046546 (mod 79164837199872), clock 43, endpoint 151907028587 + 282429536481 z. -/
def route165 : Chain :=
  ⟨⟨42579453046546, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42579453046546 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 4512068 (mod 8388608): B = 42581217799954 (mod 79164837199872), clock 43, endpoint 455739973634 + 847288609443 z. -/
def route166 : Chain :=
  ⟨⟨42581217799954, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42581217799954 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 4512535 (mod 8388608): B = 42585624964882 (mod 79164837199872), clock 43, endpoint 50643015869 + 94143178827 z. -/
def route167 : Chain :=
  ⟨⟨42585624964882, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42585624964882 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 4512664 (mod 8388608): B = 42586842361618 (mod 79164837199872), clock 43, endpoint 16881487868 + 31381059609 z. -/
def route168 : Chain :=
  ⟨⟨42586842361618, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42586842361618 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 4513057 (mod 8388608): B = 42590551174930 (mod 79164837199872), clock 43, endpoint 50648874140 + 94143178827 z. -/
def route169 : Chain :=
  ⟨⟨42590551174930, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42590551174930 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 4513943 (mod 8388608): B = 42598912519954 (mod 79164837199872), clock 43, endpoint 151976452466 + 282429536481 z. -/
def route170 : Chain :=
  ⟨⟨42598912519954, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42598912519954 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 4514194 (mod 8388608): B = 42601281253138 (mod 79164837199872), clock 43, endpoint 1876356830 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨42601281253138, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42601281253138 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 4514202 (mod 8388608): B = 42601356750610 (mod 79164837199872), clock 43, endpoint 151985172536 + 282429536481 z. -/
def route172 : Chain :=
  ⟨⟨42601356750610, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42601356750610 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 4514326 (mod 8388608): B = 42602526961426 (mod 79164837199872), clock 43, endpoint 151989347396 + 282429536481 z. -/
def route173 : Chain :=
  ⟨⟨42602526961426, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42602526961426 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 4514335 (mod 8388608): B = 42602611896082 (mod 79164837199872), clock 43, endpoint 16887738935 + 31381059609 z. -/
def route174 : Chain :=
  ⟨⟨42602611896082, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42602611896082 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 4514717 (mod 8388608): B = 42606216900370 (mod 79164837199872), clock 43, endpoint 16889167964 + 31381059609 z. -/
def route175 : Chain :=
  ⟨⟨42606216900370, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42606216900370 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 4514728 (mod 8388608): B = 42606320709394 (mod 79164837199872), clock 43, endpoint 50667627341 + 94143178827 z. -/
def route176 : Chain :=
  ⟨⟨42606320709394, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42606320709394 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 4515111 (mod 8388608): B = 42609935150866 (mod 79164837199872), clock 43, endpoint 50671925651 + 94143178827 z. -/
def route177 : Chain :=
  ⟨⟨42609935150866, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42609935150866 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 4515239 (mod 8388608): B = 42611143110418 (mod 79164837199872), clock 43, endpoint 16891120721 + 31381059609 z. -/
def route178 : Chain :=
  ⟨⟨42611143110418, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42611143110418 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 4515347 (mod 8388608): B = 42612162326290 (mod 79164837199872), clock 43, endpoint 152023722653 + 282429536481 z. -/
def route179 : Chain :=
  ⟨⟨42612162326290, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42612162326290 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 4515451 (mod 8388608): B = 42613143793426 (mod 79164837199872), clock 43, endpoint 152027224148 + 282429536481 z. -/
def route180 : Chain :=
  ⟨⟨42613143793426, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42613143793426 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 4515666 (mod 8388608): B = 42615172787986 (mod 79164837199872), clock 43, endpoint 456103388450 + 847288609443 z. -/
def route181 : Chain :=
  ⟨⟨42615172787986, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42615172787986 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 4517375 (mod 8388608): B = 42631300935442 (mod 79164837199872), clock 43, endpoint 50697333938 + 94143178827 z. -/
def route182 : Chain :=
  ⟨⟨42631300935442, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42631300935442 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 4518151 (mod 8388608): B = 42638624190226 (mod 79164837199872), clock 43, endpoint 50706042788 + 94143178827 z. -/
def route183 : Chain :=
  ⟨⟨42638624190226, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42638624190226 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 4518434 (mod 8388608): B = 42641294913298 (mod 79164837199872), clock 43, endpoint 152127656462 + 282429536481 z. -/
def route184 : Chain :=
  ⟨⟨42641294913298, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42641294913298 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 4518559 (mod 8388608): B = 42642474561298 (mod 79164837199872), clock 43, endpoint 50710621664 + 94143178827 z. -/
def route185 : Chain :=
  ⟨⟨42642474561298, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42642474561298 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 4518994 (mod 8388608): B = 42646579736338 (mod 79164837199872), clock 43, endpoint 152146510667 + 282429536481 z. -/
def route186 : Chain :=
  ⟨⟨42646579736338, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42646579736338 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 4519002 (mod 8388608): B = 42646655233810 (mod 79164837199872), clock 43, endpoint 152146780013 + 282429536481 z. -/
def route187 : Chain :=
  ⟨⟨42646655233810, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42646655233810 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 4519151 (mod 8388608): B = 42648061374226 (mod 79164837199872), clock 43, endpoint 50717265527 + 94143178827 z. -/
def route188 : Chain :=
  ⟨⟨42648061374226, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42648061374226 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 4519421 (mod 8388608): B = 42650609413906 (mod 79164837199872), clock 43, endpoint 16906765223 + 31381059609 z. -/
def route189 : Chain :=
  ⟨⟨42650609413906, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42650609413906 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 4519625 (mod 8388608): B = 42652534599442 (mod 79164837199872), clock 43, endpoint 16907528369 + 31381059609 z. -/
def route190 : Chain :=
  ⟨⟨42652534599442, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42652534599442 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 4519776 (mod 8388608): B = 42653959614226 (mod 79164837199872), clock 43, endpoint 50724279740 + 94143178827 z. -/
def route191 : Chain :=
  ⟨⟨42653959614226, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42653959614226 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 4519835 (mod 8388608): B = 42654516408082 (mod 79164837199872), clock 43, endpoint 456524476931 + 847288609443 z. -/
def route192 : Chain :=
  ⟨⟨42654516408082, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42654516408082 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 4520269 (mod 8388608): B = 42658612145938 (mod 79164837199872), clock 43, endpoint 5636645840 + 10460353203 z. -/
def route193 : Chain :=
  ⟨⟨42658612145938, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42658612145938 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 4520446 (mod 8388608): B = 42660282527506 (mod 79164837199872), clock 43, endpoint 456586190786 + 847288609443 z. -/
def route194 : Chain :=
  ⟨⟨42660282527506, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42660282527506 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 4520925 (mod 8388608): B = 42664802938642 (mod 79164837199872), clock 43, endpoint 50737174670 + 94143178827 z. -/
def route195 : Chain :=
  ⟨⟨42664802938642, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42664802938642 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 4521360 (mod 8388608): B = 42668908113682 (mod 79164837199872), clock 43, endpoint 152226169688 + 282429536481 z. -/
def route196 : Chain :=
  ⟨⟨42668908113682, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42668908113682 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 4521412 (mod 8388608): B = 42669398847250 (mod 79164837199872), clock 43, endpoint 50742640145 + 94143178827 z. -/
def route197 : Chain :=
  ⟨⟨42669398847250, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42669398847250 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 4521707 (mod 8388608): B = 42672182816530 (mod 79164837199872), clock 43, endpoint 152237852561 + 282429536481 z. -/
def route198 : Chain :=
  ⟨⟨42672182816530, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42672182816530 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 4521847 (mod 8388608): B = 42673504022290 (mod 79164837199872), clock 43, endpoint 152242566113 + 282429536481 z. -/
def route199 : Chain :=
  ⟨⟨42673504022290, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42673504022290 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 4521940 (mod 8388608): B = 42674381680402 (mod 79164837199872), clock 43, endpoint 456737091767 + 847288609443 z. -/
def route200 : Chain :=
  ⟨⟨42674381680402, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42674381680402 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 4521993 (mod 8388608): B = 42674881851154 (mod 79164837199872), clock 43, endpoint 16916386853 + 31381059609 z. -/
def route201 : Chain :=
  ⟨⟨42674881851154, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42674881851154 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 4522518 (mod 8388608): B = 42679836372754 (mod 79164837199872), clock 43, endpoint 152265157490 + 282429536481 z. -/
def route202 : Chain :=
  ⟨⟨42679836372754, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42679836372754 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 4522558 (mod 8388608): B = 42680213860114 (mod 79164837199872), clock 43, endpoint 456799512656 + 847288609443 z. -/
def route203 : Chain :=
  ⟨⟨42680213860114, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42680213860114 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 4522786 (mod 8388608): B = 42682365538066 (mod 79164837199872), clock 43, endpoint 152274180575 + 282429536481 z. -/
def route204 : Chain :=
  ⟨⟨42682365538066, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42682365538066 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 4522836 (mod 8388608): B = 42682837397266 (mod 79164837199872), clock 43, endpoint 4111448327588 + 7625597484987 z. -/
def route205 : Chain :=
  ⟨⟨42682837397266, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42682837397266 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 4522983 (mod 8388608): B = 42684224663314 (mod 79164837199872), clock 43, endpoint 50760271073 + 94143178827 z. -/
def route206 : Chain :=
  ⟨⟨42684224663314, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42684224663314 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 4523282 (mod 8388608): B = 42687046381330 (mod 79164837199872), clock 43, endpoint 16921208891 + 31381059609 z. -/
def route207 : Chain :=
  ⟨⟨42687046381330, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42687046381330 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 4523415 (mod 8388608): B = 42688301526802 (mod 79164837199872), clock 43, endpoint 152295357887 + 282429536481 z. -/
def route208 : Chain :=
  ⟨⟨42688301526802, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42688301526802 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 4523499 (mod 8388608): B = 42689094250258 (mod 79164837199872), clock 43, endpoint 456894558056 + 847288609443 z. -/
def route209 : Chain :=
  ⟨⟨42689094250258, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42689094250258 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 4523879 (mod 8388608): B = 42692680380178 (mod 79164837199872), clock 43, endpoint 5641147406 + 10460353203 z. -/
def route210 : Chain :=
  ⟨⟨42692680380178, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42692680380178 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 4523916 (mod 8388608): B = 42693029555986 (mod 79164837199872), clock 43, endpoint 456936677003 + 847288609443 z. -/
def route211 : Chain :=
  ⟨⟨42693029555986, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42693029555986 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 4525230 (mod 8388608): B = 42705430015762 (mod 79164837199872), clock 43, endpoint 16928496191 + 31381059609 z. -/
def route212 : Chain :=
  ⟨⟨42705430015762, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42705430015762 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 4525641 (mod 8388608): B = 42709308698386 (mod 79164837199872), clock 43, endpoint 152370303356 + 282429536481 z. -/
def route213 : Chain :=
  ⟨⟨42709308698386, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42709308698386 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 4525833 (mod 8388608): B = 42711120637714 (mod 79164837199872), clock 43, endpoint 50792255885 + 94143178827 z. -/
def route214 : Chain :=
  ⟨⟨42711120637714, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42711120637714 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 4525938 (mod 8388608): B = 42712111542034 (mod 79164837199872), clock 43, endpoint 50793434273 + 94143178827 z. -/
def route215 : Chain :=
  ⟨⟨42712111542034, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42712111542034 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 4525964 (mod 8388608): B = 42712356908818 (mod 79164837199872), clock 43, endpoint 152381178191 + 282429536481 z. -/
def route216 : Chain :=
  ⟨⟨42712356908818, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42712356908818 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 4526039 (mod 8388608): B = 42713064697618 (mod 79164837199872), clock 43, endpoint 4114359989309 + 7625597484987 z. -/
def route217 : Chain :=
  ⟨⟨42713064697618, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42713064697618 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 4526162 (mod 8388608): B = 42714225471250 (mod 79164837199872), clock 43, endpoint 152387844500 + 282429536481 z. -/
def route218 : Chain :=
  ⟨⟨42714225471250, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42714225471250 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 4526239 (mod 8388608): B = 42714952134418 (mod 79164837199872), clock 43, endpoint 16932270773 + 31381059609 z. -/
def route219 : Chain :=
  ⟨⟨42714952134418, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42714952134418 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 4526390 (mod 8388608): B = 42716377149202 (mod 79164837199872), clock 43, endpoint 50798506952 + 94143178827 z. -/
def route220 : Chain :=
  ⟨⟨42716377149202, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42716377149202 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 4526519 (mod 8388608): B = 42717594545938 (mod 79164837199872), clock 43, endpoint 16933318229 + 31381059609 z. -/
def route221 : Chain :=
  ⟨⟨42717594545938, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42717594545938 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 4526720 (mod 8388608): B = 42719491419922 (mod 79164837199872), clock 43, endpoint 152406631370 + 282429536481 z. -/
def route222 : Chain :=
  ⟨⟨42719491419922, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42719491419922 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 4526864 (mod 8388608): B = 42720850374418 (mod 79164837199872), clock 43, endpoint 457234438778 + 847288609443 z. -/
def route223 : Chain :=
  ⟨⟨42720850374418, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42720850374418 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 4527079 (mod 8388608): B = 42722879368978 (mod 79164837199872), clock 43, endpoint 16935413141 + 31381059609 z. -/
def route224 : Chain :=
  ⟨⟨42722879368978, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42722879368978 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 4527346 (mod 8388608): B = 42725399097106 (mod 79164837199872), clock 43, endpoint 152427707678 + 282429536481 z. -/
def route225 : Chain :=
  ⟨⟨42725399097106, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42725399097106 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 4527348 (mod 8388608): B = 42725417971474 (mod 79164837199872), clock 43, endpoint 1371849975119 + 2541865828329 z. -/
def route226 : Chain :=
  ⟨⟨42725417971474, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42725417971474 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 4527401 (mod 8388608): B = 42725918142226 (mod 79164837199872), clock 43, endpoint 50809853144 + 94143178827 z. -/
def route227 : Chain :=
  ⟨⟨42725918142226, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42725918142226 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 4527450 (mod 8388608): B = 42726380564242 (mod 79164837199872), clock 43, endpoint 152431209173 + 282429536481 z. -/
def route228 : Chain :=
  ⟨⟨42726380564242, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42726380564242 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 4527496 (mod 8388608): B = 42726814674706 (mod 79164837199872), clock 43, endpoint 152432757911 + 282429536481 z. -/
def route229 : Chain :=
  ⟨⟨42726814674706, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42726814674706 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 4528042 (mod 8388608): B = 42731967377170 (mod 79164837199872), clock 43, endpoint 152451140762 + 282429536481 z. -/
def route230 : Chain :=
  ⟨⟨42731967377170, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42731967377170 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 4528359 (mod 8388608): B = 42734958964498 (mod 79164837199872), clock 43, endpoint 152461813592 + 282429536481 z. -/
def route231 : Chain :=
  ⟨⟨42734958964498, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42734958964498 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 4528512 (mod 8388608): B = 42736402853650 (mod 79164837199872), clock 43, endpoint 457400894483 + 847288609443 z. -/
def route232 : Chain :=
  ⟨⟨42736402853650, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42736402853650 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 4528690 (mod 8388608): B = 42738082672402 (mod 79164837199872), clock 43, endpoint 50824319258 + 94143178827 z. -/
def route233 : Chain :=
  ⟨⟨42738082672402, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42738082672402 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 4528878 (mod 8388608): B = 42739856862994 (mod 79164837199872), clock 43, endpoint 152479287398 + 282429536481 z. -/
def route234 : Chain :=
  ⟨⟨42739856862994, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42739856862994 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 4528912 (mod 8388608): B = 42740177727250 (mod 79164837199872), clock 43, endpoint 152480432117 + 282429536481 z. -/
def route235 : Chain :=
  ⟨⟨42740177727250, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42740177727250 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 4529457 (mod 8388608): B = 42745320992530 (mod 79164837199872), clock 43, endpoint 50832927101 + 94143178827 z. -/
def route236 : Chain :=
  ⟨⟨42745320992530, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42745320992530 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 4529513 (mod 8388608): B = 42745849474834 (mod 79164837199872), clock 43, endpoint 5648172842 + 10460353203 z. -/
def route237 : Chain :=
  ⟨⟨42745849474834, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42745849474834 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 4529686 (mod 8388608): B = 42747482107666 (mod 79164837199872), clock 43, endpoint 16945165703 + 31381059609 z. -/
def route238 : Chain :=
  ⟨⟨42747482107666, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42747482107666 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 4530583 (mod 8388608): B = 42755947261714 (mod 79164837199872), clock 43, endpoint 152536691720 + 282429536481 z. -/
def route239 : Chain :=
  ⟨⟨42755947261714, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42755947261714 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 4530670 (mod 8388608): B = 42756768296722 (mod 79164837199872), clock 43, endpoint 457618862567 + 847288609443 z. -/
def route240 : Chain :=
  ⟨⟨42756768296722, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42756768296722 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 4531332 (mod 8388608): B = 42763015712530 (mod 79164837199872), clock 43, endpoint 1373057182973 + 2541865828329 z. -/
def route241 : Chain :=
  ⟨⟨42763015712530, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42763015712530 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 4531534 (mod 8388608): B = 42764922023698 (mod 79164837199872), clock 43, endpoint 152568710201 + 282429536481 z. -/
def route242 : Chain :=
  ⟨⟨42764922023698, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42764922023698 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 4531809 (mod 8388608): B = 42767517249298 (mod 79164837199872), clock 43, endpoint 16953107663 + 31381059609 z. -/
def route243 : Chain :=
  ⟨⟨42767517249298, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42767517249298 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 4532071 (mod 8388608): B = 42769989791506 (mod 79164837199872), clock 43, endpoint 5651362595 + 10460353203 z. -/
def route244 : Chain :=
  ⟨⟨42769989791506, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42769989791506 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 4532104 (mod 8388608): B = 42770301218578 (mod 79164837199872), clock 43, endpoint 457763703266 + 847288609443 z. -/
def route245 : Chain :=
  ⟨⟨42770301218578, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42770301218578 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 4532273 (mod 8388608): B = 42771896102674 (mod 79164837199872), clock 43, endpoint 50864530340 + 94143178827 z. -/
def route246 : Chain :=
  ⟨⟨42771896102674, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42771896102674 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 4532923 (mod 8388608): B = 42778030272274 (mod 79164837199872), clock 43, endpoint 16957275041 + 31381059609 z. -/
def route247 : Chain :=
  ⟨⟨42778030272274, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42778030272274 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 4533074 (mod 8388608): B = 42779455287058 (mod 79164837199872), clock 43, endpoint 50873519756 + 94143178827 z. -/
def route248 : Chain :=
  ⟨⟨42779455287058, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42779455287058 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 4533379 (mod 8388608): B = 42782333628178 (mod 79164837199872), clock 43, endpoint 152630828075 + 282429536481 z. -/
def route249 : Chain :=
  ⟨⟨42782333628178, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42782333628178 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 4533666 (mod 8388608): B = 42785042099986 (mod 79164837199872), clock 43, endpoint 50880163619 + 94143178827 z. -/
def route250 : Chain :=
  ⟨⟨42785042099986, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42785042099986 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 4533680 (mod 8388608): B = 42785174220562 (mod 79164837199872), clock 43, endpoint 1373768659892 + 2541865828329 z. -/
def route251 : Chain :=
  ⟨⟨42785174220562, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42785174220562 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 4533891 (mod 8388608): B = 42787165466386 (mod 79164837199872), clock 43, endpoint 152648066207 + 282429536481 z. -/
def route252 : Chain :=
  ⟨⟨42787165466386, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42787165466386 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 4534183 (mod 8388608): B = 42789921124114 (mod 79164837199872), clock 43, endpoint 16961988593 + 31381059609 z. -/
def route253 : Chain :=
  ⟨⟨42789921124114, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42789921124114 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 4534302 (mod 8388608): B = 42791044149010 (mod 79164837199872), clock 43, endpoint 457985711537 + 847288609443 z. -/
def route254 : Chain :=
  ⟨⟨42791044149010, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42791044149010 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 4534516 (mod 8388608): B = 42793063706386 (mod 79164837199872), clock 43, endpoint 152669108846 + 282429536481 z. -/
def route255 : Chain :=
  ⟨⟨42793063706386, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42793063706386 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 4534699 (mod 8388608): B = 42794790711058 (mod 79164837199872), clock 43, endpoint 16963918904 + 31381059609 z. -/
def route256 : Chain :=
  ⟨⟨42794790711058, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42794790711058 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 4534849 (mod 8388608): B = 42796206288658 (mod 79164837199872), clock 43, endpoint 50893440122 + 94143178827 z. -/
def route257 : Chain :=
  ⟨⟨42796206288658, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42796206288658 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 4535039 (mod 8388608): B = 42797999353618 (mod 79164837199872), clock 43, endpoint 152686717328 + 282429536481 z. -/
def route258 : Chain :=
  ⟨⟨42797999353618, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42797999353618 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 4535299 (mod 8388608): B = 42800453021458 (mod 79164837199872), clock 43, endpoint 458086413197 + 847288609443 z. -/
def route259 : Chain :=
  ⟨⟨42800453021458, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42800453021458 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 4535791 (mod 8388608): B = 42805096115986 (mod 79164837199872), clock 43, endpoint 50904011945 + 94143178827 z. -/
def route260 : Chain :=
  ⟨⟨42805096115986, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42805096115986 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 4536160 (mod 8388608): B = 42808578436882 (mod 79164837199872), clock 43, endpoint 16969384379 + 31381059609 z. -/
def route261 : Chain :=
  ⟨⟨42808578436882, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42808578436882 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 4536436 (mod 8388608): B = 42811183099666 (mod 79164837199872), clock 43, endpoint 458201255510 + 847288609443 z. -/
def route262 : Chain :=
  ⟨⟨42811183099666, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42811183099666 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 4536471 (mod 8388608): B = 42811513401106 (mod 79164837199872), clock 43, endpoint 458204790674 + 847288609443 z. -/
def route263 : Chain :=
  ⟨⟨42811513401106, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42811513401106 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 4537042 (mod 8388608): B = 42816902033170 (mod 79164837199872), clock 43, endpoint 50918051594 + 94143178827 z. -/
def route264 : Chain :=
  ⟨⟨42816902033170, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42816902033170 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 4537287 (mod 8388608): B = 42819214143250 (mod 79164837199872), clock 43, endpoint 50920801166 + 94143178827 z. -/
def route265 : Chain :=
  ⟨⟨42819214143250, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42819214143250 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 4537850 (mod 8388608): B = 42824527277842 (mod 79164837199872), clock 43, endpoint 50927119571 + 94143178827 z. -/
def route266 : Chain :=
  ⟨⟨42824527277842, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42824527277842 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 4537914 (mod 8388608): B = 42825131257618 (mod 79164837199872), clock 43, endpoint 50927837825 + 94143178827 z. -/
def route267 : Chain :=
  ⟨⟨42825131257618, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42825131257618 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 4538311 (mod 8388608): B = 42828877819666 (mod 79164837199872), clock 43, endpoint 152796879758 + 282429536481 z. -/
def route268 : Chain :=
  ⟨⟨42828877819666, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42828877819666 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 4538539 (mod 8388608): B = 42831029497618 (mod 79164837199872), clock 43, endpoint 50934852038 + 94143178827 z. -/
def route269 : Chain :=
  ⟨⟨42831029497618, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42831029497618 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 4538671 (mod 8388608): B = 42832275205906 (mod 79164837199872), clock 43, endpoint 16978777814 + 31381059609 z. -/
def route270 : Chain :=
  ⟨⟨42832275205906, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42832275205906 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 4538834 (mod 8388608): B = 42833813466898 (mod 79164837199872), clock 43, endpoint 152814488240 + 282429536481 z. -/
def route271 : Chain :=
  ⟨⟨42833813466898, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42833813466898 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 4539233 (mod 8388608): B = 42837578903314 (mod 79164837199872), clock 43, endpoint 458483765582 + 847288609443 z. -/
def route272 : Chain :=
  ⟨⟨42837578903314, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42837578903314 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 4539862 (mod 8388608): B = 42843514892050 (mod 79164837199872), clock 43, endpoint 50949699725 + 94143178827 z. -/
def route273 : Chain :=
  ⟨⟨42843514892050, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42843514892050 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 4539983 (mod 8388608): B = 42844656791314 (mod 79164837199872), clock 43, endpoint 152853173030 + 282429536481 z. -/
def route274 : Chain :=
  ⟨⟨42844656791314, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42844656791314 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 4540769 (mod 8388608): B = 42852074417938 (mod 79164837199872), clock 43, endpoint 50959878752 + 94143178827 z. -/
def route275 : Chain :=
  ⟨⟨42852074417938, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42852074417938 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 4541000 (mod 8388608): B = 42854254407442 (mod 79164837199872), clock 43, endpoint 5662496801 + 10460353203 z. -/
def route276 : Chain :=
  ⟨⟨42854254407442, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42854254407442 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 4542580 (mod 8388608): B = 42869165158162 (mod 79164837199872), clock 43, endpoint 1376465484665 + 2541865828329 z. -/
def route277 : Chain :=
  ⟨⟨42869165158162, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42869165158162 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 4543007 (mod 8388608): B = 42873194835730 (mod 79164837199872), clock 43, endpoint 50984995247 + 94143178827 z. -/
def route278 : Chain :=
  ⟨⟨42873194835730, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42873194835730 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 4543019 (mod 8388608): B = 42873308081938 (mod 79164837199872), clock 43, endpoint 16995043307 + 31381059609 z. -/
def route279 : Chain :=
  ⟨⟨42873308081938, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42873308081938 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 4543657 (mod 8388608): B = 42879329005330 (mod 79164837199872), clock 43, endpoint 50992290029 + 94143178827 z. -/
def route280 : Chain :=
  ⟨⟨42879329005330, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42879329005330 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 4543726 (mod 8388608): B = 42879980171026 (mod 79164837199872), clock 43, endpoint 50993064398 + 94143178827 z. -/
def route281 : Chain :=
  ⟨⟨42879980171026, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42879980171026 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 4543901 (mod 8388608): B = 42881631678226 (mod 79164837199872), clock 43, endpoint 50995028378 + 94143178827 z. -/
def route282 : Chain :=
  ⟨⟨42881631678226, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42881631678226 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 4543927 (mod 8388608): B = 42881877045010 (mod 79164837199872), clock 43, endpoint 152985960506 + 282429536481 z. -/
def route283 : Chain :=
  ⟨⟨42881877045010, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42881877045010 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 4544414 (mod 8388608): B = 42886472953618 (mod 79164837199872), clock 43, endpoint 153002356931 + 282429536481 z. -/
def route284 : Chain :=
  ⟨⟨42886472953618, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42886472953618 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 4544495 (mod 8388608): B = 42887237365522 (mod 79164837199872), clock 43, endpoint 17000564897 + 31381059609 z. -/
def route285 : Chain :=
  ⟨⟨42887237365522, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42887237365522 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 4545534 (mod 8388608): B = 42897042599698 (mod 79164837199872), clock 43, endpoint 459120196028 + 847288609443 z. -/
def route286 : Chain :=
  ⟨⟨42897042599698, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42897042599698 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 4545726 (mod 8388608): B = 42898854539026 (mod 79164837199872), clock 43, endpoint 153046529642 + 282429536481 z. -/
def route287 : Chain :=
  ⟨⟨42898854539026, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42898854539026 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 4546333 (mod 8388608): B = 42904582909714 (mod 79164837199872), clock 43, endpoint 153066966254 + 282429536481 z. -/
def route288 : Chain :=
  ⟨⟨42904582909714, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42904582909714 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 4546752 (mod 8388608): B = 42908537089810 (mod 79164837199872), clock 43, endpoint 459243219719 + 847288609443 z. -/
def route289 : Chain :=
  ⟨⟨42908537089810, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42908537089810 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 4547332 (mod 8388608): B = 42914010656530 (mod 79164837199872), clock 43, endpoint 459301802429 + 847288609443 z. -/
def route290 : Chain :=
  ⟨⟨42914010656530, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42914010656530 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 4547485 (mod 8388608): B = 42915454545682 (mod 79164837199872), clock 43, endpoint 459317256149 + 847288609443 z. -/
def route291 : Chain :=
  ⟨⟨42915454545682, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42915454545682 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 4547545 (mod 8388608): B = 42916020776722 (mod 79164837199872), clock 43, endpoint 17011974683 + 31381059609 z. -/
def route292 : Chain :=
  ⟨⟨42916020776722, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42916020776722 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 4547582 (mod 8388608): B = 42916369952530 (mod 79164837199872), clock 43, endpoint 153109017866 + 282429536481 z. -/
def route293 : Chain :=
  ⟨⟨42916369952530, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42916369952530 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 4547886 (mod 8388608): B = 42919238856466 (mod 79164837199872), clock 43, endpoint 153119253008 + 282429536481 z. -/
def route294 : Chain :=
  ⟨⟨42919238856466, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42919238856466 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 4547961 (mod 8388608): B = 42919946645266 (mod 79164837199872), clock 43, endpoint 5671176968 + 10460353203 z. -/
def route295 : Chain :=
  ⟨⟨42919946645266, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42919946645266 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 4548530 (mod 8388608): B = 42925316402962 (mod 79164837199872), clock 43, endpoint 51046978448 + 94143178827 z. -/
def route296 : Chain :=
  ⟨⟨42925316402962, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42925316402962 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 4549537 (mod 8388608): B = 42934819647250 (mod 79164837199872), clock 43, endpoint 459524517734 + 847288609443 z. -/
def route297 : Chain :=
  ⟨⟨42934819647250, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42934819647250 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 4549611 (mod 8388608): B = 42935517998866 (mod 79164837199872), clock 43, endpoint 51059110232 + 94143178827 z. -/
def route298 : Chain :=
  ⟨⟨42935517998866, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42935517998866 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 4549775 (mod 8388608): B = 42937065697042 (mod 79164837199872), clock 43, endpoint 5673438974 + 10460353203 z. -/
def route299 : Chain :=
  ⟨⟨42937065697042, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42937065697042 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 4549913 (mod 8388608): B = 42938368028434 (mod 79164837199872), clock 43, endpoint 17020833167 + 31381059609 z. -/
def route300 : Chain :=
  ⟨⟨42938368028434, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42938368028434 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 4549940 (mod 8388608): B = 42938622832402 (mod 79164837199872), clock 43, endpoint 459565222616 + 847288609443 z. -/
def route301 : Chain :=
  ⟨⟨42938622832402, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42938622832402 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 4550550 (mod 8388608): B = 42944379514642 (mod 79164837199872), clock 43, endpoint 51069648386 + 94143178827 z. -/
def route302 : Chain :=
  ⟨⟨42944379514642, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42944379514642 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 4551113 (mod 8388608): B = 42949692649234 (mod 79164837199872), clock 43, endpoint 51075966791 + 94143178827 z. -/
def route303 : Chain :=
  ⟨⟨42949692649234, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42949692649234 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 4551209 (mod 8388608): B = 42950598618898 (mod 79164837199872), clock 43, endpoint 459693397550 + 847288609443 z. -/
def route304 : Chain :=
  ⟨⟨42950598618898, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42950598618898 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 4551280 (mod 8388608): B = 42951268658962 (mod 79164837199872), clock 43, endpoint 51077840987 + 94143178827 z. -/
def route305 : Chain :=
  ⟨⟨42951268658962, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42951268658962 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 4551303 (mod 8388608): B = 42951485714194 (mod 79164837199872), clock 43, endpoint 5675344346 + 10460353203 z. -/
def route306 : Chain :=
  ⟨⟨42951485714194, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42951485714194 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 4551629 (mod 8388608): B = 42954562236178 (mod 79164837199872), clock 43, endpoint 459735819518 + 847288609443 z. -/
def route307 : Chain :=
  ⟨⟨42954562236178, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42954562236178 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 4552105 (mod 8388608): B = 42959054335762 (mod 79164837199872), clock 43, endpoint 5676344417 + 10460353203 z. -/
def route308 : Chain :=
  ⟨⟨42959054335762, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42959054335762 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 4552508 (mod 8388608): B = 42962857520914 (mod 79164837199872), clock 43, endpoint 1379473807850 + 2541865828329 z. -/
def route309 : Chain :=
  ⟨⟨42962857520914, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42962857520914 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 4552579 (mod 8388608): B = 42963527560978 (mod 79164837199872), clock 43, endpoint 1379495321846 + 2541865828329 z. -/
def route310 : Chain :=
  ⟨⟨42963527560978, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42963527560978 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 4552786 (mod 8388608): B = 42965481058066 (mod 79164837199872), clock 43, endpoint 459852681917 + 847288609443 z. -/
def route311 : Chain :=
  ⟨⟨42965481058066, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42965481058066 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 4553327 (mod 8388608): B = 42970586574610 (mod 79164837199872), clock 43, endpoint 5677868216 + 10460353203 z. -/
def route312 : Chain :=
  ⟨⟨42970586574610, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42970586574610 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 4553367 (mod 8388608): B = 42970964061970 (mod 79164837199872), clock 43, endpoint 459911365634 + 847288609443 z. -/
def route313 : Chain :=
  ⟨⟨42970964061970, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42970964061970 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 4553438 (mod 8388608): B = 42971634102034 (mod 79164837199872), clock 43, endpoint 51102059663 + 94143178827 z. -/
def route314 : Chain :=
  ⟨⟨42971634102034, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42971634102034 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 4553786 (mod 8388608): B = 42974918242066 (mod 79164837199872), clock 43, endpoint 51105965177 + 94143178827 z. -/
def route315 : Chain :=
  ⟨⟨42974918242066, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42974918242066 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 4553914 (mod 8388608): B = 42976126201618 (mod 79164837199872), clock 43, endpoint 17035800563 + 31381059609 z. -/
def route316 : Chain :=
  ⟨⟨42976126201618, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42976126201618 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 4554030 (mod 8388608): B = 42977220914962 (mod 79164837199872), clock 43, endpoint 51108703526 + 94143178827 z. -/
def route317 : Chain :=
  ⟨⟨42977220914962, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42977220914962 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 4554132 (mod 8388608): B = 42978183507730 (mod 79164837199872), clock 43, endpoint 459988634207 + 847288609443 z. -/
def route318 : Chain :=
  ⟨⟨42978183507730, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42978183507730 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 4554568 (mod 8388608): B = 42982298119954 (mod 79164837199872), clock 43, endpoint 153344224082 + 282429536481 z. -/
def route319 : Chain :=
  ⟨⟨42982298119954, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42982298119954 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 4554665 (mod 8388608): B = 42983213526802 (mod 79164837199872), clock 43, endpoint 51115829969 + 94143178827 z. -/
def route320 : Chain :=
  ⟨⟨42983213526802, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42983213526802 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 4554916 (mod 8388608): B = 42985582259986 (mod 79164837199872), clock 43, endpoint 153355940624 + 282429536481 z. -/
def route321 : Chain :=
  ⟨⟨42985582259986, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42985582259986 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 4555103 (mod 8388608): B = 42987347013394 (mod 79164837199872), clock 43, endpoint 5680082837 + 10460353203 z. -/
def route322 : Chain :=
  ⟨⟨42987347013394, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42987347013394 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 4555332 (mod 8388608): B = 42989508128530 (mod 79164837199872), clock 43, endpoint 460109839814 + 847288609443 z. -/
def route323 : Chain :=
  ⟨⟨42989508128530, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42989508128530 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 4555343 (mod 8388608): B = 42989611937554 (mod 79164837199872), clock 43, endpoint 17041146329 + 31381059609 z. -/
def route324 : Chain :=
  ⟨⟨42989611937554, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42989611937554 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 4556039 (mod 8388608): B = 42996180217618 (mod 79164837199872), clock 43, endpoint 5681250002 + 10460353203 z. -/
def route325 : Chain :=
  ⟨⟨42996180217618, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42996180217618 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 4557144 (mod 8388608): B = 43006608305938 (mod 79164837199872), clock 43, endpoint 153430953428 + 282429536481 z. -/
def route326 : Chain :=
  ⟨⟨43006608305938, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43006608305938 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 4557186 (mod 8388608): B = 43007004667666 (mod 79164837199872), clock 43, endpoint 17048040833 + 31381059609 z. -/
def route327 : Chain :=
  ⟨⟨43007004667666, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43007004667666 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 4557207 (mod 8388608): B = 43007202848530 (mod 79164837199872), clock 43, endpoint 460299223577 + 847288609443 z. -/
def route328 : Chain :=
  ⟨⟨43007202848530, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43007202848530 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 4557271 (mod 8388608): B = 43007806828306 (mod 79164837199872), clock 43, endpoint 153435229292 + 282429536481 z. -/
def route329 : Chain :=
  ⟨⟨43007806828306, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43007806828306 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 4557272 (mod 8388608): B = 43007816265490 (mod 79164837199872), clock 43, endpoint 51145087655 + 94143178827 z. -/
def route330 : Chain :=
  ⟨⟨43007816265490, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43007816265490 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 4557828 (mod 8388608): B = 43013063339794 (mod 79164837199872), clock 43, endpoint 153453982493 + 282429536481 z. -/
def route331 : Chain :=
  ⟨⟨43013063339794, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43013063339794 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 4558611 (mod 8388608): B = 43020452654866 (mod 79164837199872), clock 43, endpoint 460441034138 + 847288609443 z. -/
def route332 : Chain :=
  ⟨⟨43020452654866, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43020452654866 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 4559704 (mod 8388608): B = 43030767496978 (mod 79164837199872), clock 43, endpoint 51172381361 + 94143178827 z. -/
def route333 : Chain :=
  ⟨⟨43030767496978, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43030767496978 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 4560041 (mod 8388608): B = 43033947827986 (mod 79164837199872), clock 43, endpoint 17058721142 + 31381059609 z. -/
def route334 : Chain :=
  ⟨⟨43033947827986, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43033947827986 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 4560659 (mod 8388608): B = 43039780007698 (mod 79164837199872), clock 43, endpoint 1381943675126 + 2541865828329 z. -/
def route335 : Chain :=
  ⟨⟨43039780007698, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43039780007698 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 4560703 (mod 8388608): B = 43040195243794 (mod 79164837199872), clock 43, endpoint 17061197627 + 31381059609 z. -/
def route336 : Chain :=
  ⟨⟨43040195243794, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43040195243794 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 4561341 (mod 8388608): B = 43046216167186 (mod 79164837199872), clock 43, endpoint 51190752989 + 94143178827 z. -/
def route337 : Chain :=
  ⟨⟨43046216167186, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43046216167186 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 4561424 (mod 8388608): B = 43046999453458 (mod 79164837199872), clock 43, endpoint 460725160283 + 847288609443 z. -/
def route338 : Chain :=
  ⟨⟨43046999453458, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43046999453458 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 4561743 (mod 8388608): B = 43050009915154 (mod 79164837199872), clock 43, endpoint 153585793592 + 282429536481 z. -/
def route339 : Chain :=
  ⟨⟨43050009915154, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43050009915154 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 4561754 (mod 8388608): B = 43050113724178 (mod 79164837199872), clock 43, endpoint 153586163942 + 282429536481 z. -/
def route340 : Chain :=
  ⟨⟨43050113724178, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43050113724178 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 4561889 (mod 8388608): B = 43051387744018 (mod 79164837199872), clock 43, endpoint 1382316382370 + 2541865828329 z. -/
def route341 : Chain :=
  ⟨⟨43051387744018, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43051387744018 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 4562052 (mod 8388608): B = 43052926005010 (mod 79164837199872), clock 43, endpoint 153596197073 + 282429536481 z. -/
def route342 : Chain :=
  ⟨⟨43052926005010, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43052926005010 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 4562170 (mod 8388608): B = 43054039592722 (mod 79164837199872), clock 43, endpoint 17066685548 + 31381059609 z. -/
def route343 : Chain :=
  ⟨⟨43054039592722, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43054039592722 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 4562333 (mod 8388608): B = 43055577853714 (mod 79164837199872), clock 43, endpoint 153605657846 + 282429536481 z. -/
def route344 : Chain :=
  ⟨⟨43055577853714, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43055577853714 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 4562874 (mod 8388608): B = 43060683370258 (mod 79164837199872), clock 43, endpoint 51207957452 + 94143178827 z. -/
def route345 : Chain :=
  ⟨⟨43060683370258, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43060683370258 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 4562942 (mod 8388608): B = 43061325098770 (mod 79164837199872), clock 43, endpoint 51208720598 + 94143178827 z. -/
def route346 : Chain :=
  ⟨⟨43061325098770, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43061325098770 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 4563383 (mod 8388608): B = 43065486896914 (mod 79164837199872), clock 43, endpoint 17071223276 + 31381059609 z. -/
def route347 : Chain :=
  ⟨⟨43065486896914, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43065486896914 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 4563663 (mod 8388608): B = 43068129308434 (mod 79164837199872), clock 43, endpoint 17072270732 + 31381059609 z. -/
def route348 : Chain :=
  ⟨⟨43068129308434, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43068129308434 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 4563758 (mod 8388608): B = 43069025840914 (mod 79164837199872), clock 43, endpoint 153653635064 + 282429536481 z. -/
def route349 : Chain :=
  ⟨⟨43069025840914, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43069025840914 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 4563798 (mod 8388608): B = 43069403328274 (mod 79164837199872), clock 43, endpoint 460964945378 + 847288609443 z. -/
def route350 : Chain :=
  ⟨⟨43069403328274, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43069403328274 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 4563880 (mod 8388608): B = 43070177177362 (mod 79164837199872), clock 43, endpoint 460973227763 + 847288609443 z. -/
def route351 : Chain :=
  ⟨⟨43070177177362, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43070177177362 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 4563900 (mod 8388608): B = 43070365921042 (mod 79164837199872), clock 43, endpoint 1382925743561 + 2541865828329 z. -/
def route352 : Chain :=
  ⟨⟨43070365921042, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43070365921042 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 4564116 (mod 8388608): B = 43072404352786 (mod 79164837199872), clock 43, endpoint 460997064863 + 847288609443 z. -/
def route353 : Chain :=
  ⟨⟨43072404352786, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43072404352786 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 4564338 (mod 8388608): B = 43074499407634 (mod 79164837199872), clock 43, endpoint 51224387546 + 94143178827 z. -/
def route354 : Chain :=
  ⟨⟨43074499407634, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43074499407634 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 4564350 (mod 8388608): B = 43074612653842 (mod 79164837199872), clock 43, endpoint 153673566653 + 282429536481 z. -/
def route355 : Chain :=
  ⟨⟨43074612653842, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43074612653842 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 4564419 (mod 8388608): B = 43075263819538 (mod 79164837199872), clock 43, endpoint 153675889760 + 282429536481 z. -/
def route356 : Chain :=
  ⟨⟨43075263819538, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43075263819538 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 4564427 (mod 8388608): B = 43075339317010 (mod 79164837199872), clock 43, endpoint 17075128790 + 31381059609 z. -/
def route357 : Chain :=
  ⟨⟨43075339317010, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43075339317010 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 4564668 (mod 8388608): B = 43077613678354 (mod 79164837199872), clock 43, endpoint 461052819443 + 847288609443 z. -/
def route358 : Chain :=
  ⟨⟨43077613678354, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43077613678354 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 4564755 (mod 8388608): B = 43078434713362 (mod 79164837199872), clock 43, endpoint 1383184820549 + 2541865828329 z. -/
def route359 : Chain :=
  ⟨⟨43078434713362, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43078434713362 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 4564931 (mod 8388608): B = 43080095657746 (mod 79164837199872), clock 43, endpoint 461079383672 + 847288609443 z. -/
def route360 : Chain :=
  ⟨⟨43080095657746, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43080095657746 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 4564976 (mod 8388608): B = 43080520331026 (mod 79164837199872), clock 43, endpoint 153694642961 + 282429536481 z. -/
def route361 : Chain :=
  ⟨⟨43080520331026, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43080520331026 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 4565150 (mod 8388608): B = 43082162401042 (mod 79164837199872), clock 43, endpoint 153700501232 + 282429536481 z. -/
def route362 : Chain :=
  ⟨⟨43082162401042, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43082162401042 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 4565729 (mod 8388608): B = 43087626530578 (mod 79164837199872), clock 43, endpoint 51239998379 + 94143178827 z. -/
def route363 : Chain :=
  ⟨⟨43087626530578, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43087626530578 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 4566214 (mod 8388608): B = 43092203564818 (mod 79164837199872), clock 43, endpoint 51245441408 + 94143178827 z. -/
def route364 : Chain :=
  ⟨⟨43092203564818, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43092203564818 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 4566432 (mod 8388608): B = 43094260870930 (mod 79164837199872), clock 43, endpoint 461230991687 + 847288609443 z. -/
def route365 : Chain :=
  ⟨⟨43094260870930, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43094260870930 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 4566896 (mod 8388608): B = 43098639724306 (mod 79164837199872), clock 43, endpoint 461277857855 + 847288609443 z. -/
def route366 : Chain :=
  ⟨⟨43098639724306, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43098639724306 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 4567190 (mod 8388608): B = 43101414256402 (mod 79164837199872), clock 43, endpoint 51256394804 + 94143178827 z. -/
def route367 : Chain :=
  ⟨⟨43101414256402, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43101414256402 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 4567193 (mod 8388608): B = 43101442567954 (mod 79164837199872), clock 43, endpoint 51256428473 + 94143178827 z. -/
def route368 : Chain :=
  ⟨⟨43101442567954, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43101442567954 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 4567828 (mod 8388608): B = 43107435179794 (mod 79164837199872), clock 43, endpoint 461371994210 + 847288609443 z. -/
def route369 : Chain :=
  ⟨⟨43107435179794, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43107435179794 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 4567887 (mod 8388608): B = 43107991973650 (mod 79164837199872), clock 43, endpoint 51264217055 + 94143178827 z. -/
def route370 : Chain :=
  ⟨⟨43107991973650, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43107991973650 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 4568374 (mod 8388608): B = 43112587882258 (mod 79164837199872), clock 43, endpoint 51269682530 + 94143178827 z. -/
def route371 : Chain :=
  ⟨⟨43112587882258, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43112587882258 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 4568477 (mod 8388608): B = 43113559912210 (mod 79164837199872), clock 43, endpoint 51270838472 + 94143178827 z. -/
def route372 : Chain :=
  ⟨⟨43113559912210, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43113559912210 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 4568559 (mod 8388608): B = 43114333761298 (mod 79164837199872), clock 43, endpoint 51271758737 + 94143178827 z. -/
def route373 : Chain :=
  ⟨⟨43114333761298, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43114333761298 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 4568813 (mod 8388608): B = 43116730806034 (mod 79164837199872), clock 43, endpoint 17091536438 + 31381059609 z. -/
def route374 : Chain :=
  ⟨⟨43116730806034, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43116730806034 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 4568841 (mod 8388608): B = 43116995047186 (mod 79164837199872), clock 43, endpoint 153824770649 + 282429536481 z. -/
def route375 : Chain :=
  ⟨⟨43116995047186, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43116995047186 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 4568964 (mod 8388608): B = 43118155820818 (mod 79164837199872), clock 43, endpoint 51276303947 + 94143178827 z. -/
def route376 : Chain :=
  ⟨⟨43118155820818, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43118155820818 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 4569131 (mod 8388608): B = 43119731830546 (mod 79164837199872), clock 43, endpoint 17092726049 + 31381059609 z. -/
def route377 : Chain :=
  ⟨⟨43119731830546, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43119731830546 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 4569329 (mod 8388608): B = 43121600392978 (mod 79164837199872), clock 43, endpoint 153841200743 + 282429536481 z. -/
def route378 : Chain :=
  ⟨⟨43121600392978, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43121600392978 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 4569545 (mod 8388608): B = 43123638824722 (mod 79164837199872), clock 43, endpoint 17094274787 + 31381059609 z. -/
def route379 : Chain :=
  ⟨⟨43123638824722, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43123638824722 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 4569902 (mod 8388608): B = 43127007899410 (mod 79164837199872), clock 43, endpoint 461581477904 + 847288609443 z. -/
def route380 : Chain :=
  ⟨⟨43127007899410, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43127007899410 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 4570045 (mod 8388608): B = 43128357416722 (mod 79164837199872), clock 43, endpoint 51288435731 + 94143178827 z. -/
def route381 : Chain :=
  ⟨⟨43128357416722, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43128357416722 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 4570372 (mod 8388608): B = 43131443375890 (mod 79164837199872), clock 43, endpoint 153876316700 + 282429536481 z. -/
def route382 : Chain :=
  ⟨⟨43131443375890, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43131443375890 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 4570600 (mod 8388608): B = 43133595053842 (mod 79164837199872), clock 43, endpoint 51294664352 + 94143178827 z. -/
def route383 : Chain :=
  ⟨⟨43133595053842, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43133595053842 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 4570674 (mod 8388608): B = 43134293405458 (mod 79164837199872), clock 43, endpoint 153886484504 + 282429536481 z. -/
def route384 : Chain :=
  ⟨⟨43134293405458, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43134293405458 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 4570991 (mod 8388608): B = 43137284992786 (mod 79164837199872), clock 43, endpoint 5699894717 + 10460353203 z. -/
def route385 : Chain :=
  ⟨⟨43137284992786, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43137284992786 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 4571068 (mod 8388608): B = 43138011655954 (mod 79164837199872), clock 43, endpoint 153899749784 + 282429536481 z. -/
def route386 : Chain :=
  ⟨⟨43138011655954, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43138011655954 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 4571216 (mod 8388608): B = 43139408359186 (mod 79164837199872), clock 43, endpoint 17100525854 + 31381059609 z. -/
def route387 : Chain :=
  ⟨⟨43139408359186, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43139408359186 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 4571611 (mod 8388608): B = 43143136046866 (mod 79164837199872), clock 43, endpoint 51306010544 + 94143178827 z. -/
def route388 : Chain :=
  ⟨⟨43143136046866, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43143136046866 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 4571950 (mod 8388608): B = 43146335252242 (mod 79164837199872), clock 43, endpoint 153929445158 + 282429536481 z. -/
def route389 : Chain :=
  ⟨⟨43146335252242, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43146335252242 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 4572015 (mod 8388608): B = 43146948669202 (mod 79164837199872), clock 43, endpoint 153931633598 + 282429536481 z. -/
def route390 : Chain :=
  ⟨⟨43146948669202, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43146948669202 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 4572151 (mod 8388608): B = 43148232126226 (mod 79164837199872), clock 43, endpoint 153936212471 + 282429536481 z. -/
def route391 : Chain :=
  ⟨⟨43148232126226, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43148232126226 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 4572286 (mod 8388608): B = 43149506146066 (mod 79164837199872), clock 43, endpoint 1385466819131 + 2541865828329 z. -/
def route392 : Chain :=
  ⟨⟨43149506146066, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43149506146066 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 4572376 (mod 8388608): B = 43150355492626 (mod 79164837199872), clock 43, endpoint 51314595941 + 94143178827 z. -/
def route393 : Chain :=
  ⟨⟨43150355492626, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43150355492626 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 4572683 (mod 8388608): B = 43153252708114 (mod 79164837199872), clock 43, endpoint 17106013775 + 31381059609 z. -/
def route394 : Chain :=
  ⟨⟨43153252708114, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43153252708114 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 4572898 (mod 8388608): B = 43155281702674 (mod 79164837199872), clock 43, endpoint 51320454212 + 94143178827 z. -/
def route395 : Chain :=
  ⟨⟨43155281702674, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43155281702674 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 4573262 (mod 8388608): B = 43158716837650 (mod 79164837199872), clock 43, endpoint 153973617869 + 282429536481 z. -/
def route396 : Chain :=
  ⟨⟨43158716837650, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43158716837650 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 4573282 (mod 8388608): B = 43158905581330 (mod 79164837199872), clock 43, endpoint 51324763745 + 94143178827 z. -/
def route397 : Chain :=
  ⟨⟨43158905581330, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43158905581330 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 4573408 (mod 8388608): B = 43160094666514 (mod 79164837199872), clock 43, endpoint 5702908646 + 10460353203 z. -/
def route398 : Chain :=
  ⟨⟨43160094666514, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43160094666514 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 4573559 (mod 8388608): B = 43161519681298 (mod 79164837199872), clock 43, endpoint 51327872444 + 94143178827 z. -/
def route399 : Chain :=
  ⟨⟨43161519681298, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43161519681298 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 4573906 (mod 8388608): B = 43164794384146 (mod 79164837199872), clock 43, endpoint 461985900617 + 847288609443 z. -/
def route400 : Chain :=
  ⟨⟨43164794384146, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43164794384146 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 4574377 (mod 8388608): B = 43169239297810 (mod 79164837199872), clock 43, endpoint 154011157940 + 282429536481 z. -/
def route401 : Chain :=
  ⟨⟨43169239297810, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43169239297810 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 4574431 (mod 8388608): B = 43169748905746 (mod 79164837199872), clock 43, endpoint 51337658675 + 94143178827 z. -/
def route402 : Chain :=
  ⟨⟨43169748905746, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43169748905746 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 4574534 (mod 8388608): B = 43170720935698 (mod 79164837199872), clock 43, endpoint 51338814617 + 94143178827 z. -/
def route403 : Chain :=
  ⟨⟨43170720935698, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43170720935698 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 4574571 (mod 8388608): B = 43171070111506 (mod 79164837199872), clock 43, endpoint 51339229859 + 94143178827 z. -/
def route404 : Chain :=
  ⟨⟨43171070111506, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43171070111506 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 4575056 (mod 8388608): B = 43175647145746 (mod 79164837199872), clock 43, endpoint 51344672888 + 94143178827 z. -/
def route405 : Chain :=
  ⟨⟨43175647145746, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43175647145746 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 4575150 (mod 8388608): B = 43176534241042 (mod 79164837199872), clock 43, endpoint 17115242609 + 31381059609 z. -/
def route406 : Chain :=
  ⟨⟨43176534241042, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43176534241042 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 4575152 (mod 8388608): B = 43176553115410 (mod 79164837199872), clock 43, endpoint 1386335257310 + 2541865828329 z. -/
def route407 : Chain :=
  ⟨⟨43176553115410, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43176553115410 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 4575455 (mod 8388608): B = 43179412582162 (mod 79164837199872), clock 43, endpoint 154047452285 + 282429536481 z. -/
def route408 : Chain :=
  ⟨⟨43179412582162, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43179412582162 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 4575854 (mod 8388608): B = 43183178018578 (mod 79164837199872), clock 43, endpoint 4159643919455 + 7625597484987 z. -/
def route409 : Chain :=
  ⟨⟨43183178018578, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43183178018578 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 4576093 (mod 8388608): B = 43185433505554 (mod 79164837199872), clock 43, endpoint 154068932612 + 282429536481 z. -/
def route410 : Chain :=
  ⟨⟨43185433505554, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43185433505554 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 4576240 (mod 8388608): B = 43186820771602 (mod 79164837199872), clock 43, endpoint 51357960614 + 94143178827 z. -/
def route411 : Chain :=
  ⟨⟨43186820771602, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43186820771602 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 4576342 (mod 8388608): B = 43187783364370 (mod 79164837199872), clock 43, endpoint 462231947999 + 847288609443 z. -/
def route412 : Chain :=
  ⟨⟨43187783364370, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43187783364370 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 4576534 (mod 8388608): B = 43189595303698 (mod 79164837199872), clock 43, endpoint 154083780299 + 282429536481 z. -/
def route413 : Chain :=
  ⟨⟨43189595303698, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43189595303698 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 4576797 (mod 8388608): B = 43192077283090 (mod 79164837199872), clock 43, endpoint 51364211681 + 94143178827 z. -/
def route414 : Chain :=
  ⟨⟨43192077283090, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43192077283090 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 4577106 (mod 8388608): B = 43194993372946 (mod 79164837199872), clock 43, endpoint 154103038523 + 282429536481 z. -/
def route415 : Chain :=
  ⟨⟨43194993372946, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43194993372946 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 4577170 (mod 8388608): B = 43195597352722 (mod 79164837199872), clock 43, endpoint 5707599752 + 10460353203 z. -/
def route416 : Chain :=
  ⟨⟨43195597352722, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43195597352722 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 4577725 (mod 8388608): B = 43200834989842 (mod 79164837199872), clock 43, endpoint 17124875462 + 31381059609 z. -/
def route417 : Chain :=
  ⟨⟨43200834989842, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43200834989842 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 4577792 (mod 8388608): B = 43201467281170 (mod 79164837199872), clock 43, endpoint 462378404774 + 847288609443 z. -/
def route418 : Chain :=
  ⟨⟨43201467281170, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43201467281170 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 4577857 (mod 8388608): B = 43202080698130 (mod 79164837199872), clock 43, endpoint 154128323360 + 282429536481 z. -/
def route419 : Chain :=
  ⟨⟨43202080698130, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43202080698130 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 4577864 (mod 8388608): B = 43202146758418 (mod 79164837199872), clock 43, endpoint 1902821717 + 3486784401 z. -/
def route420 : Chain :=
  ⟨⟨43202146758418, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43202146758418 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 4579094 (mod 8388608): B = 43213754494738 (mod 79164837199872), clock 43, endpoint 51389990318 + 94143178827 z. -/
def route421 : Chain :=
  ⟨⟨43213754494738, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43213754494738 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 4579165 (mod 8388608): B = 43214424534802 (mod 79164837199872), clock 43, endpoint 51390787133 + 94143178827 z. -/
def route422 : Chain :=
  ⟨⟨43214424534802, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43214424534802 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 4579373 (mod 8388608): B = 43216387469074 (mod 79164837199872), clock 43, endpoint 51393121463 + 94143178827 z. -/
def route423 : Chain :=
  ⟨⟨43216387469074, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43216387469074 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 4579582 (mod 8388608): B = 43218359840530 (mod 79164837199872), clock 43, endpoint 51395467016 + 94143178827 z. -/
def route424 : Chain :=
  ⟨⟨43218359840530, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43218359840530 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 4580368 (mod 8388608): B = 43225777467154 (mod 79164837199872), clock 43, endpoint 462638592812 + 847288609443 z. -/
def route425 : Chain :=
  ⟨⟨43225777467154, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43225777467154 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 4580557 (mod 8388608): B = 43227561094930 (mod 79164837199872), clock 43, endpoint 51406409189 + 94143178827 z. -/
def route426 : Chain :=
  ⟨⟨43227561094930, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43227561094930 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 4580886 (mod 8388608): B = 43230665928466 (mod 79164837199872), clock 43, endpoint 154230304412 + 282429536481 z. -/
def route427 : Chain :=
  ⟨⟨43230665928466, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43230665928466 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 4581067 (mod 8388608): B = 43232374058770 (mod 79164837199872), clock 43, endpoint 17137377596 + 31381059609 z. -/
def route428 : Chain :=
  ⟨⟨43232374058770, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43232374058770 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 4582104 (mod 8388608): B = 43242160418578 (mod 79164837199872), clock 43, endpoint 154271312309 + 282429536481 z. -/
def route429 : Chain :=
  ⟨⟨43242160418578, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43242160418578 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 4582297 (mod 8388608): B = 43243981795090 (mod 79164837199872), clock 43, endpoint 51425936759 + 94143178827 z. -/
def route430 : Chain :=
  ⟨⟨43243981795090, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43243981795090 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 4582394 (mod 8388608): B = 43244897201938 (mod 79164837199872), clock 43, endpoint 17142341789 + 31381059609 z. -/
def route431 : Chain :=
  ⟨⟨43244897201938, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43244897201938 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 4582633 (mod 8388608): B = 43247152688914 (mod 79164837199872), clock 43, endpoint 154289122805 + 282429536481 z. -/
def route432 : Chain :=
  ⟨⟨43247152688914, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43247152688914 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 4582664 (mod 8388608): B = 43247445241618 (mod 79164837199872), clock 43, endpoint 154290166514 + 282429536481 z. -/
def route433 : Chain :=
  ⟨⟨43247445241618, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43247445241618 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 4583090 (mod 8388608): B = 43251465482002 (mod 79164837199872), clock 43, endpoint 5714981822 + 10460353203 z. -/
def route434 : Chain :=
  ⟨⟨43251465482002, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43251465482002 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 4583218 (mod 8388608): B = 43252673441554 (mod 79164837199872), clock 43, endpoint 154308818711 + 282429536481 z. -/
def route435 : Chain :=
  ⟨⟨43252673441554, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43252673441554 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 4583330 (mod 8388608): B = 43253730406162 (mod 79164837199872), clock 43, endpoint 17145843284 + 31381059609 z. -/
def route436 : Chain :=
  ⟨⟨43253730406162, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43253730406162 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 4583378 (mod 8388608): B = 43254183390994 (mod 79164837199872), clock 43, endpoint 51438068543 + 94143178827 z. -/
def route437 : Chain :=
  ⟨⟨43254183390994, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43254183390994 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 4583645 (mod 8388608): B = 43256703119122 (mod 79164837199872), clock 43, endpoint 17147021672 + 31381059609 z. -/
def route438 : Chain :=
  ⟨⟨43256703119122, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43256703119122 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 4583796 (mod 8388608): B = 43258128133906 (mod 79164837199872), clock 43, endpoint 462984836831 + 847288609443 z. -/
def route439 : Chain :=
  ⟨⟨43258128133906, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43258128133906 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 4584227 (mod 8388608): B = 43262195560210 (mod 79164837199872), clock 43, endpoint 154342789949 + 282429536481 z. -/
def route440 : Chain :=
  ⟨⟨43262195560210, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43262195560210 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 4584470 (mod 8388608): B = 43264488795922 (mod 79164837199872), clock 43, endpoint 1389158741945 + 2541865828329 z. -/
def route441 : Chain :=
  ⟨⟨43264488795922, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43264488795922 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 4584495 (mod 8388608): B = 43264724725522 (mod 79164837199872), clock 43, endpoint 51450604346 + 94143178827 z. -/
def route442 : Chain :=
  ⟨⟨43264724725522, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43264724725522 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 4585469 (mod 8388608): B = 43273916542738 (mod 79164837199872), clock 43, endpoint 51461535296 + 94143178827 z. -/
def route443 : Chain :=
  ⟨⟨43273916542738, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43273916542738 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 4585663 (mod 8388608): B = 43275747356434 (mod 79164837199872), clock 43, endpoint 17154570836 + 31381059609 z. -/
def route444 : Chain :=
  ⟨⟨43275747356434, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43275747356434 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 4585713 (mod 8388608): B = 43276219215634 (mod 79164837199872), clock 43, endpoint 154392820931 + 282429536481 z. -/
def route445 : Chain :=
  ⟨⟨43276219215634, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43276219215634 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 4586160 (mod 8388608): B = 43280437636882 (mod 79164837199872), clock 43, endpoint 1389670835636 + 2541865828329 z. -/
def route446 : Chain :=
  ⟨⟨43280437636882, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43280437636882 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 4586176 (mod 8388608): B = 43280588631826 (mod 79164837199872), clock 43, endpoint 1389675683864 + 2541865828329 z. -/
def route447 : Chain :=
  ⟨⟨43280588631826, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43280588631826 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 4586242 (mod 8388608): B = 43281211485970 (mod 79164837199872), clock 43, endpoint 51470210477 + 94143178827 z. -/
def route448 : Chain :=
  ⟨⟨43281211485970, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43281211485970 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 4586456 (mod 8388608): B = 43283231043346 (mod 79164837199872), clock 43, endpoint 154417836422 + 282429536481 z. -/
def route449 : Chain :=
  ⟨⟨43283231043346, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43283231043346 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 4586653 (mod 8388608): B = 43285090168594 (mod 79164837199872), clock 43, endpoint 51474823022 + 94143178827 z. -/
def route450 : Chain :=
  ⟨⟨43285090168594, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43285090168594 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 4587395 (mod 8388608): B = 43292092559122 (mod 79164837199872), clock 43, endpoint 154449450884 + 282429536481 z. -/
def route451 : Chain :=
  ⟨⟨43292092559122, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43292092559122 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 4587709 (mod 8388608): B = 43295055834898 (mod 79164837199872), clock 43, endpoint 154460022707 + 282429536481 z. -/
def route452 : Chain :=
  ⟨⟨43295055834898, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43295055834898 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 4588219 (mod 8388608): B = 43299868798738 (mod 79164837199872), clock 43, endpoint 51492397835 + 94143178827 z. -/
def route453 : Chain :=
  ⟨⟨43299868798738, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43299868798738 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 4588404 (mod 8388608): B = 43301614677778 (mod 79164837199872), clock 43, endpoint 154483422122 + 282429536481 z. -/
def route454 : Chain :=
  ⟨⟨43301614677778, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43301614677778 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 4588413 (mod 8388608): B = 43301699612434 (mod 79164837199872), clock 43, endpoint 17164858349 + 31381059609 z. -/
def route455 : Chain :=
  ⟨⟨43301699612434, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43301699612434 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 4588935 (mod 8388608): B = 43306625822482 (mod 79164837199872), clock 43, endpoint 17166811106 + 31381059609 z. -/
def route456 : Chain :=
  ⟨⟨43306625822482, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43306625822482 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 4589311 (mod 8388608): B = 43310174203666 (mod 79164837199872), clock 43, endpoint 154513959203 + 282429536481 z. -/
def route457 : Chain :=
  ⟨⟨43310174203666, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43310174203666 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 4589389 (mod 8388608): B = 43310910304018 (mod 79164837199872), clock 43, endpoint 1907612165 + 3486784401 z. -/
def route458 : Chain :=
  ⟨⟨43310910304018, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43310910304018 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 4590482 (mod 8388608): B = 43321225146130 (mod 79164837199872), clock 43, endpoint 51517794899 + 94143178827 z. -/
def route459 : Chain :=
  ⟨⟨43321225146130, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43321225146130 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 4591060 (mod 8388608): B = 43326679838482 (mod 79164837199872), clock 43, endpoint 463718534777 + 847288609443 z. -/
def route460 : Chain :=
  ⟨⟨43326679838482, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43326679838482 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 4591071 (mod 8388608): B = 43326783647506 (mod 79164837199872), clock 43, endpoint 51524405093 + 94143178827 z. -/
def route461 : Chain :=
  ⟨⟨43326783647506, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43326783647506 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 4592060 (mod 8388608): B = 43336117022482 (mod 79164837199872), clock 43, endpoint 154606513151 + 282429536481 z. -/
def route462 : Chain :=
  ⟨⟨43336117022482, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43336117022482 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 4592372 (mod 8388608): B = 43339061423890 (mod 79164837199872), clock 43, endpoint 1391553158726 + 2541865828329 z. -/
def route463 : Chain :=
  ⟨⟨43339061423890, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43339061423890 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 4592686 (mod 8388608): B = 43342024699666 (mod 79164837199872), clock 43, endpoint 154627589459 + 282429536481 z. -/
def route464 : Chain :=
  ⟨⟨43342024699666, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43342024699666 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 4593024 (mod 8388608): B = 43345214467858 (mod 79164837199872), clock 43, endpoint 463916907956 + 847288609443 z. -/
def route465 : Chain :=
  ⟨⟨43345214467858, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43345214467858 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 4593174 (mod 8388608): B = 43346630045458 (mod 79164837199872), clock 43, endpoint 154644019553 + 282429536481 z. -/
def route466 : Chain :=
  ⟨⟨43346630045458, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43346630045458 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 4593185 (mod 8388608): B = 43346733854482 (mod 79164837199872), clock 43, endpoint 154644389903 + 282429536481 z. -/
def route467 : Chain :=
  ⟨⟨43346733854482, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43346733854482 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 4593394 (mod 8388608): B = 43348706225938 (mod 79164837199872), clock 43, endpoint 154651426562 + 282429536481 z. -/
def route468 : Chain :=
  ⟨⟨43348706225938, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43348706225938 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 4593916 (mod 8388608): B = 43353632435986 (mod 79164837199872), clock 43, endpoint 154669001375 + 282429536481 z. -/
def route469 : Chain :=
  ⟨⟨43353632435986, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43353632435986 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 4594548 (mod 8388608): B = 43359596736274 (mod 79164837199872), clock 43, endpoint 464070839078 + 847288609443 z. -/
def route470 : Chain :=
  ⟨⟨43359596736274, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43359596736274 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 4594647 (mod 8388608): B = 43360531017490 (mod 79164837199872), clock 43, endpoint 154693612847 + 282429536481 z. -/
def route471 : Chain :=
  ⟨⟨43360531017490, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43360531017490 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 4594775 (mod 8388608): B = 43361738977042 (mod 79164837199872), clock 43, endpoint 154697922380 + 282429536481 z. -/
def route472 : Chain :=
  ⟨⟨43361738977042, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43361738977042 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 4594811 (mod 8388608): B = 43362078715666 (mod 79164837199872), clock 43, endpoint 154699134437 + 282429536481 z. -/
def route473 : Chain :=
  ⟨⟨43362078715666, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43362078715666 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 4594893 (mod 8388608): B = 43362852564754 (mod 79164837199872), clock 43, endpoint 17189099471 + 31381059609 z. -/
def route474 : Chain :=
  ⟨⟨43362852564754, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43362852564754 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 4595529 (mod 8388608): B = 43368854613778 (mod 79164837199872), clock 43, endpoint 154723308221 + 282429536481 z. -/
def route475 : Chain :=
  ⟨⟨43368854613778, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43368854613778 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 4595774 (mod 8388608): B = 43371166723858 (mod 79164837199872), clock 43, endpoint 464194670807 + 847288609443 z. -/
def route476 : Chain :=
  ⟨⟨43371166723858, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43371166723858 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 4595858 (mod 8388608): B = 43371959447314 (mod 79164837199872), clock 43, endpoint 154734385070 + 282429536481 z. -/
def route477 : Chain :=
  ⟨⟨43371959447314, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43371959447314 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 4596219 (mod 8388608): B = 43375366270738 (mod 79164837199872), clock 43, endpoint 464239617887 + 847288609443 z. -/
def route478 : Chain :=
  ⟨⟨43375366270738, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43375366270738 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 4596558 (mod 8388608): B = 43378565476114 (mod 79164837199872), clock 43, endpoint 17195328092 + 31381059609 z. -/
def route479 : Chain :=
  ⟨⟨43378565476114, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43378565476114 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 4596663 (mod 8388608): B = 43379556380434 (mod 79164837199872), clock 43, endpoint 17195720888 + 31381059609 z. -/
def route480 : Chain :=
  ⟨⟨43379556380434, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43379556380434 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 4596848 (mod 8388608): B = 43381302259474 (mod 79164837199872), clock 43, endpoint 51589238870 + 94143178827 z. -/
def route481 : Chain :=
  ⟨⟨43381302259474, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43381302259474 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 4596864 (mod 8388608): B = 43381453254418 (mod 79164837199872), clock 43, endpoint 154768255301 + 282429536481 z. -/
def route482 : Chain :=
  ⟨⟨43381453254418, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43381453254418 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 4597099 (mod 8388608): B = 43383670992658 (mod 79164837199872), clock 43, endpoint 51592055780 + 94143178827 z. -/
def route483 : Chain :=
  ⟨⟨43383670992658, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43383670992658 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 4597406 (mod 8388608): B = 43386568208146 (mod 79164837199872), clock 43, endpoint 464359510433 + 847288609443 z. -/
def route484 : Chain :=
  ⟨⟨43386568208146, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43386568208146 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 4597524 (mod 8388608): B = 43387681795858 (mod 79164837199872), clock 43, endpoint 1393114286954 + 2541865828329 z. -/
def route485 : Chain :=
  ⟨⟨43387681795858, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43387681795858 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 4598025 (mod 8388608): B = 43392409825042 (mod 79164837199872), clock 43, endpoint 17200816013 + 31381059609 z. -/
def route486 : Chain :=
  ⟨⟨43392409825042, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43392409825042 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 4598288 (mod 8388608): B = 43394891804434 (mod 79164837199872), clock 43, endpoint 464448596555 + 847288609443 z. -/
def route487 : Chain :=
  ⟨⟨43394891804434, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43394891804434 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 4598360 (mod 8388608): B = 43395571281682 (mod 79164837199872), clock 43, endpoint 1393367606678 + 2541865828329 z. -/
def route488 : Chain :=
  ⟨⟨43395571281682, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43395571281682 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 4598369 (mod 8388608): B = 43395656216338 (mod 79164837199872), clock 43, endpoint 17202102887 + 31381059609 z. -/
def route489 : Chain :=
  ⟨⟨43395656216338, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43395656216338 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 4598407 (mod 8388608): B = 43396014829330 (mod 79164837199872), clock 43, endpoint 17202245042 + 31381059609 z. -/
def route490 : Chain :=
  ⟨⟨43396014829330, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43396014829330 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 4599041 (mod 8388608): B = 43401998003986 (mod 79164837199872), clock 43, endpoint 51613850342 + 94143178827 z. -/
def route491 : Chain :=
  ⟨⟨43401998003986, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43401998003986 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 4599065 (mod 8388608): B = 43402224496402 (mod 79164837199872), clock 43, endpoint 5734902188 + 10460353203 z. -/
def route492 : Chain :=
  ⟨⟨43402224496402, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43402224496402 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 4599248 (mod 8388608): B = 43403951501074 (mod 79164837199872), clock 43, endpoint 464545561043 + 847288609443 z. -/
def route493 : Chain :=
  ⟨⟨43403951501074, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43403951501074 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 4599858 (mod 8388608): B = 43409708183314 (mod 79164837199872), clock 43, endpoint 154869057965 + 282429536481 z. -/
def route494 : Chain :=
  ⟨⟨43409708183314, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43409708183314 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 4600016 (mod 8388608): B = 43411199258386 (mod 79164837199872), clock 43, endpoint 51624792515 + 94143178827 z. -/
def route495 : Chain :=
  ⟨⟨43411199258386, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43411199258386 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 4600078 (mod 8388608): B = 43411784363794 (mod 79164837199872), clock 43, endpoint 17208496109 + 31381059609 z. -/
def route496 : Chain :=
  ⟨⟨43411784363794, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43411784363794 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 4600452 (mod 8388608): B = 43415313870610 (mod 79164837199872), clock 43, endpoint 1394001512003 + 2541865828329 z. -/
def route497 : Chain :=
  ⟨⟨43415313870610, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43415313870610 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 4600855 (mod 8388608): B = 43419117055762 (mod 79164837199872), clock 43, endpoint 154902625184 + 282429536481 z. -/
def route498 : Chain :=
  ⟨⟨43419117055762, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43419117055762 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 4601060 (mod 8388608): B = 43421051678482 (mod 79164837199872), clock 43, endpoint 51636509057 + 94143178827 z. -/
def route499 : Chain :=
  ⟨⟨43421051678482, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43421051678482 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 4601202 (mod 8388608): B = 43422391758610 (mod 79164837199872), clock 43, endpoint 51638102687 + 94143178827 z. -/
def route500 : Chain :=
  ⟨⟨43422391758610, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43422391758610 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 4601566 (mod 8388608): B = 43425826893586 (mod 79164837199872), clock 43, endpoint 1394339069621 + 2541865828329 z. -/
def route501 : Chain :=
  ⟨⟨43425826893586, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43425826893586 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 4601959 (mod 8388608): B = 43429535706898 (mod 79164837199872), clock 43, endpoint 17215532768 + 31381059609 z. -/
def route502 : Chain :=
  ⟨⟨43429535706898, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43429535706898 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 4602141 (mod 8388608): B = 43431253274386 (mod 79164837199872), clock 43, endpoint 51648640841 + 94143178827 z. -/
def route503 : Chain :=
  ⟨⟨43431253274386, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43431253274386 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 4602209 (mod 8388608): B = 43431895002898 (mod 79164837199872), clock 43, endpoint 51649403987 + 94143178827 z. -/
def route504 : Chain :=
  ⟨⟨43431895002898, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43431895002898 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 4603306 (mod 8388608): B = 43442247593746 (mod 79164837199872), clock 43, endpoint 154985146004 + 282429536481 z. -/
def route505 : Chain :=
  ⟨⟨43442247593746, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43442247593746 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 4603462 (mod 8388608): B = 43443719794450 (mod 79164837199872), clock 43, endpoint 51663466082 + 94143178827 z. -/
def route506 : Chain :=
  ⟨⟨43443719794450, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43443719794450 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 4603841 (mod 8388608): B = 43447296487186 (mod 79164837199872), clock 43, endpoint 155003158502 + 282429536481 z. -/
def route507 : Chain :=
  ⟨⟨43447296487186, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43447296487186 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 4603950 (mod 8388608): B = 43448325140242 (mod 79164837199872), clock 43, endpoint 51668942780 + 94143178827 z. -/
def route508 : Chain :=
  ⟨⟨43448325140242, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43448325140242 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 4604009 (mod 8388608): B = 43448881934098 (mod 79164837199872), clock 43, endpoint 17223201641 + 31381059609 z. -/
def route509 : Chain :=
  ⟨⟨43448881934098, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43448881934098 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 4604393 (mod 8388608): B = 43452505812754 (mod 79164837199872), clock 43, endpoint 5741546051 + 10460353203 z. -/
def route510 : Chain :=
  ⟨⟨43452505812754, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43452505812754 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 4604539 (mod 8388608): B = 43453883641618 (mod 79164837199872), clock 43, endpoint 465079976768 + 847288609443 z. -/
def route511 : Chain :=
  ⟨⟨43453883641618, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43453883641618 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 4605168 (mod 8388608): B = 43459819630354 (mod 79164837199872), clock 43, endpoint 51682612079 + 94143178827 z. -/
def route512 : Chain :=
  ⟨⟨43459819630354, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43459819630354 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 4605203 (mod 8388608): B = 43460149931794 (mod 79164837199872), clock 43, endpoint 51683004875 + 94143178827 z. -/
def route513 : Chain :=
  ⟨⟨43460149931794, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43460149931794 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 4605891 (mod 8388608): B = 43466642714386 (mod 79164837199872), clock 43, endpoint 155072178362 + 282429536481 z. -/
def route514 : Chain :=
  ⟨⟨43466642714386, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43466642714386 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 4606169 (mod 8388608): B = 43469266251538 (mod 79164837199872), clock 43, endpoint 5743760672 + 10460353203 z. -/
def route515 : Chain :=
  ⟨⟨43469266251538, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43469266251538 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 4606227 (mod 8388608): B = 43469813608210 (mod 79164837199872), clock 43, endpoint 1395751417967 + 2541865828329 z. -/
def route516 : Chain :=
  ⟨⟨43469813608210, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43469813608210 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 4607154 (mod 8388608): B = 43478561877778 (mod 79164837199872), clock 43, endpoint 51704900444 + 94143178827 z. -/
def route517 : Chain :=
  ⟨⟨43478561877778, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43478561877778 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 4607210 (mod 8388608): B = 43479090360082 (mod 79164837199872), clock 43, endpoint 5745058769 + 10460353203 z. -/
def route518 : Chain :=
  ⟨⟨43479090360082, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43479090360082 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 4607327 (mod 8388608): B = 43480194510610 (mod 79164837199872), clock 43, endpoint 51706841978 + 94143178827 z. -/
def route519 : Chain :=
  ⟨⟨43480194510610, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43480194510610 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 4607523 (mod 8388608): B = 43482044198674 (mod 79164837199872), clock 43, endpoint 1396144124135 + 2541865828329 z. -/
def route520 : Chain :=
  ⟨⟨43482044198674, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43482044198674 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 4607535 (mod 8388608): B = 43482157444882 (mod 79164837199872), clock 43, endpoint 17236392104 + 31381059609 z. -/
def route521 : Chain :=
  ⟨⟨43482157444882, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43482157444882 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 4607730 (mod 8388608): B = 43483997695762 (mod 79164837199872), clock 43, endpoint 465402282680 + 847288609443 z. -/
def route522 : Chain :=
  ⟨⟨43483997695762, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43483997695762 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 4607969 (mod 8388608): B = 43486253182738 (mod 79164837199872), clock 43, endpoint 155142140933 + 282429536481 z. -/
def route523 : Chain :=
  ⟨⟨43486253182738, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43486253182738 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 4608119 (mod 8388608): B = 43487668760338 (mod 79164837199872), clock 43, endpoint 155147191166 + 282429536481 z. -/
def route524 : Chain :=
  ⟨⟨43487668760338, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43487668760338 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 4608545 (mod 8388608): B = 43491689000722 (mod 79164837199872), clock 43, endpoint 51720511277 + 94143178827 z. -/
def route525 : Chain :=
  ⟨⟨43491689000722, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43491689000722 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 4608630 (mod 8388608): B = 43492491161362 (mod 79164837199872), clock 43, endpoint 155164395629 + 282429536481 z. -/
def route526 : Chain :=
  ⟨⟨43492491161362, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43492491161362 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 4608755 (mod 8388608): B = 43493670809362 (mod 79164837199872), clock 43, endpoint 51722868053 + 94143178827 z. -/
def route527 : Chain :=
  ⟨⟨43493670809362, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43493670809362 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 4608777 (mod 8388608): B = 43493878427410 (mod 79164837199872), clock 43, endpoint 17241038318 + 31381059609 z. -/
def route528 : Chain :=
  ⟨⟨43493878427410, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43493878427410 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 4608819 (mod 8388608): B = 43494274789138 (mod 79164837199872), clock 43, endpoint 155170758923 + 282429536481 z. -/
def route529 : Chain :=
  ⟨⟨43494274789138, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43494274789138 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 4608860 (mod 8388608): B = 43494661713682 (mod 79164837199872), clock 43, endpoint 51724046441 + 94143178827 z. -/
def route530 : Chain :=
  ⟨⟨43494661713682, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43494661713682 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 4609025 (mod 8388608): B = 43496218849042 (mod 79164837199872), clock 43, endpoint 17241966065 + 31381059609 z. -/
def route531 : Chain :=
  ⟨⟨43496218849042, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43496218849042 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 4609121 (mod 8388608): B = 43497124818706 (mod 79164837199872), clock 43, endpoint 155180926730 + 282429536481 z. -/
def route532 : Chain :=
  ⟨⟨43497124818706, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43497124818706 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 4609450 (mod 8388608): B = 43500229652242 (mod 79164837199872), clock 43, endpoint 51730667858 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨43500229652242, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43500229652242 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 4609578 (mod 8388608): B = 43501437611794 (mod 79164837199872), clock 43, endpoint 5748011597 + 10460353203 z. -/
def route534 : Chain :=
  ⟨⟨43501437611794, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43501437611794 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 4609744 (mod 8388608): B = 43503004184338 (mod 79164837199872), clock 43, endpoint 155201902031 + 282429536481 z. -/
def route535 : Chain :=
  ⟨⟨43503004184338, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43503004184338 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 4609750 (mod 8388608): B = 43503060807442 (mod 79164837199872), clock 43, endpoint 465606312119 + 847288609443 z. -/
def route536 : Chain :=
  ⟨⟨43503060807442, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43503060807442 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 4609902 (mod 8388608): B = 43504495259410 (mod 79164837199872), clock 43, endpoint 51735740537 + 94143178827 z. -/
def route537 : Chain :=
  ⟨⟨43504495259410, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43504495259410 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 4610904 (mod 8388608): B = 43513951317778 (mod 79164837199872), clock 43, endpoint 155240957171 + 282429536481 z. -/
def route538 : Chain :=
  ⟨⟨43513951317778, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43513951317778 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 4610983 (mod 8388608): B = 43514696855314 (mod 79164837199872), clock 43, endpoint 51747872321 + 94143178827 z. -/
def route539 : Chain :=
  ⟨⟨43514696855314, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43514696855314 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 4611188 (mod 8388608): B = 43516631478034 (mod 79164837199872), clock 43, endpoint 465751556840 + 847288609443 z. -/
def route540 : Chain :=
  ⟨⟨43516631478034, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43516631478034 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 4611252 (mod 8388608): B = 43517235457810 (mod 79164837199872), clock 43, endpoint 155252673713 + 282429536481 z. -/
def route541 : Chain :=
  ⟨⟨43517235457810, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43517235457810 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 4611497 (mod 8388608): B = 43519547567890 (mod 79164837199872), clock 43, endpoint 5750404535 + 10460353203 z. -/
def route542 : Chain :=
  ⟨⟨43519547567890, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43519547567890 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 4611745 (mod 8388608): B = 43521887989522 (mod 79164837199872), clock 43, endpoint 465807816443 + 847288609443 z. -/
def route543 : Chain :=
  ⟨⟨43521887989522, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43521887989522 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 4613138 (mod 8388608): B = 43535033986834 (mod 79164837199872), clock 43, endpoint 465948515954 + 847288609443 z. -/
def route544 : Chain :=
  ⟨⟨43535033986834, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43535033986834 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 4613550 (mod 8388608): B = 43538922106642 (mod 79164837199872), clock 43, endpoint 155330043293 + 282429536481 z. -/
def route545 : Chain :=
  ⟨⟨43538922106642, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43538922106642 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 4613886 (mod 8388608): B = 43542093000466 (mod 79164837199872), clock 43, endpoint 1398072202346 + 2541865828329 z. -/
def route546 : Chain :=
  ⟨⟨43542093000466, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43542093000466 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 4613933 (mod 8388608): B = 43542536548114 (mod 79164837199872), clock 43, endpoint 17260326470 + 31381059609 z. -/
def route547 : Chain :=
  ⟨⟨43542536548114, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43542536548114 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 4614019 (mod 8388608): B = 43543348145938 (mod 79164837199872), clock 43, endpoint 466037501069 + 847288609443 z. -/
def route548 : Chain :=
  ⟨⟨43543348145938, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43543348145938 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 4614281 (mod 8388608): B = 43545820688146 (mod 79164837199872), clock 43, endpoint 155354654765 + 282429536481 z. -/
def route549 : Chain :=
  ⟨⟨43545820688146, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43545820688146 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 4614704 (mod 8388608): B = 43549812616978 (mod 79164837199872), clock 43, endpoint 466106689271 + 847288609443 z. -/
def route550 : Chain :=
  ⟨⟨43549812616978, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43549812616978 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 4614804 (mod 8388608): B = 43550756335378 (mod 79164837199872), clock 43, endpoint 466116789737 + 847288609443 z. -/
def route551 : Chain :=
  ⟨⟨43550756335378, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43550756335378 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 4614879 (mod 8388608): B = 43551464124178 (mod 79164837199872), clock 43, endpoint 466124365091 + 847288609443 z. -/
def route552 : Chain :=
  ⟨⟨43551464124178, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43551464124178 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 4615044 (mod 8388608): B = 43553021259538 (mod 79164837199872), clock 43, endpoint 466141030859 + 847288609443 z. -/
def route553 : Chain :=
  ⟨⟨43553021259538, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43553021259538 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 4615117 (mod 8388608): B = 43553710173970 (mod 79164837199872), clock 43, endpoint 17264755712 + 31381059609 z. -/
def route554 : Chain :=
  ⟨⟨43553710173970, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43553710173970 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 4615232 (mod 8388608): B = 43554795450130 (mod 79164837199872), clock 43, endpoint 51795557750 + 94143178827 z. -/
def route555 : Chain :=
  ⟨⟨43554795450130, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43554795450130 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 4615284 (mod 8388608): B = 43555286183698 (mod 79164837199872), clock 43, endpoint 466165271981 + 847288609443 z. -/
def route556 : Chain :=
  ⟨⟨43555286183698, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43555286183698 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 4615531 (mod 8388608): B = 43557617168146 (mod 79164837199872), clock 43, endpoint 17266304450 + 31381059609 z. -/
def route557 : Chain :=
  ⟨⟨43557617168146, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43557617168146 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 4615775 (mod 8388608): B = 43559919841042 (mod 79164837199872), clock 43, endpoint 5755739078 + 10460353203 z. -/
def route558 : Chain :=
  ⟨⟨43559919841042, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43559919841042 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 4615838 (mod 8388608): B = 43560514383634 (mod 79164837199872), clock 43, endpoint 466221228569 + 847288609443 z. -/
def route559 : Chain :=
  ⟨⟨43560514383634, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43560514383634 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 4616161 (mod 8388608): B = 43563562594066 (mod 79164837199872), clock 43, endpoint 155417951027 + 282429536481 z. -/
def route560 : Chain :=
  ⟨⟨43563562594066, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43563562594066 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 4616238 (mod 8388608): B = 43564289257234 (mod 79164837199872), clock 43, endpoint 51806847827 + 94143178827 z. -/
def route561 : Chain :=
  ⟨⟨43564289257234, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43564289257234 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 4616880 (mod 8388608): B = 43570347929362 (mod 79164837199872), clock 43, endpoint 155442158480 + 282429536481 z. -/
def route562 : Chain :=
  ⟨⟨43570347929362, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43570347929362 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 4616893 (mod 8388608): B = 43570470612754 (mod 79164837199872), clock 43, endpoint 17271399575 + 31381059609 z. -/
def route563 : Chain :=
  ⟨⟨43570470612754, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43570470612754 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 4617562 (mod 8388608): B = 43576784088850 (mod 79164837199872), clock 43, endpoint 51821706737 + 94143178827 z. -/
def route564 : Chain :=
  ⟨⟨43576784088850, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43576784088850 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 4617735 (mod 8388608): B = 43578416721682 (mod 79164837199872), clock 43, endpoint 51823648271 + 94143178827 z. -/
def route565 : Chain :=
  ⟨⟨43578416721682, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43578416721682 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 4617899 (mod 8388608): B = 43579964419858 (mod 79164837199872), clock 43, endpoint 17275162934 + 31381059609 z. -/
def route566 : Chain :=
  ⟨⟨43579964419858, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43579964419858 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 4618335 (mod 8388608): B = 43584079032082 (mod 79164837199872), clock 43, endpoint 51830381918 + 94143178827 z. -/
def route567 : Chain :=
  ⟨⟨43584079032082, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43584079032082 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 4618386 (mod 8388608): B = 43584560328466 (mod 79164837199872), clock 43, endpoint 17276984759 + 31381059609 z. -/
def route568 : Chain :=
  ⟨⟨43584560328466, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43584560328466 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 4618482 (mod 8388608): B = 43585466298130 (mod 79164837199872), clock 43, endpoint 155496094976 + 282429536481 z. -/
def route569 : Chain :=
  ⟨⟨43585466298130, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43585466298130 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 4618735 (mod 8388608): B = 43587853905682 (mod 79164837199872), clock 43, endpoint 5759430113 + 10460353203 z. -/
def route570 : Chain :=
  ⟨⟨43587853905682, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43587853905682 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 4618800 (mod 8388608): B = 43588467322642 (mod 79164837199872), clock 43, endpoint 466520404412 + 847288609443 z. -/
def route571 : Chain :=
  ⟨⟨43588467322642, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43588467322642 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 4619131 (mod 8388608): B = 43591591030546 (mod 79164837199872), clock 43, endpoint 155517945653 + 282429536481 z. -/
def route572 : Chain :=
  ⟨⟨43591591030546, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43591591030546 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 4619538 (mod 8388608): B = 43595431964434 (mod 79164837199872), clock 43, endpoint 17281294292 + 31381059609 z. -/
def route573 : Chain :=
  ⟨⟨43595431964434, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43595431964434 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 4619581 (mod 8388608): B = 43595837763346 (mod 79164837199872), clock 43, endpoint 51844365452 + 94143178827 z. -/
def route574 : Chain :=
  ⟨⟨43595837763346, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43595837763346 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 4620624 (mod 8388608): B = 43605680746258 (mod 79164837199872), clock 43, endpoint 51856070771 + 94143178827 z. -/
def route575 : Chain :=
  ⟨⟨43605680746258, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43605680746258 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 4620990 (mod 8388608): B = 43609134755602 (mod 79164837199872), clock 43, endpoint 155580534884 + 282429536481 z. -/
def route576 : Chain :=
  ⟨⟨43609134755602, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43609134755602 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 4621042 (mod 8388608): B = 43609625489170 (mod 79164837199872), clock 43, endpoint 51860761877 + 94143178827 z. -/
def route577 : Chain :=
  ⟨⟨43609625489170, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43609625489170 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 4621065 (mod 8388608): B = 43609842544402 (mod 79164837199872), clock 43, endpoint 5762335556 + 10460353203 z. -/
def route578 : Chain :=
  ⟨⟨43609842544402, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43609842544402 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 4621458 (mod 8388608): B = 43613551357714 (mod 79164837199872), clock 43, endpoint 4201099873517 + 7625597484987 z. -/
def route579 : Chain :=
  ⟨⟨43613551357714, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43613551357714 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 4621892 (mod 8388608): B = 43617647095570 (mod 79164837199872), clock 43, endpoint 1400498132582 + 2541865828329 z. -/
def route580 : Chain :=
  ⟨⟨43617647095570, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43617647095570 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 4622766 (mod 8388608): B = 43625895194386 (mod 79164837199872), clock 43, endpoint 155640329651 + 282429536481 z. -/
def route581 : Chain :=
  ⟨⟨43625895194386, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43625895194386 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 4622867 (mod 8388608): B = 43626848349970 (mod 79164837199872), clock 43, endpoint 1400793571253 + 2541865828329 z. -/
def route582 : Chain :=
  ⟨⟨43626848349970, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43626848349970 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 4623059 (mod 8388608): B = 43628660289298 (mod 79164837199872), clock 43, endpoint 466950583316 + 847288609443 z. -/
def route583 : Chain :=
  ⟨⟨43628660289298, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43628660289298 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 4623390 (mod 8388608): B = 43631783997202 (mod 79164837199872), clock 43, endpoint 155661338621 + 282429536481 z. -/
def route584 : Chain :=
  ⟨⟨43631783997202, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43631783997202 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 4623436 (mod 8388608): B = 43632218107666 (mod 79164837199872), clock 43, endpoint 155662887359 + 282429536481 z. -/
def route585 : Chain :=
  ⟨⟨43632218107666, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43632218107666 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 4623625 (mod 8388608): B = 43634001735442 (mod 79164837199872), clock 43, endpoint 51889750220 + 94143178827 z. -/
def route586 : Chain :=
  ⟨⟨43634001735442, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43634001735442 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 4623711 (mod 8388608): B = 43634813333266 (mod 79164837199872), clock 43, endpoint 17296905125 + 31381059609 z. -/
def route587 : Chain :=
  ⟨⟨43634813333266, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43634813333266 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 4623794 (mod 8388608): B = 43635596619538 (mod 79164837199872), clock 43, endpoint 51891646862 + 94143178827 z. -/
def route588 : Chain :=
  ⟨⟨43635596619538, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43635596619538 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 4624679 (mod 8388608): B = 43643948527378 (mod 79164837199872), clock 43, endpoint 155704736963 + 282429536481 z. -/
def route589 : Chain :=
  ⟨⟨43643948527378, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43643948527378 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 4624713 (mod 8388608): B = 43644269391634 (mod 79164837199872), clock 43, endpoint 155705881682 + 282429536481 z. -/
def route590 : Chain :=
  ⟨⟨43644269391634, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43644269391634 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 4624736 (mod 8388608): B = 43644486446866 (mod 79164837199872), clock 43, endpoint 155706656051 + 282429536481 z. -/
def route591 : Chain :=
  ⟨⟨43644486446866, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43644486446866 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 4624759 (mod 8388608): B = 43644703502098 (mod 79164837199872), clock 43, endpoint 155707430420 + 282429536481 z. -/
def route592 : Chain :=
  ⟨⟨43644703502098, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43644703502098 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 4625257 (mod 8388608): B = 43649403219730 (mod 79164837199872), clock 43, endpoint 17302688579 + 31381059609 z. -/
def route593 : Chain :=
  ⟨⟨43649403219730, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43649403219730 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 4625443 (mod 8388608): B = 43651158535954 (mod 79164837199872), clock 43, endpoint 1401574135367 + 2541865828329 z. -/
def route594 : Chain :=
  ⟨⟨43651158535954, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43651158535954 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 4625487 (mod 8388608): B = 43651573772050 (mod 79164837199872), clock 43, endpoint 17303548988 + 31381059609 z. -/
def route595 : Chain :=
  ⟨⟨43651573772050, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43651573772050 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 4625618 (mod 8388608): B = 43652810043154 (mod 79164837199872), clock 43, endpoint 155736351425 + 282429536481 z. -/
def route596 : Chain :=
  ⟨⟨43652810043154, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43652810043154 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 4625952 (mod 8388608): B = 43655962062610 (mod 79164837199872), clock 43, endpoint 51915865538 + 94143178827 z. -/
def route597 : Chain :=
  ⟨⟨43655962062610, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43655962062610 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 4626114 (mod 8388608): B = 43657490886418 (mod 79164837199872), clock 43, endpoint 17305894541 + 31381059609 z. -/
def route598 : Chain :=
  ⟨⟨43657490886418, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43657490886418 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 4626754 (mod 8388608): B = 43663530684178 (mod 79164837199872), clock 43, endpoint 51924866177 + 94143178827 z. -/
def route599 : Chain :=
  ⟨⟨43663530684178, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43663530684178 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 4626906 (mod 8388608): B = 43664965136146 (mod 79164837199872), clock 43, endpoint 155779716098 + 282429536481 z. -/
def route600 : Chain :=
  ⟨⟨43664965136146, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43664965136146 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 4627018 (mod 8388608): B = 43666022100754 (mod 79164837199872), clock 43, endpoint 17309276327 + 31381059609 z. -/
def route601 : Chain :=
  ⟨⟨43666022100754, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43666022100754 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 4627151 (mod 8388608): B = 43667277246226 (mod 79164837199872), clock 43, endpoint 155787964814 + 282429536481 z. -/
def route602 : Chain :=
  ⟨⟨43667277246226, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43667277246226 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 4627239 (mod 8388608): B = 43668107718418 (mod 79164837199872), clock 43, endpoint 51930309206 + 94143178827 z. -/
def route603 : Chain :=
  ⟨⟨43668107718418, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43668107718418 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 4627286 (mod 8388608): B = 43668551266066 (mod 79164837199872), clock 43, endpoint 467377530068 + 847288609443 z. -/
def route604 : Chain :=
  ⟨⟨43668551266066, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43668551266066 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 4627505 (mod 8388608): B = 43670618009362 (mod 79164837199872), clock 43, endpoint 17311098152 + 31381059609 z. -/
def route605 : Chain :=
  ⟨⟨43670618009362, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43670618009362 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 4627900 (mod 8388608): B = 43674345697042 (mod 79164837199872), clock 43, endpoint 51937727438 + 94143178827 z. -/
def route606 : Chain :=
  ⟨⟨43674345697042, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43674345697042 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 4628046 (mod 8388608): B = 43675723525906 (mod 79164837199872), clock 43, endpoint 51939365960 + 94143178827 z. -/
def route607 : Chain :=
  ⟨⟨43675723525906, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43675723525906 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 4628100 (mod 8388608): B = 43676233133842 (mod 79164837199872), clock 43, endpoint 1402379243615 + 2541865828329 z. -/
def route608 : Chain :=
  ⟨⟨43676233133842, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43676233133842 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 4628350 (mod 8388608): B = 43678592429842 (mod 79164837199872), clock 43, endpoint 467484999041 + 847288609443 z. -/
def route609 : Chain :=
  ⟨⟨43678592429842, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43678592429842 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 4628734 (mod 8388608): B = 43682216308498 (mod 79164837199872), clock 43, endpoint 467523784838 + 847288609443 z. -/
def route610 : Chain :=
  ⟨⟨43682216308498, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43682216308498 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 4628924 (mod 8388608): B = 43684009373458 (mod 79164837199872), clock 43, endpoint 1402628927168 + 2541865828329 z. -/
def route611 : Chain :=
  ⟨⟨43684009373458, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43684009373458 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 4629724 (mod 8388608): B = 43691559120658 (mod 79164837199872), clock 43, endpoint 467623779461 + 847288609443 z. -/
def route612 : Chain :=
  ⟨⟨43691559120658, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43691559120658 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 4629876 (mod 8388608): B = 43692993572626 (mod 79164837199872), clock 43, endpoint 155879710724 + 282429536481 z. -/
def route613 : Chain :=
  ⟨⟨43692993572626, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43692993572626 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 4631150 (mod 8388608): B = 43705016545042 (mod 79164837199872), clock 43, endpoint 467767812125 + 847288609443 z. -/
def route614 : Chain :=
  ⟨⟨43705016545042, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43705016545042 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 4631449 (mod 8388608): B = 43707838263058 (mod 79164837199872), clock 43, endpoint 467798012525 + 847288609443 z. -/
def route615 : Chain :=
  ⟨⟨43707838263058, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43707838263058 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 4631483 (mod 8388608): B = 43708159127314 (mod 79164837199872), clock 43, endpoint 467801446682 + 847288609443 z. -/
def route616 : Chain :=
  ⟨⟨43708159127314, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43708159127314 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 4631582 (mod 8388608): B = 43709093408530 (mod 79164837199872), clock 43, endpoint 155937148715 + 282429536481 z. -/
def route617 : Chain :=
  ⟨⟨43709093408530, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43709093408530 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 4631625 (mod 8388608): B = 43709499207442 (mod 79164837199872), clock 43, endpoint 51979532150 + 94143178827 z. -/
def route618 : Chain :=
  ⟨⟨43709499207442, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43709499207442 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 4631649 (mod 8388608): B = 43709725699858 (mod 79164837199872), clock 43, endpoint 17326600499 + 31381059609 z. -/
def route619 : Chain :=
  ⟨⟨43709725699858, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43709725699858 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 4631676 (mod 8388608): B = 43709980503826 (mod 79164837199872), clock 43, endpoint 467820940583 + 847288609443 z. -/
def route620 : Chain :=
  ⟨⟨43709980503826, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43709980503826 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 4632136 (mod 8388608): B = 43714321608466 (mod 79164837199872), clock 43, endpoint 17328422324 + 31381059609 z. -/
def route621 : Chain :=
  ⟨⟨43714321608466, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43714321608466 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 4632599 (mod 8388608): B = 43718691024658 (mod 79164837199872), clock 43, endpoint 51990463100 + 94143178827 z. -/
def route622 : Chain :=
  ⟨⟨43718691024658, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43718691024658 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 4632999 (mod 8388608): B = 43722465898258 (mod 79164837199872), clock 43, endpoint 155984856590 + 282429536481 z. -/
def route623 : Chain :=
  ⟨⟨43722465898258, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43722465898258 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 4633215 (mod 8388608): B = 43724504330002 (mod 79164837199872), clock 43, endpoint 17332458770 + 31381059609 z. -/
def route624 : Chain :=
  ⟨⟨43724504330002, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43724504330002 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 4633647 (mod 8388608): B = 43728581193490 (mod 79164837199872), clock 43, endpoint 52002224534 + 94143178827 z. -/
def route625 : Chain :=
  ⟨⟨43728581193490, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43728581193490 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 4633992 (mod 8388608): B = 43731837021970 (mod 79164837199872), clock 43, endpoint 52006096379 + 94143178827 z. -/
def route626 : Chain :=
  ⟨⟨43731837021970, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43731837021970 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 4634305 (mod 8388608): B = 43734790860562 (mod 79164837199872), clock 43, endpoint 52009609097 + 94143178827 z. -/
def route627 : Chain :=
  ⟨⟨43734790860562, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43734790860562 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 4634721 (mod 8388608): B = 43738716729106 (mod 79164837199872), clock 43, endpoint 4213156498337 + 7625597484987 z. -/
def route628 : Chain :=
  ⟨⟨43738716729106, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43738716729106 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 4635559 (mod 8388608): B = 43746625089298 (mod 79164837199872), clock 43, endpoint 52023682415 + 94143178827 z. -/
def route629 : Chain :=
  ⟨⟨43746625089298, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43746625089298 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 4635620 (mod 8388608): B = 43747200757522 (mod 79164837199872), clock 43, endpoint 156073101005 + 282429536481 z. -/
def route630 : Chain :=
  ⟨⟨43747200757522, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43747200757522 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 4635835 (mod 8388608): B = 43749229752082 (mod 79164837199872), clock 43, endpoint 468241019021 + 847288609443 z. -/
def route631 : Chain :=
  ⟨⟨43749229752082, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43749229752082 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 4635838 (mod 8388608): B = 43749258063634 (mod 79164837199872), clock 43, endpoint 52026813560 + 94143178827 z. -/
def route632 : Chain :=
  ⟨⟨43749258063634, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43749258063634 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 4635978 (mod 8388608): B = 43750579269394 (mod 79164837199872), clock 43, endpoint 52028384744 + 94143178827 z. -/
def route633 : Chain :=
  ⟨⟨43750579269394, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43750579269394 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 4636560 (mod 8388608): B = 43756071710482 (mod 79164837199872), clock 43, endpoint 156104749136 + 282429536481 z. -/
def route634 : Chain :=
  ⟨⟨43756071710482, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43756071710482 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 4636568 (mod 8388608): B = 43756147207954 (mod 79164837199872), clock 43, endpoint 52035006161 + 94143178827 z. -/
def route635 : Chain :=
  ⟨⟨43756147207954, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43756147207954 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 4636722 (mod 8388608): B = 43757600534290 (mod 79164837199872), clock 43, endpoint 1404991830494 + 2541865828329 z. -/
def route636 : Chain :=
  ⟨⟨43757600534290, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43757600534290 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 4636952 (mod 8388608): B = 43759771086610 (mod 79164837199872), clock 43, endpoint 52039315694 + 94143178827 z. -/
def route637 : Chain :=
  ⟨⟨43759771086610, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43759771086610 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 4636974 (mod 8388608): B = 43759978704658 (mod 79164837199872), clock 43, endpoint 17346520865 + 31381059609 z. -/
def route638 : Chain :=
  ⟨⟨43759978704658, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43759978704658 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 4636978 (mod 8388608): B = 43760016453394 (mod 79164837199872), clock 43, endpoint 4215208206242 + 7625597484987 z. -/
def route639 : Chain :=
  ⟨⟨43760016453394, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43760016453394 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 4637057 (mod 8388608): B = 43760761990930 (mod 79164837199872), clock 43, endpoint 52040494082 + 94143178827 z. -/
def route640 : Chain :=
  ⟨⟨43760761990930, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43760761990930 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 4637162 (mod 8388608): B = 43761752895250 (mod 79164837199872), clock 43, endpoint 52041672470 + 94143178827 z. -/
def route641 : Chain :=
  ⟨⟨43761752895250, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43761752895250 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 4637950 (mod 8388608): B = 43769189396242 (mod 79164837199872), clock 43, endpoint 468454643903 + 847288609443 z. -/
def route642 : Chain :=
  ⟨⟨43769189396242, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43769189396242 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 4638047 (mod 8388608): B = 43770104803090 (mod 79164837199872), clock 43, endpoint 156154813787 + 282429536481 z. -/
def route643 : Chain :=
  ⟨⟨43770104803090, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43770104803090 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 4638626 (mod 8388608): B = 43775568932626 (mod 79164837199872), clock 43, endpoint 52058102564 + 94143178827 z. -/
def route644 : Chain :=
  ⟨⟨43775568932626, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43775568932626 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 4638825 (mod 8388608): B = 43777446932242 (mod 79164837199872), clock 43, endpoint 5784481766 + 10460353203 z. -/
def route645 : Chain :=
  ⟨⟨43777446932242, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43777446932242 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 4639172 (mod 8388608): B = 43780721635090 (mod 79164837199872), clock 43, endpoint 468578071613 + 847288609443 z. -/
def route646 : Chain :=
  ⟨⟨43780721635090, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43780721635090 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 4640109 (mod 8388608): B = 43789564276498 (mod 79164837199872), clock 43, endpoint 17358248630 + 31381059609 z. -/
def route647 : Chain :=
  ⟨⟨43789564276498, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43789564276498 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 4640963 (mod 8388608): B = 43797623631634 (mod 79164837199872), clock 43, endpoint 468758970983 + 847288609443 z. -/
def route648 : Chain :=
  ⟨⟨43797623631634, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43797623631634 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 4641110 (mod 8388608): B = 43799010897682 (mod 79164837199872), clock 43, endpoint 468773818670 + 847288609443 z. -/
def route649 : Chain :=
  ⟨⟨43799010897682, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43799010897682 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 4641155 (mod 8388608): B = 43799435570962 (mod 79164837199872), clock 43, endpoint 156259454627 + 282429536481 z. -/
def route650 : Chain :=
  ⟨⟨43799435570962, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43799435570962 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 4641478 (mod 8388608): B = 43802483781394 (mod 79164837199872), clock 43, endpoint 52090109822 + 94143178827 z. -/
def route651 : Chain :=
  ⟨⟨43802483781394, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43802483781394 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 4641542 (mod 8388608): B = 43803087761170 (mod 79164837199872), clock 43, endpoint 156272484230 + 282429536481 z. -/
def route652 : Chain :=
  ⟨⟨43803087761170, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43803087761170 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 4641648 (mod 8388608): B = 43804088102674 (mod 79164837199872), clock 43, endpoint 468828159185 + 847288609443 z. -/
def route653 : Chain :=
  ⟨⟨43804088102674, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43804088102674 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 4642057 (mod 8388608): B = 43807947910930 (mod 79164837199872), clock 43, endpoint 17365535930 + 31381059609 z. -/
def route654 : Chain :=
  ⟨⟨43807947910930, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43807947910930 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 4642138 (mod 8388608): B = 43808712322834 (mod 79164837199872), clock 43, endpoint 52097516831 + 94143178827 z. -/
def route655 : Chain :=
  ⟨⟨43808712322834, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43808712322834 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 4642258 (mod 8388608): B = 43809844784914 (mod 79164837199872), clock 43, endpoint 156296590679 + 282429536481 z. -/
def route656 : Chain :=
  ⟨⟨43809844784914, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43809844784914 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 4642301 (mod 8388608): B = 43810250583826 (mod 79164837199872), clock 43, endpoint 5788816238 + 10460353203 z. -/
def route657 : Chain :=
  ⟨⟨43810250583826, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43810250583826 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 4642363 (mod 8388608): B = 43810835689234 (mod 79164837199872), clock 43, endpoint 156300125843 + 282429536481 z. -/
def route658 : Chain :=
  ⟨⟨43810835689234, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43810835689234 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 4642503 (mod 8388608): B = 43812156894994 (mod 79164837199872), clock 43, endpoint 156304839395 + 282429536481 z. -/
def route659 : Chain :=
  ⟨⟨43812156894994, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43812156894994 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 4642804 (mod 8388608): B = 43814997487378 (mod 79164837199872), clock 43, endpoint 468944920586 + 847288609443 z. -/
def route660 : Chain :=
  ⟨⟨43814997487378, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43814997487378 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 4643044 (mod 8388608): B = 43817262411538 (mod 79164837199872), clock 43, endpoint 52107684635 + 94143178827 z. -/
def route661 : Chain :=
  ⟨⟨43817262411538, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43817262411538 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 4643095 (mod 8388608): B = 43817743707922 (mod 79164837199872), clock 43, endpoint 156324770984 + 282429536481 z. -/
def route662 : Chain :=
  ⟨⟨43817743707922, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43817743707922 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 4643579 (mod 8388608): B = 43822311304978 (mod 79164837199872), clock 43, endpoint 469023199208 + 847288609443 z. -/
def route663 : Chain :=
  ⟨⟨43822311304978, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43822311304978 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 4644110 (mod 8388608): B = 43827322449682 (mod 79164837199872), clock 43, endpoint 17373216026 + 31381059609 z. -/
def route664 : Chain :=
  ⟨⟨43827322449682, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43827322449682 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 4644398 (mod 8388608): B = 43830040358674 (mod 79164837199872), clock 43, endpoint 469105922036 + 847288609443 z. -/
def route665 : Chain :=
  ⟨⟨43830040358674, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43830040358674 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 4644737 (mod 8388608): B = 43833239564050 (mod 79164837199872), clock 43, endpoint 17375561579 + 31381059609 z. -/
def route666 : Chain :=
  ⟨⟨43833239564050, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43833239564050 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 4644861 (mod 8388608): B = 43834409774866 (mod 79164837199872), clock 43, endpoint 52128076358 + 94143178827 z. -/
def route667 : Chain :=
  ⟨⟨43834409774866, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43834409774866 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 4645017 (mod 8388608): B = 43835881975570 (mod 79164837199872), clock 43, endpoint 17376609035 + 31381059609 z. -/
def route668 : Chain :=
  ⟨⟨43835881975570, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43835881975570 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 4645182 (mod 8388608): B = 43837439110930 (mod 79164837199872), clock 43, endpoint 156395036567 + 282429536481 z. -/
def route669 : Chain :=
  ⟨⟨43837439110930, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43837439110930 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 4645252 (mod 8388608): B = 43838099713810 (mod 79164837199872), clock 43, endpoint 156397393343 + 282429536481 z. -/
def route670 : Chain :=
  ⟨⟨43838099713810, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43838099713810 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 4645307 (mod 8388608): B = 43838618758930 (mod 79164837199872), clock 43, endpoint 52133081699 + 94143178827 z. -/
def route671 : Chain :=
  ⟨⟨43838618758930, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43838618758930 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 4645410 (mod 8388608): B = 43839590788882 (mod 79164837199872), clock 43, endpoint 52134237641 + 94143178827 z. -/
def route672 : Chain :=
  ⟨⟨43839590788882, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43839590788882 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 4645504 (mod 8388608): B = 43840477884178 (mod 79164837199872), clock 43, endpoint 17378430860 + 31381059609 z. -/
def route673 : Chain :=
  ⟨⟨43840477884178, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43840477884178 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 4645598 (mod 8388608): B = 43841364979474 (mod 79164837199872), clock 43, endpoint 469227127643 + 847288609443 z. -/
def route674 : Chain :=
  ⟨⟨43841364979474, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43841364979474 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 4645611 (mod 8388608): B = 43841487662866 (mod 79164837199872), clock 43, endpoint 156409480235 + 282429536481 z. -/
def route675 : Chain :=
  ⟨⟨43841487662866, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43841487662866 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 4645899 (mod 8388608): B = 43844205571858 (mod 79164837199872), clock 43, endpoint 52139725562 + 94143178827 z. -/
def route676 : Chain :=
  ⟨⟨43844205571858, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43844205571858 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 4645991 (mod 8388608): B = 43845073792786 (mod 79164837199872), clock 43, endpoint 17380252685 + 31381059609 z. -/
def route677 : Chain :=
  ⟨⟨43845073792786, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43845073792786 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 4646331 (mod 8388608): B = 43848282435346 (mod 79164837199872), clock 43, endpoint 156433721357 + 282429536481 z. -/
def route678 : Chain :=
  ⟨⟨43848282435346, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43848282435346 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 4646342 (mod 8388608): B = 43848386244370 (mod 79164837199872), clock 43, endpoint 156434091707 + 282429536481 z. -/
def route679 : Chain :=
  ⟨⟨43848386244370, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43848386244370 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 4646418 (mod 8388608): B = 43849103470354 (mod 79164837199872), clock 43, endpoint 469309951478 + 847288609443 z. -/
def route680 : Chain :=
  ⟨⟨43849103470354, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43849103470354 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 4646478 (mod 8388608): B = 43849669701394 (mod 79164837199872), clock 43, endpoint 17382074510 + 31381059609 z. -/
def route681 : Chain :=
  ⟨⟨43849669701394, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43849669701394 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 4647376 (mod 8388608): B = 43858144292626 (mod 79164837199872), clock 43, endpoint 156468904652 + 282429536481 z. -/
def route682 : Chain :=
  ⟨⟨43858144292626, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43858144292626 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 4647863 (mod 8388608): B = 43862740201234 (mod 79164837199872), clock 43, endpoint 156485301077 + 282429536481 z. -/
def route683 : Chain :=
  ⟨⟨43862740201234, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43862740201234 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 4648265 (mod 8388608): B = 43866533949202 (mod 79164837199872), clock 43, endpoint 52166278568 + 94143178827 z. -/
def route684 : Chain :=
  ⟨⟨43866533949202, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43866533949202 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 4648299 (mod 8388608): B = 43866854813458 (mod 79164837199872), clock 43, endpoint 469499941271 + 847288609443 z. -/
def route685 : Chain :=
  ⟨⟨43866854813458, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43866854813458 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 4648494 (mod 8388608): B = 43868695064338 (mod 79164837199872), clock 43, endpoint 469519637177 + 847288609443 z. -/
def route686 : Chain :=
  ⟨⟨43868695064338, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43868695064338 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 4648617 (mod 8388608): B = 43869855837970 (mod 79164837199872), clock 43, endpoint 156510686918 + 282429536481 z. -/
def route687 : Chain :=
  ⟨⟨43869855837970, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43869855837970 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 4648813 (mod 8388608): B = 43871705526034 (mod 79164837199872), clock 43, endpoint 5796936515 + 10460353203 z. -/
def route688 : Chain :=
  ⟨⟨43871705526034, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43871705526034 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 4649168 (mod 8388608): B = 43875055726354 (mod 79164837199872), clock 43, endpoint 469587714329 + 847288609443 z. -/
def route689 : Chain :=
  ⟨⟨43875055726354, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43875055726354 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 4649376 (mod 8388608): B = 43877018660626 (mod 79164837199872), clock 43, endpoint 469608723299 + 847288609443 z. -/
def route690 : Chain :=
  ⟨⟨43877018660626, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43877018660626 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 4649383 (mod 8388608): B = 43877084720914 (mod 79164837199872), clock 43, endpoint 156536476778 + 282429536481 z. -/
def route691 : Chain :=
  ⟨⟨43877084720914, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43877084720914 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 4649916 (mod 8388608): B = 43882114739986 (mod 79164837199872), clock 43, endpoint 156554421941 + 282429536481 z. -/
def route692 : Chain :=
  ⟨⟨43882114739986, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43882114739986 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 4650423 (mod 8388608): B = 43886899392274 (mod 79164837199872), clock 43, endpoint 52190497244 + 94143178827 z. -/
def route693 : Chain :=
  ⟨⟨43886899392274, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43886899392274 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 4650450 (mod 8388608): B = 43887154196242 (mod 79164837199872), clock 43, endpoint 156572400773 + 282429536481 z. -/
def route694 : Chain :=
  ⟨⟨43887154196242, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43887154196242 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 4650599 (mod 8388608): B = 43888560336658 (mod 79164837199872), clock 43, endpoint 17397490817 + 31381059609 z. -/
def route695 : Chain :=
  ⟨⟨43888560336658, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43888560336658 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 4650607 (mod 8388608): B = 43888635834130 (mod 79164837199872), clock 43, endpoint 5799173582 + 10460353203 z. -/
def route696 : Chain :=
  ⟨⟨43888635834130, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43888635834130 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 4650624 (mod 8388608): B = 43888796266258 (mod 79164837199872), clock 43, endpoint 156578259044 + 282429536481 z. -/
def route697 : Chain :=
  ⟨⟨43888796266258, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43888796266258 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 4650875 (mod 8388608): B = 43891164999442 (mod 79164837199872), clock 43, endpoint 52195569923 + 94143178827 z. -/
def route698 : Chain :=
  ⟨⟨43891164999442, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43891164999442 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 4651070 (mod 8388608): B = 43893005250322 (mod 79164837199872), clock 43, endpoint 469779825215 + 847288609443 z. -/
def route699 : Chain :=
  ⟨⟨43893005250322, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43893005250322 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 4651143 (mod 8388608): B = 43893694164754 (mod 79164837199872), clock 43, endpoint 5799841958 + 10460353203 z. -/
def route700 : Chain :=
  ⟨⟨43893694164754, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43893694164754 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 4651504 (mod 8388608): B = 43897100988178 (mod 79164837199872), clock 43, endpoint 52202629028 + 94143178827 z. -/
def route701 : Chain :=
  ⟨⟨43897100988178, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43897100988178 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 4651708 (mod 8388608): B = 43899026173714 (mod 79164837199872), clock 43, endpoint 4228598395766 + 7625597484987 z. -/
def route702 : Chain :=
  ⟨⟨43899026173714, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43899026173714 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 4651886 (mod 8388608): B = 43900705992466 (mod 79164837199872), clock 43, endpoint 52206916115 + 94143178827 z. -/
def route703 : Chain :=
  ⟨⟨43900705992466, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43900705992466 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 4652337 (mod 8388608): B = 43904962162450 (mod 79164837199872), clock 43, endpoint 17403992525 + 31381059609 z. -/
def route704 : Chain :=
  ⟨⟨43904962162450, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43904962162450 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 4653026 (mod 8388608): B = 43911464382226 (mod 79164837199872), clock 43, endpoint 156659130119 + 282429536481 z. -/
def route705 : Chain :=
  ⟨⟨43911464382226, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43911464382226 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 4653660 (mod 8388608): B = 43917447556882 (mod 79164837199872), clock 43, endpoint 52226825258 + 94143178827 z. -/
def route706 : Chain :=
  ⟨⟨43917447556882, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43917447556882 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 4655280 (mod 8388608): B = 43932735794962 (mod 79164837199872), clock 43, endpoint 1410615164666 + 2541865828329 z. -/
def route707 : Chain :=
  ⟨⟨43932735794962, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43932735794962 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 4655491 (mod 8388608): B = 43934727040786 (mod 79164837199872), clock 43, endpoint 470226366875 + 847288609443 z. -/
def route708 : Chain :=
  ⟨⟨43934727040786, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43934727040786 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 4655530 (mod 8388608): B = 43935095090962 (mod 79164837199872), clock 43, endpoint 17415937262 + 31381059609 z. -/
def route709 : Chain :=
  ⟨⟨43935095090962, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43935095090962 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 4655763 (mod 8388608): B = 43937293954834 (mod 79164837199872), clock 43, endpoint 470253840146 + 847288609443 z. -/
def route710 : Chain :=
  ⟨⟨43937293954834, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43937293954834 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 4655800 (mod 8388608): B = 43937643130642 (mod 79164837199872), clock 43, endpoint 156752525774 + 282429536481 z. -/
def route711 : Chain :=
  ⟨⟨43937643130642, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43937643130642 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 4655842 (mod 8388608): B = 43938039492370 (mod 79164837199872), clock 43, endpoint 17417104427 + 31381059609 z. -/
def route712 : Chain :=
  ⟨⟨43938039492370, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43938039492370 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 4656098 (mod 8388608): B = 43940455411474 (mod 79164837199872), clock 43, endpoint 52254186302 + 94143178827 z. -/
def route713 : Chain :=
  ⟨⟨43940455411474, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43940455411474 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 4656122 (mod 8388608): B = 43940681903890 (mod 79164837199872), clock 43, endpoint 17418151883 + 31381059609 z. -/
def route714 : Chain :=
  ⟨⟨43940681903890, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43940681903890 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 4656682 (mod 8388608): B = 43945966726930 (mod 79164837199872), clock 43, endpoint 17420246795 + 31381059609 z. -/
def route715 : Chain :=
  ⟨⟨43945966726930, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43945966726930 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 4656925 (mod 8388608): B = 43948259962642 (mod 79164837199872), clock 43, endpoint 156790402526 + 282429536481 z. -/
def route716 : Chain :=
  ⟨⟨43948259962642, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43948259962642 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 4656980 (mod 8388608): B = 43948779007762 (mod 79164837199872), clock 43, endpoint 470376762833 + 847288609443 z. -/
def route717 : Chain :=
  ⟨⟨43948779007762, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43948779007762 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 4657107 (mod 8388608): B = 43949977530130 (mod 79164837199872), clock 43, endpoint 52265510048 + 94143178827 z. -/
def route718 : Chain :=
  ⟨⟨43949977530130, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43949977530130 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 4657366 (mod 8388608): B = 43952421760786 (mod 79164837199872), clock 43, endpoint 156805250213 + 282429536481 z. -/
def route719 : Chain :=
  ⟨⟨43952421760786, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43952421760786 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 4657618 (mod 8388608): B = 43954799931154 (mod 79164837199872), clock 43, endpoint 17423748290 + 31381059609 z. -/
def route720 : Chain :=
  ⟨⟨43954799931154, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43954799931154 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 4657885 (mod 8388608): B = 43957319659282 (mod 79164837199872), clock 43, endpoint 52274241344 + 94143178827 z. -/
def route721 : Chain :=
  ⟨⟨43957319659282, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43957319659282 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 4658189 (mod 8388608): B = 43960188563218 (mod 79164837199872), clock 43, endpoint 5808628118 + 10460353203 z. -/
def route722 : Chain :=
  ⟨⟨43960188563218, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43960188563218 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 4658288 (mod 8388608): B = 43961122844434 (mod 79164837199872), clock 43, endpoint 470508876947 + 847288609443 z. -/
def route723 : Chain :=
  ⟨⟨43961122844434, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43961122844434 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 4659199 (mod 8388608): B = 43969720119058 (mod 79164837199872), clock 43, endpoint 156866964068 + 282429536481 z. -/
def route724 : Chain :=
  ⟨⟨43969720119058, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43969720119058 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 4659332 (mod 8388608): B = 43970975264530 (mod 79164837199872), clock 43, endpoint 470614325825 + 847288609443 z. -/
def route725 : Chain :=
  ⟨⟨43970975264530, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43970975264530 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 4659425 (mod 8388608): B = 43971852922642 (mod 79164837199872), clock 43, endpoint 470623719260 + 847288609443 z. -/
def route726 : Chain :=
  ⟨⟨43971852922642, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43971852922642 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 4659490 (mod 8388608): B = 43972466339602 (mod 79164837199872), clock 43, endpoint 1411890853700 + 2541865828329 z. -/
def route727 : Chain :=
  ⟨⟨43972466339602, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43972466339602 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 4659611 (mod 8388608): B = 43973608238866 (mod 79164837199872), clock 43, endpoint 470642506130 + 847288609443 z. -/
def route728 : Chain :=
  ⟨⟨43973608238866, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43973608238866 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 4659681 (mod 8388608): B = 43974268841746 (mod 79164837199872), clock 43, endpoint 470649576458 + 847288609443 z. -/
def route729 : Chain :=
  ⟨⟨43974268841746, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43974268841746 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 4659951 (mod 8388608): B = 43976816881426 (mod 79164837199872), clock 43, endpoint 17432475842 + 31381059609 z. -/
def route730 : Chain :=
  ⟨⟨43976816881426, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43976816881426 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 4660104 (mod 8388608): B = 43978260770578 (mod 79164837199872), clock 43, endpoint 156897433811 + 282429536481 z. -/
def route731 : Chain :=
  ⟨⟨43978260770578, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43978260770578 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 4660151 (mod 8388608): B = 43978704318226 (mod 79164837199872), clock 43, endpoint 156899016218 + 282429536481 z. -/
def route732 : Chain :=
  ⟨⟨43978704318226, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43978704318226 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 4660414 (mod 8388608): B = 43981186297618 (mod 79164837199872), clock 43, endpoint 52302623654 + 94143178827 z. -/
def route733 : Chain :=
  ⟨⟨43981186297618, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43981186297618 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 4660446 (mod 8388608): B = 43981488287506 (mod 79164837199872), clock 43, endpoint 470726845031 + 847288609443 z. -/
def route734 : Chain :=
  ⟨⟨43981488287506, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43981488287506 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 4661282 (mod 8388608): B = 43989377773330 (mod 79164837199872), clock 43, endpoint 470811284939 + 847288609443 z. -/
def route735 : Chain :=
  ⟨⟨43989377773330, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43989377773330 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 4661944 (mod 8388608): B = 43995625189138 (mod 79164837199872), clock 43, endpoint 470878150034 + 847288609443 z. -/
def route736 : Chain :=
  ⟨⟨43995625189138, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43995625189138 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 4662155 (mod 8388608): B = 43997616434962 (mod 79164837199872), clock 43, endpoint 52322162447 + 94143178827 z. -/
def route737 : Chain :=
  ⟨⟨43997616434962, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43997616434962 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 4662224 (mod 8388608): B = 43998267600658 (mod 79164837199872), clock 43, endpoint 52322936816 + 94143178827 z. -/
def route738 : Chain :=
  ⟨⟨43998267600658, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43998267600658 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 4662379 (mod 8388608): B = 43999730364178 (mod 79164837199872), clock 43, endpoint 156974029022 + 282429536481 z. -/
def route739 : Chain :=
  ⟨⟨43999730364178, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43999730364178 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 4662448 (mod 8388608): B = 44000381529874 (mod 79164837199872), clock 43, endpoint 156976352129 + 282429536481 z. -/
def route740 : Chain :=
  ⟨⟨44000381529874, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44000381529874 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 4662735 (mod 8388608): B = 44003090001682 (mod 79164837199872), clock 43, endpoint 5814296849 + 10460353203 z. -/
def route741 : Chain :=
  ⟨⟨44003090001682, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44003090001682 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 4662760 (mod 8388608): B = 44003325931282 (mod 79164837199872), clock 43, endpoint 470960569844 + 847288609443 z. -/
def route742 : Chain :=
  ⟨⟨44003325931282, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44003325931282 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 4663261 (mod 8388608): B = 44008053960466 (mod 79164837199872), clock 43, endpoint 157003724396 + 282429536481 z. -/
def route743 : Chain :=
  ⟨⟨44008053960466, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44008053960466 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 4663424 (mod 8388608): B = 44009592221458 (mod 79164837199872), clock 43, endpoint 157009212317 + 282429536481 z. -/
def route744 : Chain :=
  ⟨⟨44009592221458, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44009592221458 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 4663428 (mod 8388608): B = 44009629970194 (mod 79164837199872), clock 43, endpoint 471028040966 + 847288609443 z. -/
def route745 : Chain :=
  ⟨⟨44009629970194, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44009629970194 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 4663494 (mod 8388608): B = 44010252824338 (mod 79164837199872), clock 43, endpoint 157011569093 + 282429536481 z. -/
def route746 : Chain :=
  ⟨⟨44010252824338, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44010252824338 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 4663539 (mod 8388608): B = 44010677497618 (mod 79164837199872), clock 43, endpoint 157013084162 + 282429536481 z. -/
def route747 : Chain :=
  ⟨⟨44010677497618, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44010677497618 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 4663586 (mod 8388608): B = 44011121045266 (mod 79164837199872), clock 43, endpoint 52338222191 + 94143178827 z. -/
def route748 : Chain :=
  ⟨⟨44011121045266, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44011121045266 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 4664572 (mod 8388608): B = 44020426108690 (mod 79164837199872), clock 43, endpoint 157047863438 + 282429536481 z. -/
def route749 : Chain :=
  ⟨⟨44020426108690, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44020426108690 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 4664754 (mod 8388608): B = 44022143676178 (mod 79164837199872), clock 43, endpoint 17450443451 + 31381059609 z. -/
def route750 : Chain :=
  ⟨⟨44022143676178, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44022143676178 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 4665236 (mod 8388608): B = 44026692398866 (mod 79164837199872), clock 43, endpoint 1413631972244 + 2541865828329 z. -/
def route751 : Chain :=
  ⟨⟨44026692398866, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44026692398866 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 4665910 (mod 8388608): B = 44033053060882 (mod 79164837199872), clock 43, endpoint 157092911522 + 282429536481 z. -/
def route752 : Chain :=
  ⟨⟨44033053060882, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44033053060882 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 4666244 (mod 8388608): B = 44036205080338 (mod 79164837199872), clock 43, endpoint 157104156710 + 282429536481 z. -/
def route753 : Chain :=
  ⟨⟨44036205080338, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44036205080338 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 4666298 (mod 8388608): B = 44036714688274 (mod 79164837199872), clock 43, endpoint 52368658265 + 94143178827 z. -/
def route754 : Chain :=
  ⟨⟨44036714688274, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44036714688274 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 4666317 (mod 8388608): B = 44036893994770 (mod 79164837199872), clock 43, endpoint 157106614493 + 282429536481 z. -/
def route755 : Chain :=
  ⟨⟨44036893994770, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44036893994770 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 4667090 (mod 8388608): B = 44044188938002 (mod 79164837199872), clock 43, endpoint 157132640027 + 282429536481 z. -/
def route756 : Chain :=
  ⟨⟨44044188938002, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44044188938002 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 4667368 (mod 8388608): B = 44046812475154 (mod 79164837199872), clock 43, endpoint 157141999793 + 282429536481 z. -/
def route757 : Chain :=
  ⟨⟨44046812475154, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44046812475154 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 4667374 (mod 8388608): B = 44046869098258 (mod 79164837199872), clock 43, endpoint 471426605408 + 847288609443 z. -/
def route758 : Chain :=
  ⟨⟨44046869098258, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44046869098258 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 4667969 (mod 8388608): B = 44052484222738 (mod 79164837199872), clock 43, endpoint 52387411466 + 94143178827 z. -/
def route759 : Chain :=
  ⟨⟨44052484222738, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44052484222738 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 4668004 (mod 8388608): B = 44052814524178 (mod 79164837199872), clock 43, endpoint 52387804262 + 94143178827 z. -/
def route760 : Chain :=
  ⟨⟨44052814524178, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44052814524178 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 4668068 (mod 8388608): B = 44053418503954 (mod 79164837199872), clock 43, endpoint 157165567550 + 282429536481 z. -/
def route761 : Chain :=
  ⟨⟨44053418503954, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44053418503954 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 4668109 (mod 8388608): B = 44053805428498 (mod 79164837199872), clock 43, endpoint 52388982650 + 94143178827 z. -/
def route762 : Chain :=
  ⟨⟨44053805428498, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44053805428498 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 4668691 (mod 8388608): B = 44059297869586 (mod 79164837199872), clock 43, endpoint 157186542854 + 282429536481 z. -/
def route763 : Chain :=
  ⟨⟨44059297869586, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44059297869586 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 4668761 (mod 8388608): B = 44059958472466 (mod 79164837199872), clock 43, endpoint 17465433293 + 31381059609 z. -/
def route764 : Chain :=
  ⟨⟨44059958472466, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44059958472466 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 4669028 (mod 8388608): B = 44062478200594 (mod 79164837199872), clock 43, endpoint 157197889046 + 282429536481 z. -/
def route765 : Chain :=
  ⟨⟨44062478200594, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44062478200594 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 4669153 (mod 8388608): B = 44063657848594 (mod 79164837199872), clock 43, endpoint 52400699192 + 94143178827 z. -/
def route766 : Chain :=
  ⟨⟨44063657848594, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44063657848594 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 4669258 (mod 8388608): B = 44064648752914 (mod 79164837199872), clock 43, endpoint 471616898222 + 847288609443 z. -/
def route767 : Chain :=
  ⟨⟨44064648752914, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44064648752914 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 4669839 (mod 8388608): B = 44070131756818 (mod 79164837199872), clock 43, endpoint 5823155333 + 10460353203 z. -/
def route768 : Chain :=
  ⟨⟨44070131756818, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44070131756818 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 4669872 (mod 8388608): B = 44070443183890 (mod 79164837199872), clock 43, endpoint 471678915080 + 847288609443 z. -/
def route769 : Chain :=
  ⟨⟨44070443183890, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44070443183890 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 4670300 (mod 8388608): B = 44074482298642 (mod 79164837199872), clock 43, endpoint 52413571676 + 94143178827 z. -/
def route770 : Chain :=
  ⟨⟨44074482298642, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44074482298642 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 4670595 (mod 8388608): B = 44077266267922 (mod 79164837199872), clock 43, endpoint 157250647154 + 282429536481 z. -/
def route771 : Chain :=
  ⟨⟨44077266267922, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44077266267922 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 4671186 (mod 8388608): B = 44082843643666 (mod 79164837199872), clock 43, endpoint 157270545074 + 282429536481 z. -/
def route772 : Chain :=
  ⟨⟨44082843643666, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44082843643666 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 4671241 (mod 8388608): B = 44083362688786 (mod 79164837199872), clock 43, endpoint 52424132276 + 94143178827 z. -/
def route773 : Chain :=
  ⟨⟨44083362688786, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44083362688786 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 4671259 (mod 8388608): B = 44083532558098 (mod 79164837199872), clock 43, endpoint 157273002854 + 282429536481 z. -/
def route774 : Chain :=
  ⟨⟨44083532558098, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44083532558098 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 4671998 (mod 8388608): B = 44090506637074 (mod 79164837199872), clock 43, endpoint 157297883672 + 282429536481 z. -/
def route775 : Chain :=
  ⟨⟨44090506637074, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44090506637074 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 4672336 (mod 8388608): B = 44093696405266 (mod 79164837199872), clock 43, endpoint 157309263533 + 282429536481 z. -/
def route776 : Chain :=
  ⟨⟨44093696405266, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44093696405266 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 4672530 (mod 8388608): B = 44095527218962 (mod 79164837199872), clock 43, endpoint 52438598390 + 94143178827 z. -/
def route777 : Chain :=
  ⟨⟨44095527218962, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44095527218962 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 4672560 (mod 8388608): B = 44095810334482 (mod 79164837199872), clock 43, endpoint 4247553740771 + 7625597484987 z. -/
def route778 : Chain :=
  ⟨⟨44095810334482, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44095810334482 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 4673420 (mod 8388608): B = 44103926312722 (mod 79164837199872), clock 43, endpoint 472037279660 + 847288609443 z. -/
def route779 : Chain :=
  ⟨⟨44103926312722, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44103926312722 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 4673609 (mod 8388608): B = 44105709940498 (mod 79164837199872), clock 43, endpoint 52450707728 + 94143178827 z. -/
def route780 : Chain :=
  ⟨⟨44105709940498, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44105709940498 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 4673673 (mod 8388608): B = 44106313920274 (mod 79164837199872), clock 43, endpoint 157354277948 + 282429536481 z. -/
def route781 : Chain :=
  ⟨⟨44106313920274, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44106313920274 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 4673806 (mod 8388608): B = 44107569065746 (mod 79164837199872), clock 43, endpoint 17484306203 + 31381059609 z. -/
def route782 : Chain :=
  ⟨⟨44107569065746, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44107569065746 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 4673971 (mod 8388608): B = 44109126201106 (mod 79164837199872), clock 43, endpoint 157364311079 + 282429536481 z. -/
def route783 : Chain :=
  ⟨⟨44109126201106, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44109126201106 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 4674232 (mod 8388608): B = 44111589306130 (mod 79164837199872), clock 43, endpoint 472119295457 + 847288609443 z. -/
def route784 : Chain :=
  ⟨⟨44111589306130, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44111589306130 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 4674320 (mod 8388608): B = 44112419778322 (mod 79164837199872), clock 43, endpoint 472128183866 + 847288609443 z. -/
def route785 : Chain :=
  ⟨⟨44112419778322, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44112419778322 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 4674471 (mod 8388608): B = 44113844793106 (mod 79164837199872), clock 43, endpoint 17486793911 + 31381059609 z. -/
def route786 : Chain :=
  ⟨⟨44113844793106, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44113844793106 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 4674825 (mod 8388608): B = 44117185556242 (mod 79164837199872), clock 43, endpoint 472179191231 + 847288609443 z. -/
def route787 : Chain :=
  ⟨⟨44117185556242, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44117185556242 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 4675167 (mod 8388608): B = 44120413073170 (mod 79164837199872), clock 43, endpoint 5829799196 + 10460353203 z. -/
def route788 : Chain :=
  ⟨⟨44120413073170, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44120413073170 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 4675415 (mod 8388608): B = 44122753494802 (mod 79164837199872), clock 43, endpoint 472238783984 + 847288609443 z. -/
def route789 : Chain :=
  ⟨⟨44122753494802, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44122753494802 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 4675474 (mod 8388608): B = 44123310288658 (mod 79164837199872), clock 43, endpoint 157414914425 + 282429536481 z. -/
def route790 : Chain :=
  ⟨⟨44123310288658, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44123310288658 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 4675694 (mod 8388608): B = 44125386469138 (mod 79164837199872), clock 43, endpoint 472266964289 + 847288609443 z. -/
def route791 : Chain :=
  ⟨⟨44125386469138, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44125386469138 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 4675712 (mod 8388608): B = 44125556338450 (mod 79164837199872), clock 43, endpoint 157422927458 + 282429536481 z. -/
def route792 : Chain :=
  ⟨⟨44125556338450, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44125556338450 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 4676676 (mod 8388608): B = 44134653783826 (mod 79164837199872), clock 43, endpoint 1417098452627 + 2541865828329 z. -/
def route793 : Chain :=
  ⟨⟨44134653783826, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44134653783826 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 4677019 (mod 8388608): B = 44137890737938 (mod 79164837199872), clock 43, endpoint 52488977276 + 94143178827 z. -/
def route794 : Chain :=
  ⟨⟨44137890737938, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44137890737938 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 4677231 (mod 8388608): B = 44139891420946 (mod 79164837199872), clock 43, endpoint 472422208484 + 847288609443 z. -/
def route795 : Chain :=
  ⟨⟨44139891420946, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44139891420946 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 4677244 (mod 8388608): B = 44140014104338 (mod 79164837199872), clock 43, endpoint 472423521530 + 847288609443 z. -/
def route796 : Chain :=
  ⟨⟨44140014104338, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44140014104338 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 4677742 (mod 8388608): B = 44144713821970 (mod 79164837199872), clock 43, endpoint 157491273953 + 282429536481 z. -/
def route797 : Chain :=
  ⟨⟨44144713821970, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44144713821970 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 4678014 (mod 8388608): B = 44147280736018 (mod 79164837199872), clock 43, endpoint 472501295129 + 847288609443 z. -/
def route798 : Chain :=
  ⟨⟨44147280736018, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44147280736018 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 4678271 (mod 8388608): B = 44149706092306 (mod 79164837199872), clock 43, endpoint 17501009384 + 31381059609 z. -/
def route799 : Chain :=
  ⟨⟨44149706092306, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44149706092306 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 4678465 (mod 8388608): B = 44151536906002 (mod 79164837199872), clock 43, endpoint 157515616079 + 282429536481 z. -/
def route800 : Chain :=
  ⟨⟨44151536906002, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44151536906002 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 4679476 (mod 8388608): B = 44161077899026 (mod 79164837199872), clock 43, endpoint 472648963961 + 847288609443 z. -/
def route801 : Chain :=
  ⟨⟨44161077899026, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44161077899026 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 4679873 (mod 8388608): B = 44164824461074 (mod 79164837199872), clock 43, endpoint 52521006980 + 94143178827 z. -/
def route802 : Chain :=
  ⟨⟨44164824461074, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44164824461074 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 4680126 (mod 8388608): B = 44167212068626 (mod 79164837199872), clock 43, endpoint 472714616999 + 847288609443 z. -/
def route803 : Chain :=
  ⟨⟨44167212068626, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44167212068626 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 4680446 (mod 8388608): B = 44170231967506 (mod 79164837199872), clock 43, endpoint 157582312832 + 282429536481 z. -/
def route804 : Chain :=
  ⟨⟨44170231967506, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44170231967506 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 4680515 (mod 8388608): B = 44170883133202 (mod 79164837199872), clock 43, endpoint 157584635939 + 282429536481 z. -/
def route805 : Chain :=
  ⟨⟨44170883133202, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44170883133202 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 4680737 (mod 8388608): B = 44172978188050 (mod 79164837199872), clock 43, endpoint 472776330854 + 847288609443 z. -/
def route806 : Chain :=
  ⟨⟨44172978188050, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44172978188050 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 4680851 (mod 8388608): B = 44174054027026 (mod 79164837199872), clock 43, endpoint 1418363536160 + 2541865828329 z. -/
def route807 : Chain :=
  ⟨⟨44174054027026, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44174054027026 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 4681027 (mod 8388608): B = 44175714971410 (mod 79164837199872), clock 43, endpoint 472805622209 + 847288609443 z. -/
def route808 : Chain :=
  ⟨⟨44175714971410, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44175714971410 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 4681348 (mod 8388608): B = 44178744307474 (mod 79164837199872), clock 43, endpoint 472838044709 + 847288609443 z. -/
def route809 : Chain :=
  ⟨⟨44178744307474, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44178744307474 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 4681423 (mod 8388608): B = 44179452096274 (mod 79164837199872), clock 43, endpoint 157615206689 + 282429536481 z. -/
def route810 : Chain :=
  ⟨⟨44179452096274, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44179452096274 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 4681546 (mod 8388608): B = 44180612869906 (mod 79164837199872), clock 43, endpoint 17513260877 + 31381059609 z. -/
def route811 : Chain :=
  ⟨⟨44180612869906, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44180612869906 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 4681569 (mod 8388608): B = 44180829925138 (mod 79164837199872), clock 43, endpoint 17513346917 + 31381059609 z. -/
def route812 : Chain :=
  ⟨⟨44180829925138, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44180829925138 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 4681881 (mod 8388608): B = 44183774326546 (mod 79164837199872), clock 43, endpoint 17514514082 + 31381059609 z. -/
def route813 : Chain :=
  ⟨⟨44183774326546, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44183774326546 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 4682308 (mod 8388608): B = 44187804004114 (mod 79164837199872), clock 43, endpoint 472935009197 + 847288609443 z. -/
def route814 : Chain :=
  ⟨⟨44187804004114, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44187804004114 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 4682438 (mod 8388608): B = 44189030838034 (mod 79164837199872), clock 43, endpoint 17516597771 + 31381059609 z. -/
def route815 : Chain :=
  ⟨⟨44189030838034, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44189030838034 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 4683313 (mod 8388608): B = 44197288374034 (mod 79164837199872), clock 43, endpoint 17519871071 + 31381059609 z. -/
def route816 : Chain :=
  ⟨⟨44197288374034, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44197288374034 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 4683440 (mod 8388608): B = 44198486896402 (mod 79164837199872), clock 43, endpoint 157683115496 + 282429536481 z. -/
def route817 : Chain :=
  ⟨⟨44198486896402, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44198486896402 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 4683703 (mod 8388608): B = 44200968875794 (mod 79164837199872), clock 43, endpoint 52563990080 + 94143178827 z. -/
def route818 : Chain :=
  ⟨⟨44200968875794, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44200968875794 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 4683927 (mod 8388608): B = 44203082805010 (mod 79164837199872), clock 43, endpoint 157699511921 + 282429536481 z. -/
def route819 : Chain :=
  ⟨⟨44203082805010, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44203082805010 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 4684049 (mod 8388608): B = 44204234141458 (mod 79164837199872), clock 43, endpoint 473110858334 + 847288609443 z. -/
def route820 : Chain :=
  ⟨⟨44204234141458, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44204234141458 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 4684692 (mod 8388608): B = 44210302250770 (mod 79164837199872), clock 43, endpoint 1419527413010 + 2541865828329 z. -/
def route821 : Chain :=
  ⟨⟨44210302250770, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44210302250770 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 4685296 (mod 8388608): B = 44216002309906 (mod 79164837199872), clock 43, endpoint 157745603720 + 282429536481 z. -/
def route822 : Chain :=
  ⟨⟨44216002309906, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44216002309906 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 4686062 (mod 8388608): B = 44223231192850 (mod 79164837199872), clock 43, endpoint 157771393580 + 282429536481 z. -/
def route823 : Chain :=
  ⟨⟨44223231192850, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44223231192850 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 4686242 (mod 8388608): B = 44224929885970 (mod 79164837199872), clock 43, endpoint 473332361582 + 847288609443 z. -/
def route824 : Chain :=
  ⟨⟨44224929885970, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44224929885970 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 4686267 (mod 8388608): B = 44225165815570 (mod 79164837199872), clock 43, endpoint 17530921730 + 31381059609 z. -/
def route825 : Chain :=
  ⟨⟨44225165815570, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44225165815570 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 4686817 (mod 8388608): B = 44230356266770 (mod 79164837199872), clock 43, endpoint 157796813090 + 282429536481 z. -/
def route826 : Chain :=
  ⟨⟨44230356266770, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44230356266770 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 4687339 (mod 8388608): B = 44235282476818 (mod 79164837199872), clock 43, endpoint 157814387903 + 282429536481 z. -/
def route827 : Chain :=
  ⟨⟨44235282476818, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44235282476818 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 4687431 (mod 8388608): B = 44236150697746 (mod 79164837199872), clock 43, endpoint 157817485379 + 282429536481 z. -/
def route828 : Chain :=
  ⟨⟨44236150697746, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44236150697746 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 4687837 (mod 8388608): B = 44239982194450 (mod 79164837199872), clock 43, endpoint 1420480392104 + 2541865828329 z. -/
def route829 : Chain :=
  ⟨⟨44239982194450, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44239982194450 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 4688043 (mod 8388608): B = 44241926254354 (mod 79164837199872), clock 43, endpoint 17537565593 + 31381059609 z. -/
def route830 : Chain :=
  ⟨⟨44241926254354, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44241926254354 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 4688383 (mod 8388608): B = 44245134896914 (mod 79164837199872), clock 43, endpoint 157849537529 + 282429536481 z. -/
def route831 : Chain :=
  ⟨⟨44245134896914, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44245134896914 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 4688452 (mod 8388608): B = 44245786062610 (mod 79164837199872), clock 43, endpoint 157851860636 + 282429536481 z. -/
def route832 : Chain :=
  ⟨⟨44245786062610, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44245786062610 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 4688543 (mod 8388608): B = 44246644846354 (mod 79164837199872), clock 43, endpoint 52618308149 + 94143178827 z. -/
def route833 : Chain :=
  ⟨⟨44246644846354, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44246644846354 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 4688845 (mod 8388608): B = 44249494875922 (mod 79164837199872), clock 43, endpoint 17540565806 + 31381059609 z. -/
def route834 : Chain :=
  ⟨⟨44249494875922, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44249494875922 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 4689261 (mod 8388608): B = 44253420744466 (mod 79164837199872), clock 43, endpoint 5847374009 + 10460353203 z. -/
def route835 : Chain :=
  ⟨⟨44253420744466, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44253420744466 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 4689288 (mod 8388608): B = 44253675548434 (mod 79164837199872), clock 43, endpoint 157880007272 + 282429536481 z. -/
def route836 : Chain :=
  ⟨⟨44253675548434, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44253675548434 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 4689510 (mod 8388608): B = 44255770603282 (mod 79164837199872), clock 43, endpoint 17543053514 + 31381059609 z. -/
def route837 : Chain :=
  ⟨⟨44255770603282, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44255770603282 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 4689519 (mod 8388608): B = 44255855537938 (mod 79164837199872), clock 43, endpoint 17543087183 + 31381059609 z. -/
def route838 : Chain :=
  ⟨⟨44255855537938, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44255855537938 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 4689673 (mod 8388608): B = 44257308864274 (mod 79164837199872), clock 43, endpoint 157892969540 + 282429536481 z. -/
def route839 : Chain :=
  ⟨⟨44257308864274, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44257308864274 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 4689760 (mod 8388608): B = 44258129899282 (mod 79164837199872), clock 43, endpoint 52631966225 + 94143178827 z. -/
def route840 : Chain :=
  ⟨⟨44258129899282, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44258129899282 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 4689840 (mod 8388608): B = 44258884874002 (mod 79164837199872), clock 43, endpoint 1421087329181 + 2541865828329 z. -/
def route841 : Chain :=
  ⟨⟨44258884874002, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44258884874002 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 4690020 (mod 8388608): B = 44260583567122 (mod 79164837199872), clock 43, endpoint 157904652413 + 282429536481 z. -/
def route842 : Chain :=
  ⟨⟨44260583567122, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44260583567122 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 4690071 (mod 8388608): B = 44261064863506 (mod 79164837199872), clock 43, endpoint 473719108475 + 847288609443 z. -/
def route843 : Chain :=
  ⟨⟨44261064863506, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44261064863506 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 4690621 (mod 8388608): B = 44266255314706 (mod 79164837199872), clock 43, endpoint 17547209669 + 31381059609 z. -/
def route844 : Chain :=
  ⟨⟨44266255314706, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44266255314706 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 4690750 (mod 8388608): B = 44267472711442 (mod 79164837199872), clock 43, endpoint 157929230216 + 282429536481 z. -/
def route845 : Chain :=
  ⟨⟨44267472711442, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44267472711442 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 4690874 (mod 8388608): B = 44268642922258 (mod 79164837199872), clock 43, endpoint 52644468359 + 94143178827 z. -/
def route846 : Chain :=
  ⟨⟨44268642922258, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44268642922258 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 4690898 (mod 8388608): B = 44268869414674 (mod 79164837199872), clock 43, endpoint 17548245902 + 31381059609 z. -/
def route847 : Chain :=
  ⟨⟨44268869414674, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44268869414674 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 4690909 (mod 8388608): B = 44268973223698 (mod 79164837199872), clock 43, endpoint 52644861155 + 94143178827 z. -/
def route848 : Chain :=
  ⟨⟨44268973223698, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44268973223698 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 4691247 (mod 8388608): B = 44272162991890 (mod 79164837199872), clock 43, endpoint 5849850494 + 10460353203 z. -/
def route849 : Chain :=
  ⟨⟨44272162991890, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44272162991890 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 4691772 (mod 8388608): B = 44277117513490 (mod 79164837199872), clock 43, endpoint 473890917422 + 847288609443 z. -/
def route850 : Chain :=
  ⟨⟨44277117513490, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44277117513490 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 4691848 (mod 8388608): B = 44277834739474 (mod 79164837199872), clock 43, endpoint 52655399309 + 94143178827 z. -/
def route851 : Chain :=
  ⟨⟨44277834739474, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44277834739474 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 4691870 (mod 8388608): B = 44278042357522 (mod 79164837199872), clock 43, endpoint 473900815880 + 847288609443 z. -/
def route852 : Chain :=
  ⟨⟨44278042357522, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44278042357522 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 4692545 (mod 8388608): B = 44284412456722 (mod 79164837199872), clock 43, endpoint 52663221560 + 94143178827 z. -/
def route853 : Chain :=
  ⟨⟨44284412456722, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44284412456722 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 4692770 (mod 8388608): B = 44286535823122 (mod 79164837199872), clock 43, endpoint 157997240030 + 282429536481 z. -/
def route854 : Chain :=
  ⟨⟨44286535823122, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44286535823122 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 4693266 (mod 8388608): B = 44291216666386 (mod 79164837199872), clock 43, endpoint 17557104386 + 31381059609 z. -/
def route855 : Chain :=
  ⟨⟨44291216666386, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44291216666386 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 4693362 (mod 8388608): B = 44292122636050 (mod 79164837199872), clock 43, endpoint 158017171619 + 282429536481 z. -/
def route856 : Chain :=
  ⟨⟨44292122636050, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44292122636050 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 4693729 (mod 8388608): B = 44295586082578 (mod 79164837199872), clock 43, endpoint 52676509286 + 94143178827 z. -/
def route857 : Chain :=
  ⟨⟨44295586082578, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44295586082578 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 4694000 (mod 8388608): B = 44298143559442 (mod 79164837199872), clock 43, endpoint 474115955834 + 847288609443 z. -/
def route858 : Chain :=
  ⟨⟨44298143559442, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44298143559442 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 4694544 (mod 8388608): B = 44303277387538 (mod 79164837199872), clock 43, endpoint 158056967459 + 282429536481 z. -/
def route859 : Chain :=
  ⟨⟨44303277387538, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44303277387538 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 4694733 (mod 8388608): B = 44305061015314 (mod 79164837199872), clock 43, endpoint 17562592307 + 31381059609 z. -/
def route860 : Chain :=
  ⟨⟨44305061015314, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44305061015314 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 4694912 (mod 8388608): B = 44306750271250 (mod 79164837199872), clock 43, endpoint 52689785789 + 94143178827 z. -/
def route861 : Chain :=
  ⟨⟨44306750271250, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44306750271250 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 4695043 (mod 8388608): B = 44307986542354 (mod 79164837199872), clock 43, endpoint 158073767903 + 282429536481 z. -/
def route862 : Chain :=
  ⟨⟨44307986542354, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44307986542354 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 4695278 (mod 8388608): B = 44310204280594 (mod 79164837199872), clock 43, endpoint 158081679938 + 282429536481 z. -/
def route863 : Chain :=
  ⟨⟨44310204280594, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44310204280594 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 4695295 (mod 8388608): B = 44310364712722 (mod 79164837199872), clock 43, endpoint 52694084099 + 94143178827 z. -/
def route864 : Chain :=
  ⟨⟨44310364712722, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44310364712722 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 4695571 (mod 8388608): B = 44312969375506 (mod 79164837199872), clock 43, endpoint 474274634177 + 847288609443 z. -/
def route865 : Chain :=
  ⟨⟨44312969375506, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44312969375506 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 4695817 (mod 8388608): B = 44315290922770 (mod 79164837199872), clock 43, endpoint 52699942370 + 94143178827 z. -/
def route866 : Chain :=
  ⟨⟨44315290922770, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44315290922770 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 4695922 (mod 8388608): B = 44316281827090 (mod 79164837199872), clock 43, endpoint 52701120758 + 94143178827 z. -/
def route867 : Chain :=
  ⟨⟨44316281827090, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44316281827090 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 4696298 (mod 8388608): B = 44319830208274 (mod 79164837199872), clock 43, endpoint 5856148946 + 10460353203 z. -/
def route868 : Chain :=
  ⟨⟨44319830208274, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44319830208274 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 4696963 (mod 8388608): B = 44326105935634 (mod 79164837199872), clock 43, endpoint 474415232681 + 847288609443 z. -/
def route869 : Chain :=
  ⟨⟨44326105935634, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44326105935634 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 4697095 (mod 8388608): B = 44327351643922 (mod 79164837199872), clock 43, endpoint 17571428345 + 31381059609 z. -/
def route870 : Chain :=
  ⟨⟨44327351643922, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44327351643922 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 4697240 (mod 8388608): B = 44328720035602 (mod 79164837199872), clock 43, endpoint 158147736992 + 282429536481 z. -/
def route871 : Chain :=
  ⟨⟨44328720035602, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44328720035602 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 4697385 (mod 8388608): B = 44330088427282 (mod 79164837199872), clock 43, endpoint 52717539629 + 94143178827 z. -/
def route872 : Chain :=
  ⟨⟨44330088427282, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44330088427282 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 4697422 (mod 8388608): B = 44330437603090 (mod 79164837199872), clock 43, endpoint 158153864609 + 282429536481 z. -/
def route873 : Chain :=
  ⟨⟨44330437603090, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44330437603090 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 4697434 (mod 8388608): B = 44330550849298 (mod 79164837199872), clock 43, endpoint 158154268628 + 282429536481 z. -/
def route874 : Chain :=
  ⟨⟨44330550849298, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44330550849298 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 4697480 (mod 8388608): B = 44330984959762 (mod 79164837199872), clock 43, endpoint 158155817366 + 282429536481 z. -/
def route875 : Chain :=
  ⟨⟨44330984959762, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44330984959762 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 4697783 (mod 8388608): B = 44333844426514 (mod 79164837199872), clock 43, endpoint 158166018839 + 282429536481 z. -/
def route876 : Chain :=
  ⟨⟨44333844426514, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44333844426514 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 4697975 (mod 8388608): B = 44335656365842 (mod 79164837199872), clock 43, endpoint 52724161046 + 94143178827 z. -/
def route877 : Chain :=
  ⟨⟨44335656365842, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44335656365842 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 4698112 (mod 8388608): B = 44336949260050 (mod 79164837199872), clock 43, endpoint 474531287051 + 847288609443 z. -/
def route878 : Chain :=
  ⟨⟨44336949260050, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44336949260050 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 4698951 (mod 8388608): B = 44344867057426 (mod 79164837199872), clock 43, endpoint 52735114442 + 94143178827 z. -/
def route879 : Chain :=
  ⟨⟨44344867057426, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44344867057426 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 4698977 (mod 8388608): B = 44345112424210 (mod 79164837199872), clock 43, endpoint 158206218698 + 282429536481 z. -/
def route880 : Chain :=
  ⟨⟨44345112424210, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44345112424210 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 4700080 (mod 8388608): B = 44355521638162 (mod 79164837199872), clock 43, endpoint 158243354750 + 282429536481 z. -/
def route881 : Chain :=
  ⟨⟨44355521638162, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44355521638162 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 4700238 (mod 8388608): B = 44357012713234 (mod 79164837199872), clock 43, endpoint 52749558110 + 94143178827 z. -/
def route882 : Chain :=
  ⟨⟨44357012713234, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44357012713234 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 4700244 (mod 8388608): B = 44357069336338 (mod 79164837199872), clock 43, endpoint 474746629013 + 847288609443 z. -/
def route883 : Chain :=
  ⟨⟨44357069336338, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44357069336338 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 4700319 (mod 8388608): B = 44357777125138 (mod 79164837199872), clock 43, endpoint 52750467155 + 94143178827 z. -/
def route884 : Chain :=
  ⟨⟨44357777125138, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44357777125138 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 4700367 (mod 8388608): B = 44358230109970 (mod 79164837199872), clock 43, endpoint 17583668615 + 31381059609 z. -/
def route885 : Chain :=
  ⟨⟨44358230109970, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44358230109970 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 4700996 (mod 8388608): B = 44364166098706 (mod 79164837199872), clock 43, endpoint 158274194843 + 282429536481 z. -/
def route886 : Chain :=
  ⟨⟨44364166098706, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44364166098706 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 4701074 (mod 8388608): B = 44364902199058 (mod 79164837199872), clock 43, endpoint 474830462900 + 847288609443 z. -/
def route887 : Chain :=
  ⟨⟨44364902199058, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44364902199058 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 4701124 (mod 8388608): B = 44365374058258 (mod 79164837199872), clock 43, endpoint 158278504376 + 282429536481 z. -/
def route888 : Chain :=
  ⟨⟨44365374058258, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44365374058258 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 4701341 (mod 8388608): B = 44367421927186 (mod 79164837199872), clock 43, endpoint 17587312265 + 31381059609 z. -/
def route889 : Chain :=
  ⟨⟨44367421927186, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44367421927186 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 4701692 (mod 8388608): B = 44370734378770 (mod 79164837199872), clock 43, endpoint 158297627927 + 282429536481 z. -/
def route890 : Chain :=
  ⟨⟨44370734378770, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44370734378770 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 4701793 (mod 8388608): B = 44371687534354 (mod 79164837199872), clock 43, endpoint 17589003158 + 31381059609 z. -/
def route891 : Chain :=
  ⟨⟨44371687534354, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44371687534354 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 4701843 (mod 8388608): B = 44372159393554 (mod 79164837199872), clock 43, endpoint 158302711829 + 282429536481 z. -/
def route892 : Chain :=
  ⟨⟨44372159393554, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44372159393554 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 4702220 (mod 8388608): B = 44375717211922 (mod 79164837199872), clock 43, endpoint 474946214249 + 847288609443 z. -/
def route893 : Chain :=
  ⟨⟨44375717211922, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44375717211922 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 4702318 (mod 8388608): B = 44376642055954 (mod 79164837199872), clock 43, endpoint 1424868338117 + 2541865828329 z. -/
def route894 : Chain :=
  ⟨⟨44376642055954, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44376642055954 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 4703433 (mod 8388608): B = 44387164516114 (mod 79164837199872), clock 43, endpoint 158356244306 + 282429536481 z. -/
def route895 : Chain :=
  ⟨⟨44387164516114, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44387164516114 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 4704446 (mod 8388608): B = 44396724383506 (mod 79164837199872), clock 43, endpoint 158390350217 + 282429536481 z. -/
def route896 : Chain :=
  ⟨⟨44396724383506, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44396724383506 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 4704659 (mod 8388608): B = 44398734503698 (mod 79164837199872), clock 43, endpoint 52799173850 + 94143178827 z. -/
def route897 : Chain :=
  ⟨⟨44398734503698, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44398734503698 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 4704784 (mod 8388608): B = 44399914151698 (mod 79164837199872), clock 43, endpoint 475205190230 + 847288609443 z. -/
def route898 : Chain :=
  ⟨⟨44399914151698, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44399914151698 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 4705170 (mod 8388608): B = 44403556904722 (mod 79164837199872), clock 43, endpoint 17601636224 + 31381059609 z. -/
def route899 : Chain :=
  ⟨⟨44403556904722, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44403556904722 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 4705364 (mod 8388608): B = 44405387718418 (mod 79164837199872), clock 43, endpoint 475263772940 + 847288609443 z. -/
def route900 : Chain :=
  ⟨⟨44405387718418, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44405387718418 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 4705450 (mod 8388608): B = 44406199316242 (mod 79164837199872), clock 43, endpoint 17602683680 + 31381059609 z. -/
def route901 : Chain :=
  ⟨⟨44406199316242, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44406199316242 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 4705600 (mod 8388608): B = 44407614893842 (mod 79164837199872), clock 43, endpoint 52809734450 + 94143178827 z. -/
def route902 : Chain :=
  ⟨⟨44407614893842, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44407614893842 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 4705695 (mod 8388608): B = 44408511426322 (mod 79164837199872), clock 43, endpoint 17603600204 + 31381059609 z. -/
def route903 : Chain :=
  ⟨⟨44408511426322, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44408511426322 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 4706067 (mod 8388608): B = 44412022058770 (mod 79164837199872), clock 43, endpoint 158444926409 + 282429536481 z. -/
def route904 : Chain :=
  ⟨⟨44412022058770, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44412022058770 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 4706420 (mod 8388608): B = 44415353384722 (mod 79164837199872), clock 43, endpoint 475370433875 + 847288609443 z. -/
def route905 : Chain :=
  ⟨⟨44415353384722, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44415353384722 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 4706505 (mod 8388608): B = 44416155545362 (mod 79164837199872), clock 43, endpoint 52819891031 + 94143178827 z. -/
def route906 : Chain :=
  ⟨⟨44416155545362, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44416155545362 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 4706889 (mod 8388608): B = 44419779424018 (mod 79164837199872), clock 43, endpoint 52824200564 + 94143178827 z. -/
def route907 : Chain :=
  ⟨⟨44419779424018, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44419779424018 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 4707026 (mod 8388608): B = 44421072318226 (mod 79164837199872), clock 43, endpoint 52825738079 + 94143178827 z. -/
def route908 : Chain :=
  ⟨⟨44421072318226, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44421072318226 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 4707097 (mod 8388608): B = 44421742358290 (mod 79164837199872), clock 43, endpoint 5869614989 + 10460353203 z. -/
def route909 : Chain :=
  ⟨⟨44421742358290, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44421742358290 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 4707726 (mod 8388608): B = 44427678347026 (mod 79164837199872), clock 43, endpoint 158500781993 + 282429536481 z. -/
def route910 : Chain :=
  ⟨⟨44427678347026, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44427678347026 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 4707809 (mod 8388608): B = 44428461633298 (mod 79164837199872), clock 43, endpoint 158503576457 + 282429536481 z. -/
def route911 : Chain :=
  ⟨⟨44428461633298, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44428461633298 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 4708644 (mod 8388608): B = 44436341681938 (mod 79164837199872), clock 43, endpoint 475595068268 + 847288609443 z. -/
def route912 : Chain :=
  ⟨⟨44436341681938, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44436341681938 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 4708818 (mod 8388608): B = 44437983751954 (mod 79164837199872), clock 43, endpoint 158537547695 + 282429536481 z. -/
def route913 : Chain :=
  ⟨⟨44437983751954, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44437983751954 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 4708964 (mod 8388608): B = 44439361580818 (mod 79164837199872), clock 43, endpoint 17615829251 + 31381059609 z. -/
def route914 : Chain :=
  ⟨⟨44439361580818, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44439361580818 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 4709080 (mod 8388608): B = 44440456294162 (mod 79164837199872), clock 43, endpoint 52848789590 + 94143178827 z. -/
def route915 : Chain :=
  ⟨⟨44440456294162, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44440456294162 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 4709217 (mod 8388608): B = 44441749188370 (mod 79164837199872), clock 43, endpoint 475652943947 + 847288609443 z. -/
def route916 : Chain :=
  ⟨⟨44441749188370, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44441749188370 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 4709281 (mod 8388608): B = 44442353168146 (mod 79164837199872), clock 43, endpoint 158553136082 + 282429536481 z. -/
def route917 : Chain :=
  ⟨⟨44442353168146, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44442353168146 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 4709362 (mod 8388608): B = 44443117580050 (mod 79164837199872), clock 43, endpoint 52851954404 + 94143178827 z. -/
def route918 : Chain :=
  ⟨⟨44443117580050, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44443117580050 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 4709600 (mod 8388608): B = 44445363629842 (mod 79164837199872), clock 43, endpoint 475691628737 + 847288609443 z. -/
def route919 : Chain :=
  ⟨⟨44445363629842, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44445363629842 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 4709674 (mod 8388608): B = 44446061981458 (mod 79164837199872), clock 43, endpoint 52855455899 + 94143178827 z. -/
def route920 : Chain :=
  ⟨⟨44446061981458, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44446061981458 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 4709706 (mod 8388608): B = 44446363971346 (mod 79164837199872), clock 43, endpoint 475702335236 + 847288609443 z. -/
def route921 : Chain :=
  ⟨⟨44446363971346, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44446363971346 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 4709725 (mod 8388608): B = 44446543277842 (mod 79164837199872), clock 43, endpoint 158568084776 + 282429536481 z. -/
def route922 : Chain :=
  ⟨⟨44446543277842, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44446543277842 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 4710546 (mod 8388608): B = 44454291205906 (mod 79164837199872), clock 43, endpoint 52865242130 + 94143178827 z. -/
def route923 : Chain :=
  ⟨⟨44454291205906, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44454291205906 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 4710635 (mod 8388608): B = 44455131115282 (mod 79164837199872), clock 43, endpoint 17622080318 + 31381059609 z. -/
def route924 : Chain :=
  ⟨⟨44455131115282, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44455131115282 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 4711138 (mod 8388608): B = 44459878018834 (mod 79164837199872), clock 43, endpoint 52871885993 + 94143178827 z. -/
def route925 : Chain :=
  ⟨⟨44459878018834, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44459878018834 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 4711150 (mod 8388608): B = 44459991265042 (mod 79164837199872), clock 43, endpoint 158616061994 + 282429536481 z. -/
def route926 : Chain :=
  ⟨⟨44459991265042, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44459991265042 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 4711220 (mod 8388608): B = 44460651867922 (mod 79164837199872), clock 43, endpoint 475855256306 + 847288609443 z. -/
def route927 : Chain :=
  ⟨⟨44460651867922, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44460651867922 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 4711683 (mod 8388608): B = 44465021284114 (mod 79164837199872), clock 43, endpoint 158634007157 + 282429536481 z. -/
def route928 : Chain :=
  ⟨⟨44465021284114, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44465021284114 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 4711935 (mod 8388608): B = 44467399454482 (mod 79164837199872), clock 43, endpoint 52880830517 + 94143178827 z. -/
def route929 : Chain :=
  ⟨⟨44467399454482, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44467399454482 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 4712287 (mod 8388608): B = 44470721343250 (mod 79164837199872), clock 43, endpoint 158654342765 + 282429536481 z. -/
def route930 : Chain :=
  ⟨⟨44470721343250, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44470721343250 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 4712446 (mod 8388608): B = 44472221855506 (mod 79164837199872), clock 43, endpoint 17628855113 + 31381059609 z. -/
def route931 : Chain :=
  ⟨⟨44472221855506, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44472221855506 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 4712809 (mod 8388608): B = 44475647553298 (mod 79164837199872), clock 43, endpoint 52890639194 + 94143178827 z. -/
def route932 : Chain :=
  ⟨⟨44475647553298, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44475647553298 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 4713641 (mod 8388608): B = 44483499290386 (mod 79164837199872), clock 43, endpoint 52899976514 + 94143178827 z. -/
def route933 : Chain :=
  ⟨⟨44483499290386, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44483499290386 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 4713876 (mod 8388608): B = 44485717028626 (mod 79164837199872), clock 43, endpoint 158707841573 + 282429536481 z. -/
def route934 : Chain :=
  ⟨⟨44485717028626, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44485717028626 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 4714023 (mod 8388608): B = 44487104294674 (mod 79164837199872), clock 43, endpoint 52904263601 + 94143178827 z. -/
def route935 : Chain :=
  ⟨⟨44487104294674, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44487104294674 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 4714146 (mod 8388608): B = 44488265068306 (mod 79164837199872), clock 43, endpoint 158716931996 + 282429536481 z. -/
def route936 : Chain :=
  ⟨⟨44488265068306, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44488265068306 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 4714160 (mod 8388608): B = 44488397188882 (mod 79164837199872), clock 43, endpoint 476152210046 + 847288609443 z. -/
def route937 : Chain :=
  ⟨⟨44488397188882, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44488397188882 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 4714259 (mod 8388608): B = 44489331470098 (mod 79164837199872), clock 43, endpoint 158720736503 + 282429536481 z. -/
def route938 : Chain :=
  ⟨⟨44489331470098, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44489331470098 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 4714404 (mod 8388608): B = 44490699861778 (mod 79164837199872), clock 43, endpoint 476176855187 + 847288609443 z. -/
def route939 : Chain :=
  ⟨⟨44490699861778, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44490699861778 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 4714685 (mod 8388608): B = 44493351710482 (mod 79164837199872), clock 43, endpoint 52911693056 + 94143178827 z. -/
def route940 : Chain :=
  ⟨⟨44493351710482, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44493351710482 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 4714740 (mod 8388608): B = 44493870755602 (mod 79164837199872), clock 43, endpoint 476210792756 + 847288609443 z. -/
def route941 : Chain :=
  ⟨⟨44493870755602, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44493870755602 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 4714859 (mod 8388608): B = 44494993780498 (mod 79164837199872), clock 43, endpoint 52913645813 + 94143178827 z. -/
def route942 : Chain :=
  ⟨⟨44494993780498, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44494993780498 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 4715049 (mod 8388608): B = 44496786845458 (mod 79164837199872), clock 43, endpoint 158747334401 + 282429536481 z. -/
def route943 : Chain :=
  ⟨⟨44496786845458, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44496786845458 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 4715206 (mod 8388608): B = 44498268483346 (mod 79164837199872), clock 43, endpoint 476257860938 + 847288609443 z. -/
def route944 : Chain :=
  ⟨⟨44498268483346, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44498268483346 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 4715258 (mod 8388608): B = 44498759216914 (mod 79164837199872), clock 43, endpoint 158754371060 + 282429536481 z. -/
def route945 : Chain :=
  ⟨⟨44498759216914, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44498759216914 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 4715753 (mod 8388608): B = 44503430622994 (mod 79164837199872), clock 43, endpoint 17641226315 + 31381059609 z. -/
def route946 : Chain :=
  ⟨⟨44503430622994, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44503430622994 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 4716189 (mod 8388608): B = 44507545235218 (mod 79164837199872), clock 43, endpoint 52928572061 + 94143178827 z. -/
def route947 : Chain :=
  ⟨⟨44507545235218, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44507545235218 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 4716555 (mod 8388608): B = 44510999244562 (mod 79164837199872), clock 43, endpoint 17644226528 + 31381059609 z. -/
def route948 : Chain :=
  ⟨⟨44510999244562, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44510999244562 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 4716560 (mod 8388608): B = 44511046430482 (mod 79164837199872), clock 43, endpoint 1429183863782 + 2541865828329 z. -/
def route949 : Chain :=
  ⟨⟨44511046430482, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44511046430482 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 4716651 (mod 8388608): B = 44511905214226 (mod 79164837199872), clock 43, endpoint 158801270897 + 282429536481 z. -/
def route950 : Chain :=
  ⟨⟨44511905214226, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44511905214226 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 4716696 (mod 8388608): B = 44512329887506 (mod 79164837199872), clock 43, endpoint 158802785966 + 282429536481 z. -/
def route951 : Chain :=
  ⟨⟨44512329887506, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44512329887506 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 4716843 (mod 8388608): B = 44513717153554 (mod 79164837199872), clock 43, endpoint 52935911732 + 94143178827 z. -/
def route952 : Chain :=
  ⟨⟨44513717153554, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44513717153554 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 4717039 (mod 8388608): B = 44515566841618 (mod 79164837199872), clock 43, endpoint 158814334172 + 282429536481 z. -/
def route953 : Chain :=
  ⟨⟨44515566841618, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44515566841618 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 4717044 (mod 8388608): B = 44515614027538 (mod 79164837199872), clock 43, endpoint 158814502508 + 282429536481 z. -/
def route954 : Chain :=
  ⟨⟨44515614027538, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44515614027538 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 4717325 (mod 8388608): B = 44518265876242 (mod 79164837199872), clock 43, endpoint 17647107032 + 31381059609 z. -/
def route955 : Chain :=
  ⟨⟨44518265876242, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44518265876242 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 4717609 (mod 8388608): B = 44520946036498 (mod 79164837199872), clock 43, endpoint 52944508352 + 94143178827 z. -/
def route956 : Chain :=
  ⟨⟨44520946036498, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44520946036498 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 4717729 (mod 8388608): B = 44522078498578 (mod 79164837199872), clock 43, endpoint 158837565242 + 282429536481 z. -/
def route957 : Chain :=
  ⟨⟨44522078498578, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44522078498578 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 4718256 (mod 8388608): B = 44527051894546 (mod 79164837199872), clock 43, endpoint 476565925187 + 847288609443 z. -/
def route958 : Chain :=
  ⟨⟨44527051894546, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44527051894546 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 4718681 (mod 8388608): B = 44531062697746 (mod 79164837199872), clock 43, endpoint 17652179711 + 31381059609 z. -/
def route959 : Chain :=
  ⟨⟨44531062697746, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44531062697746 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 4718914 (mod 8388608): B = 44533261561618 (mod 79164837199872), clock 43, endpoint 158877462089 + 282429536481 z. -/
def route960 : Chain :=
  ⟨⟨44533261561618, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44533261561618 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 4719512 (mod 8388608): B = 44538904997650 (mod 79164837199872), clock 43, endpoint 17655288410 + 31381059609 z. -/
def route961 : Chain :=
  ⟨⟨44538904997650, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44538904997650 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 4720792 (mod 8388608): B = 44550984593170 (mod 79164837199872), clock 43, endpoint 1430466219119 + 2541865828329 z. -/
def route962 : Chain :=
  ⟨⟨44550984593170, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44550984593170 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 4720811 (mod 8388608): B = 44551163899666 (mod 79164837199872), clock 43, endpoint 476823992132 + 847288609443 z. -/
def route963 : Chain :=
  ⟨⟨44551163899666, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44551163899666 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 4720884 (mod 8388608): B = 44551852814098 (mod 79164837199872), clock 43, endpoint 1430494096403 + 2541865828329 z. -/
def route964 : Chain :=
  ⟨⟨44551852814098, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44551852814098 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 4721064 (mod 8388608): B = 44553551507218 (mod 79164837199872), clock 43, endpoint 476849546309 + 847288609443 z. -/
def route965 : Chain :=
  ⟨⟨44553551507218, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44553551507218 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 4721072 (mod 8388608): B = 44553627004690 (mod 79164837199872), clock 43, endpoint 158950118117 + 282429536481 z. -/
def route966 : Chain :=
  ⟨⟨44553627004690, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44553627004690 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 4721106 (mod 8388608): B = 44553947868946 (mod 79164837199872), clock 43, endpoint 158951262836 + 282429536481 z. -/
def route967 : Chain :=
  ⟨⟨44553947868946, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44553947868946 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 4721366 (mod 8388608): B = 44556401536786 (mod 79164837199872), clock 43, endpoint 476880049721 + 847288609443 z. -/
def route968 : Chain :=
  ⟨⟨44556401536786, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44556401536786 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 4721858 (mod 8388608): B = 44561044631314 (mod 79164837199872), clock 43, endpoint 52992193781 + 94143178827 z. -/
def route969 : Chain :=
  ⟨⟨44561044631314, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44561044631314 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 4721897 (mod 8388608): B = 44561412681490 (mod 79164837199872), clock 43, endpoint 5888070164 + 10460353203 z. -/
def route970 : Chain :=
  ⟨⟨44561412681490, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44561412681490 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 4721993 (mod 8388608): B = 44562318651154 (mod 79164837199872), clock 43, endpoint 476943379652 + 847288609443 z. -/
def route971 : Chain :=
  ⟨⟨44562318651154, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44562318651154 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 4722312 (mod 8388608): B = 44565329112850 (mod 79164837199872), clock 43, endpoint 158991866714 + 282429536481 z. -/
def route972 : Chain :=
  ⟨⟨44565329112850, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44565329112850 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 4722587 (mod 8388608): B = 44567924338450 (mod 79164837199872), clock 43, endpoint 53000375159 + 94143178827 z. -/
def route973 : Chain :=
  ⟨⟨44567924338450, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44567924338450 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 4723160 (mod 8388608): B = 44573331844882 (mod 79164837199872), clock 43, endpoint 1431183756323 + 2541865828329 z. -/
def route974 : Chain :=
  ⟨⟨44573331844882, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44573331844882 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 4723681 (mod 8388608): B = 44578248617746 (mod 79164837199872), clock 43, endpoint 1431341626619 + 2541865828329 z. -/
def route975 : Chain :=
  ⟨⟨44578248617746, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44578248617746 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 4723809 (mod 8388608): B = 44579456577298 (mod 79164837199872), clock 43, endpoint 53014089350 + 94143178827 z. -/
def route976 : Chain :=
  ⟨⟨44579456577298, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44579456577298 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 4723867 (mod 8388608): B = 44580003933970 (mod 79164837199872), clock 43, endpoint 159044220803 + 282429536481 z. -/
def route977 : Chain :=
  ⟨⟨44580003933970, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44580003933970 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 4724189 (mod 8388608): B = 44583042707218 (mod 79164837199872), clock 43, endpoint 53018353991 + 94143178827 z. -/
def route978 : Chain :=
  ⟨⟨44583042707218, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44583042707218 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 4724952 (mod 8388608): B = 44590243278610 (mod 79164837199872), clock 43, endpoint 477242252480 + 847288609443 z. -/
def route979 : Chain :=
  ⟨⟨44590243278610, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44590243278610 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 4724968 (mod 8388608): B = 44590394273554 (mod 79164837199872), clock 43, endpoint 477243868553 + 847288609443 z. -/
def route980 : Chain :=
  ⟨⟨44590394273554, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44590394273554 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 4725825 (mod 8388608): B = 44598481940242 (mod 79164837199872), clock 43, endpoint 53036714396 + 94143178827 z. -/
def route981 : Chain :=
  ⟨⟨44598481940242, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44598481940242 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 4726049 (mod 8388608): B = 44600595869458 (mod 79164837199872), clock 43, endpoint 159117684869 + 282429536481 z. -/
def route982 : Chain :=
  ⟨⟨44600595869458, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44600595869458 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 4726430 (mod 8388608): B = 44604191436562 (mod 79164837199872), clock 43, endpoint 477391537385 + 847288609443 z. -/
def route983 : Chain :=
  ⟨⟨44604191436562, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44604191436562 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 4726766 (mod 8388608): B = 44607362330386 (mod 79164837199872), clock 43, endpoint 53047274996 + 94143178827 z. -/
def route984 : Chain :=
  ⟨⟨44607362330386, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44607362330386 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 4727256 (mod 8388608): B = 44611986550546 (mod 79164837199872), clock 43, endpoint 53052774140 + 94143178827 z. -/
def route985 : Chain :=
  ⟨⟨44611986550546, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44611986550546 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 4727321 (mod 8388608): B = 44612599967506 (mod 79164837199872), clock 43, endpoint 53053503617 + 94143178827 z. -/
def route986 : Chain :=
  ⟨⟨44612599967506, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44612599967506 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 4727892 (mod 8388608): B = 44617988599570 (mod 79164837199872), clock 43, endpoint 477539206217 + 847288609443 z. -/
def route987 : Chain :=
  ⟨⟨44617988599570, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44617988599570 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 4728400 (mod 8388608): B = 44622782689042 (mod 79164837199872), clock 43, endpoint 53065612955 + 94143178827 z. -/
def route988 : Chain :=
  ⟨⟨44622782689042, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44622782689042 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 4728572 (mod 8388608): B = 44624405884690 (mod 79164837199872), clock 43, endpoint 477607889396 + 847288609443 z. -/
def route989 : Chain :=
  ⟨⟨44624405884690, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44624405884690 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 4728595 (mod 8388608): B = 44624622939922 (mod 79164837199872), clock 43, endpoint 477610212503 + 847288609443 z. -/
def route990 : Chain :=
  ⟨⟨44624622939922, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44624622939922 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 4729050 (mod 8388608): B = 44628916858642 (mod 79164837199872), clock 43, endpoint 5896989749 + 10460353203 z. -/
def route991 : Chain :=
  ⟨⟨44628916858642, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44628916858642 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 4729686 (mod 8388608): B = 44634918907666 (mod 79164837199872), clock 43, endpoint 477720408602 + 847288609443 z. -/
def route992 : Chain :=
  ⟨⟨44634918907666, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44634918907666 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 4730130 (mod 8388608): B = 44639109017362 (mod 79164837199872), clock 43, endpoint 17695009433 + 31381059609 z. -/
def route993 : Chain :=
  ⟨⟨44639109017362, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44639109017362 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 4730351 (mod 8388608): B = 44641194635026 (mod 79164837199872), clock 43, endpoint 53087508524 + 94143178827 z. -/
def route994 : Chain :=
  ⟨⟨44641194635026, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44641194635026 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 4730410 (mod 8388608): B = 44641751428882 (mod 79164837199872), clock 43, endpoint 17696056889 + 31381059609 z. -/
def route995 : Chain :=
  ⟨⟨44641751428882, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44641751428882 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 4730826 (mod 8388608): B = 44645677297426 (mod 79164837199872), clock 43, endpoint 5899204370 + 10460353203 z. -/
def route996 : Chain :=
  ⟨⟨44645677297426, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44645677297426 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 4731085 (mod 8388608): B = 44648121528082 (mod 79164837199872), clock 43, endpoint 53095746017 + 94143178827 z. -/
def route997 : Chain :=
  ⟨⟨44648121528082, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44648121528082 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 4731325 (mod 8388608): B = 44650386452242 (mod 79164837199872), clock 43, endpoint 53098439474 + 94143178827 z. -/
def route998 : Chain :=
  ⟨⟨44650386452242, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44650386452242 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 4731570 (mod 8388608): B = 44652698562322 (mod 79164837199872), clock 43, endpoint 5900132117 + 10460353203 z. -/
def route999 : Chain :=
  ⟨⟨44652698562322, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44652698562322 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 4731584 (mod 8388608): B = 44652830682898 (mod 79164837199872), clock 43, endpoint 159304038491 + 282429536481 z. -/
def route1000 : Chain :=
  ⟨⟨44652830682898, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44652830682898 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 4732317 (mod 8388608): B = 44659748138770 (mod 79164837199872), clock 43, endpoint 159328717301 + 282429536481 z. -/
def route1001 : Chain :=
  ⟨⟨44659748138770, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44659748138770 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 4732431 (mod 8388608): B = 44660823977746 (mod 79164837199872), clock 43, endpoint 17703617276 + 31381059609 z. -/
def route1002 : Chain :=
  ⟨⟨44660823977746, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44660823977746 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 4733367 (mod 8388608): B = 44669657181970 (mod 79164837199872), clock 43, endpoint 17707118771 + 31381059609 z. -/
def route1003 : Chain :=
  ⟨⟨44669657181970, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44669657181970 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 4733550 (mod 8388608): B = 44671384186642 (mod 79164837199872), clock 43, endpoint 478110690659 + 847288609443 z. -/
def route1004 : Chain :=
  ⟨⟨44671384186642, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44671384186642 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 4734322 (mod 8388608): B = 44678669692690 (mod 79164837199872), clock 43, endpoint 53132074031 + 94143178827 z. -/
def route1005 : Chain :=
  ⟨⟨44678669692690, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44678669692690 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 4734554 (mod 8388608): B = 44680859119378 (mod 79164837199872), clock 43, endpoint 159404033117 + 282429536481 z. -/
def route1006 : Chain :=
  ⟨⟨44680859119378, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44680859119378 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 4734866 (mod 8388608): B = 44683803520786 (mod 79164837199872), clock 43, endpoint 17712726401 + 31381059609 z. -/
def route1007 : Chain :=
  ⟨⟨44683803520786, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44683803520786 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 4735099 (mod 8388608): B = 44686002384658 (mod 79164837199872), clock 43, endpoint 1434801440693 + 2541865828329 z. -/
def route1008 : Chain :=
  ⟨⟨44686002384658, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44686002384658 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 4735676 (mod 8388608): B = 44691447639826 (mod 79164837199872), clock 43, endpoint 53147269622 + 94143178827 z. -/
def route1009 : Chain :=
  ⟨⟨44691447639826, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44691447639826 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 4736423 (mod 8388608): B = 44698497216274 (mod 79164837199872), clock 43, endpoint 1435202631263 + 2541865828329 z. -/
def route1010 : Chain :=
  ⟨⟨44698497216274, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44698497216274 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 4736790 (mod 8388608): B = 44701960662802 (mod 79164837199872), clock 43, endpoint 53159771756 + 94143178827 z. -/
def route1011 : Chain :=
  ⟨⟨44701960662802, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44701960662802 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 4736894 (mod 8388608): B = 44702942129938 (mod 79164837199872), clock 43, endpoint 53160938921 + 94143178827 z. -/
def route1012 : Chain :=
  ⟨⟨44702942129938, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44702942129938 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 4737136 (mod 8388608): B = 44705225928466 (mod 79164837199872), clock 43, endpoint 478472893418 + 847288609443 z. -/
def route1013 : Chain :=
  ⟨⟨44705225928466, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44705225928466 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 4737279 (mod 8388608): B = 44706575445778 (mod 79164837199872), clock 43, endpoint 53165259677 + 94143178827 z. -/
def route1014 : Chain :=
  ⟨⟨44706575445778, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44706575445778 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 4737502 (mod 8388608): B = 44708679937810 (mod 79164837199872), clock 43, endpoint 159503287043 + 282429536481 z. -/
def route1015 : Chain :=
  ⟨⟨44708679937810, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44708679937810 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 4737687 (mod 8388608): B = 44710425816850 (mod 79164837199872), clock 43, endpoint 159509515664 + 282429536481 z. -/
def route1016 : Chain :=
  ⟨⟨44710425816850, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44710425816850 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 4737871 (mod 8388608): B = 44712162258706 (mod 79164837199872), clock 43, endpoint 53171903540 + 94143178827 z. -/
def route1017 : Chain :=
  ⟨⟨44712162258706, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44712162258706 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 4737939 (mod 8388608): B = 44712803987218 (mod 79164837199872), clock 43, endpoint 53172666686 + 94143178827 z. -/
def route1018 : Chain :=
  ⟨⟨44712803987218, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44712803987218 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 4738036 (mod 8388608): B = 44713719394066 (mod 79164837199872), clock 43, endpoint 1435691392865 + 2541865828329 z. -/
def route1019 : Chain :=
  ⟨⟨44713719394066, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44713719394066 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 4738141 (mod 8388608): B = 44714710298386 (mod 79164837199872), clock 43, endpoint 17724977894 + 31381059609 z. -/
def route1020 : Chain :=
  ⟨⟨44714710298386, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44714710298386 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 4738450 (mod 8388608): B = 44717626388242 (mod 79164837199872), clock 43, endpoint 17726133836 + 31381059609 z. -/
def route1021 : Chain :=
  ⟨⟨44717626388242, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44717626388242 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 4738765 (mod 8388608): B = 44720599101202 (mod 79164837199872), clock 43, endpoint 17727312224 + 31381059609 z. -/
def route1022 : Chain :=
  ⟨⟨44720599101202, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44720599101202 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 4739166 (mod 8388608): B = 44724383411986 (mod 79164837199872), clock 43, endpoint 478677932903 + 847288609443 z. -/
def route1023 : Chain :=
  ⟨⟨44724383411986, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44724383411986 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 4739184 (mod 8388608): B = 44724553281298 (mod 79164837199872), clock 43, endpoint 159559916996 + 282429536481 z. -/
def route1024 : Chain :=
  ⟨⟨44724553281298, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44724553281298 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 4739634 (mod 8388608): B = 44728800014098 (mod 79164837199872), clock 43, endpoint 17730563078 + 31381059609 z. -/
def route1025 : Chain :=
  ⟨⟨44728800014098, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44728800014098 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 4739860 (mod 8388608): B = 44730932817682 (mod 79164837199872), clock 43, endpoint 1436244090437 + 2541865828329 z. -/
def route1026 : Chain :=
  ⟨⟨44730932817682, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44730932817682 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 4741110 (mod 8388608): B = 44742729297682 (mod 79164837199872), clock 43, endpoint 159624761996 + 282429536481 z. -/
def route1027 : Chain :=
  ⟨⟨44742729297682, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44742729297682 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 4741410 (mod 8388608): B = 44745560452882 (mod 79164837199872), clock 43, endpoint 17737206941 + 31381059609 z. -/
def route1028 : Chain :=
  ⟨⟨44745560452882, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44745560452882 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 4741620 (mod 8388608): B = 44747542261522 (mod 79164837199872), clock 43, endpoint 1436777395112 + 2541865828329 z. -/
def route1029 : Chain :=
  ⟨⟨44747542261522, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44747542261522 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 4741888 (mod 8388608): B = 44750071426834 (mod 79164837199872), clock 43, endpoint 159650955875 + 282429536481 z. -/
def route1030 : Chain :=
  ⟨⟨44750071426834, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44750071426834 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 4741907 (mod 8388608): B = 44750250733330 (mod 79164837199872), clock 43, endpoint 53217198524 + 94143178827 z. -/
def route1031 : Chain :=
  ⟨⟨44750250733330, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44750250733330 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 4741974 (mod 8388608): B = 44750883024658 (mod 79164837199872), clock 43, endpoint 4310653986227 + 7625597484987 z. -/
def route1032 : Chain :=
  ⟨⟨44750883024658, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44750883024658 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 4742123 (mod 8388608): B = 44752289165074 (mod 79164837199872), clock 43, endpoint 53219622638 + 94143178827 z. -/
def route1033 : Chain :=
  ⟨⟨44752289165074, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44752289165074 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 4742209 (mod 8388608): B = 44753100762898 (mod 79164837199872), clock 43, endpoint 17740195931 + 31381059609 z. -/
def route1034 : Chain :=
  ⟨⟨44753100762898, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44753100762898 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 4742276 (mod 8388608): B = 44753733054226 (mod 79164837199872), clock 43, endpoint 478992057437 + 847288609443 z. -/
def route1035 : Chain :=
  ⟨⟨44753733054226, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44753733054226 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 4742639 (mod 8388608): B = 44757158752018 (mod 79164837199872), clock 43, endpoint 479028722141 + 847288609443 z. -/
def route1036 : Chain :=
  ⟨⟨44757158752018, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44757158752018 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 4742729 (mod 8388608): B = 44758008098578 (mod 79164837199872), clock 43, endpoint 479037812555 + 847288609443 z. -/
def route1037 : Chain :=
  ⟨⟨44758008098578, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44758008098578 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 4742877 (mod 8388608): B = 44759404801810 (mod 79164837199872), clock 43, endpoint 17742694862 + 31381059609 z. -/
def route1038 : Chain :=
  ⟨⟨44759404801810, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44759404801810 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 4743056 (mod 8388608): B = 44761094057746 (mod 79164837199872), clock 43, endpoint 53230093454 + 94143178827 z. -/
def route1039 : Chain :=
  ⟨⟨44761094057746, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44761094057746 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 4743081 (mod 8388608): B = 44761329987346 (mod 79164837199872), clock 43, endpoint 17743458008 + 31381059609 z. -/
def route1040 : Chain :=
  ⟨⟨44761329987346, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44761329987346 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 4743088 (mod 8388608): B = 44761396047634 (mod 79164837199872), clock 43, endpoint 4311666659081 + 7625597484987 z. -/
def route1041 : Chain :=
  ⟨⟨44761396047634, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44761396047634 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 4743745 (mod 8388608): B = 44767596277522 (mod 79164837199872), clock 43, endpoint 159713477768 + 282429536481 z. -/
def route1042 : Chain :=
  ⟨⟨44767596277522, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44767596277522 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 4744135 (mod 8388608): B = 44771276779282 (mod 79164837199872), clock 43, endpoint 53242202792 + 94143178827 z. -/
def route1043 : Chain :=
  ⟨⟨44771276779282, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44771276779282 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 4744643 (mod 8388608): B = 44776070868754 (mod 79164837199872), clock 43, endpoint 479231135498 + 847288609443 z. -/
def route1044 : Chain :=
  ⟨⟨44776070868754, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44776070868754 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 4745075 (mod 8388608): B = 44780147732242 (mod 79164837199872), clock 43, endpoint 53252752169 + 94143178827 z. -/
def route1045 : Chain :=
  ⟨⟨44780147732242, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44780147732242 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 4745551 (mod 8388608): B = 44784639831826 (mod 79164837199872), clock 43, endpoint 17752698065 + 31381059609 z. -/
def route1046 : Chain :=
  ⟨⟨44784639831826, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44784639831826 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 4745560 (mod 8388608): B = 44784724766482 (mod 79164837199872), clock 43, endpoint 479323756784 + 847288609443 z. -/
def route1047 : Chain :=
  ⟨⟨44784724766482, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44784724766482 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 4745911 (mod 8388608): B = 44788037218066 (mod 79164837199872), clock 43, endpoint 53262134381 + 94143178827 z. -/
def route1048 : Chain :=
  ⟨⟨44788037218066, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44788037218066 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 4745927 (mod 8388608): B = 44788188213010 (mod 79164837199872), clock 43, endpoint 159786941834 + 282429536481 z. -/
def route1049 : Chain :=
  ⟨⟨44788188213010, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44788188213010 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 4746003 (mod 8388608): B = 44788905438994 (mod 79164837199872), clock 43, endpoint 17754388958 + 31381059609 z. -/
def route1050 : Chain :=
  ⟨⟨44788905438994, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44788905438994 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 4746153 (mod 8388608): B = 44790321016594 (mod 79164837199872), clock 43, endpoint 4314452873024 + 7625597484987 z. -/
def route1051 : Chain :=
  ⟨⟨44790321016594, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44790321016594 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 4746226 (mod 8388608): B = 44791009931026 (mod 79164837199872), clock 43, endpoint 53265669545 + 94143178827 z. -/
def route1052 : Chain :=
  ⟨⟨44791009931026, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44791009931026 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 4746729 (mod 8388608): B = 44795756834578 (mod 79164837199872), clock 43, endpoint 159813943751 + 282429536481 z. -/
def route1053 : Chain :=
  ⟨⟨44795756834578, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44795756834578 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 4746735 (mod 8388608): B = 44795813457682 (mod 79164837199872), clock 43, endpoint 17757127307 + 31381059609 z. -/
def route1054 : Chain :=
  ⟨⟨44795813457682, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44795813457682 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 4747283 (mod 8388608): B = 44800985034514 (mod 79164837199872), clock 43, endpoint 1438493363507 + 2541865828329 z. -/
def route1055 : Chain :=
  ⟨⟨44800985034514, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44800985034514 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 4747647 (mod 8388608): B = 44804420169490 (mod 79164837199872), clock 43, endpoint 159844851179 + 282429536481 z. -/
def route1056 : Chain :=
  ⟨⟨44804420169490, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44804420169490 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 4747895 (mod 8388608): B = 44806760591122 (mod 79164837199872), clock 43, endpoint 53284400300 + 94143178827 z. -/
def route1057 : Chain :=
  ⟨⟨44806760591122, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44806760591122 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 4748120 (mod 8388608): B = 44808883957522 (mod 79164837199872), clock 43, endpoint 159860776250 + 282429536481 z. -/
def route1058 : Chain :=
  ⟨⟨44808883957522, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44808883957522 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 4748200 (mod 8388608): B = 44809638932242 (mod 79164837199872), clock 43, endpoint 159863469707 + 282429536481 z. -/
def route1059 : Chain :=
  ⟨⟨44809638932242, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44809638932242 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 4748769 (mod 8388608): B = 44815008689938 (mod 79164837199872), clock 43, endpoint 53294208977 + 94143178827 z. -/
def route1060 : Chain :=
  ⟨⟨44815008689938, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44815008689938 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 4749353 (mod 8388608): B = 44820520005394 (mod 79164837199872), clock 43, endpoint 159902289170 + 282429536481 z. -/
def route1061 : Chain :=
  ⟨⟨44820520005394, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44820520005394 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 4749598 (mod 8388608): B = 44822832115474 (mod 79164837199872), clock 43, endpoint 479731613654 + 847288609443 z. -/
def route1062 : Chain :=
  ⟨⟨44822832115474, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44822832115474 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 4749790 (mod 8388608): B = 44824644054802 (mod 79164837199872), clock 43, endpoint 159917002184 + 282429536481 z. -/
def route1063 : Chain :=
  ⟨⟨44824644054802, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44824644054802 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 4750055 (mod 8388608): B = 44827144908562 (mod 79164837199872), clock 43, endpoint 53308641422 + 94143178827 z. -/
def route1064 : Chain :=
  ⟨⟨44827144908562, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44827144908562 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 4750080 (mod 8388608): B = 44827380838162 (mod 79164837199872), clock 43, endpoint 159926765969 + 282429536481 z. -/
def route1065 : Chain :=
  ⟨⟨44827380838162, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44827380838162 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 4750208 (mod 8388608): B = 44828588797714 (mod 79164837199872), clock 43, endpoint 159931075502 + 282429536481 z. -/
def route1066 : Chain :=
  ⟨⟨44828588797714, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44828588797714 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 4750219 (mod 8388608): B = 44828692606738 (mod 79164837199872), clock 43, endpoint 5923386884 + 10460353203 z. -/
def route1067 : Chain :=
  ⟨⟨44828692606738, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44828692606738 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 4750424 (mod 8388608): B = 44830627229458 (mod 79164837199872), clock 43, endpoint 17770927538 + 31381059609 z. -/
def route1068 : Chain :=
  ⟨⟨44830627229458, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44830627229458 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 4750459 (mod 8388608): B = 44830957530898 (mod 79164837199872), clock 43, endpoint 17771058470 + 31381059609 z. -/
def route1069 : Chain :=
  ⟨⟨44830957530898, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44830957530898 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 4750506 (mod 8388608): B = 44831401078546 (mod 79164837199872), clock 43, endpoint 17771234294 + 31381059609 z. -/
def route1070 : Chain :=
  ⟨⟨44831401078546, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44831401078546 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 4750703 (mod 8388608): B = 44833260203794 (mod 79164837199872), clock 43, endpoint 658221158 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨44833260203794, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44833260203794 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 4750923 (mod 8388608): B = 44835336384274 (mod 79164837199872), clock 43, endpoint 53318382761 + 94143178827 z. -/
def route1072 : Chain :=
  ⟨⟨44835336384274, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44835336384274 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 4751292 (mod 8388608): B = 44838818705170 (mod 79164837199872), clock 43, endpoint 479902715570 + 847288609443 z. -/
def route1073 : Chain :=
  ⟨⟨44838818705170, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44838818705170 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 4752400 (mod 8388608): B = 44849275105042 (mod 79164837199872), clock 43, endpoint 1440043886243 + 2541865828329 z. -/
def route1074 : Chain :=
  ⟨⟨44849275105042, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44849275105042 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 4752826 (mod 8388608): B = 44853295345426 (mod 79164837199872), clock 43, endpoint 5926637738 + 10460353203 z. -/
def route1075 : Chain :=
  ⟨⟨44853295345426, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44853295345426 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 4753347 (mod 8388608): B = 44858212118290 (mod 79164837199872), clock 43, endpoint 480110280173 + 847288609443 z. -/
def route1076 : Chain :=
  ⟨⟨44858212118290, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44858212118290 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 4753396 (mod 8388608): B = 44858674540306 (mod 79164837199872), clock 43, endpoint 480115229402 + 847288609443 z. -/
def route1077 : Chain :=
  ⟨⟨44858674540306, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44858674540306 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 4754737 (mod 8388608): B = 44871329804050 (mod 79164837199872), clock 43, endpoint 160083558893 + 282429536481 z. -/
def route1078 : Chain :=
  ⟨⟨44871329804050, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44871329804050 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 4755386 (mod 8388608): B = 44877454536466 (mod 79164837199872), clock 43, endpoint 53368469858 + 94143178827 z. -/
def route1079 : Chain :=
  ⟨⟨44877454536466, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44877454536466 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 4755824 (mod 8388608): B = 44881588023058 (mod 79164837199872), clock 43, endpoint 160120156250 + 282429536481 z. -/
def route1080 : Chain :=
  ⟨⟨44881588023058, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44881588023058 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 4755835 (mod 8388608): B = 44881691832082 (mod 79164837199872), clock 43, endpoint 53373508868 + 94143178827 z. -/
def route1081 : Chain :=
  ⟨⟨44881691832082, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44881691832082 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 4755859 (mod 8388608): B = 44881918324498 (mod 79164837199872), clock 43, endpoint 160121334638 + 282429536481 z. -/
def route1082 : Chain :=
  ⟨⟨44881918324498, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44881918324498 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 4755905 (mod 8388608): B = 44882352434962 (mod 79164837199872), clock 43, endpoint 160122883376 + 282429536481 z. -/
def route1083 : Chain :=
  ⟨⟨44882352434962, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44882352434962 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 4755918 (mod 8388608): B = 44882475118354 (mod 79164837199872), clock 43, endpoint 160123321064 + 282429536481 z. -/
def route1084 : Chain :=
  ⟨⟨44882475118354, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44882475118354 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 4755952 (mod 8388608): B = 44882795982610 (mod 79164837199872), clock 43, endpoint 160124465783 + 282429536481 z. -/
def route1085 : Chain :=
  ⟨⟨44882795982610, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44882795982610 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 4755963 (mod 8388608): B = 44882899791634 (mod 79164837199872), clock 43, endpoint 160124836133 + 282429536481 z. -/
def route1086 : Chain :=
  ⟨⟨44882899791634, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44882899791634 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 4756440 (mod 8388608): B = 44887401328402 (mod 79164837199872), clock 43, endpoint 160140895877 + 282429536481 z. -/
def route1087 : Chain :=
  ⟨⟨44887401328402, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44887401328402 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 4756650 (mod 8388608): B = 44889383137042 (mod 79164837199872), clock 43, endpoint 160147966205 + 282429536481 z. -/
def route1088 : Chain :=
  ⟨⟨44889383137042, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44889383137042 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 4757206 (mod 8388608): B = 44894630211346 (mod 79164837199872), clock 43, endpoint 480500057207 + 847288609443 z. -/
def route1089 : Chain :=
  ⟨⟨44894630211346, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44894630211346 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 4757321 (mod 8388608): B = 44895715487506 (mod 79164837199872), clock 43, endpoint 160170557582 + 282429536481 z. -/
def route1090 : Chain :=
  ⟨⟨44895715487506, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44895715487506 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 4757693 (mod 8388608): B = 44899226119954 (mod 79164837199872), clock 43, endpoint 160183082162 + 282429536481 z. -/
def route1091 : Chain :=
  ⟨⟨44899226119954, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44899226119954 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 4758193 (mod 8388608): B = 44903944711954 (mod 79164837199872), clock 43, endpoint 17799990698 + 31381059609 z. -/
def route1092 : Chain :=
  ⟨⟨44903944711954, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44903944711954 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 4758226 (mod 8388608): B = 44904256139026 (mod 79164837199872), clock 43, endpoint 160201027325 + 282429536481 z. -/
def route1093 : Chain :=
  ⟨⟨44904256139026, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44904256139026 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 4758305 (mod 8388608): B = 44905001676562 (mod 79164837199872), clock 43, endpoint 53401229039 + 94143178827 z. -/
def route1094 : Chain :=
  ⟨⟨44905001676562, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44905001676562 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 4758400 (mod 8388608): B = 44905898209042 (mod 79164837199872), clock 43, endpoint 160206885596 + 282429536481 z. -/
def route1095 : Chain :=
  ⟨⟨44905898209042, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44905898209042 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 4758607 (mod 8388608): B = 44907851706130 (mod 79164837199872), clock 43, endpoint 480641564756 + 847288609443 z. -/
def route1096 : Chain :=
  ⟨⟨44907851706130, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44907851706130 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 4758862 (mod 8388608): B = 44910258188050 (mod 79164837199872), clock 43, endpoint 53407480106 + 94143178827 z. -/
def route1097 : Chain :=
  ⟨⟨44910258188050, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44910258188050 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 4759177 (mod 8388608): B = 44913230901010 (mod 79164837199872), clock 43, endpoint 53411015270 + 94143178827 z. -/
def route1098 : Chain :=
  ⟨⟨44913230901010, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44913230901010 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 4759190 (mod 8388608): B = 44913353584402 (mod 79164837199872), clock 43, endpoint 160233483494 + 282429536481 z. -/
def route1099 : Chain :=
  ⟨⟨44913353584402, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44913353584402 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 4759346 (mod 8388608): B = 44914825785106 (mod 79164837199872), clock 43, endpoint 480716207210 + 847288609443 z. -/
def route1100 : Chain :=
  ⟨⟨44914825785106, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44914825785106 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 4759836 (mod 8388608): B = 44919450005266 (mod 79164837199872), clock 43, endpoint 480765699497 + 847288609443 z. -/
def route1101 : Chain :=
  ⟨⟨44919450005266, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44919450005266 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 4760007 (mod 8388608): B = 44921063763730 (mod 79164837199872), clock 43, endpoint 480782971298 + 847288609443 z. -/
def route1102 : Chain :=
  ⟨⟨44921063763730, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44921063763730 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 4760183 (mod 8388608): B = 44922724708114 (mod 79164837199872), clock 43, endpoint 53422305347 + 94143178827 z. -/
def route1103 : Chain :=
  ⟨⟨44922724708114, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44922724708114 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 4760384 (mod 8388608): B = 44924621582098 (mod 79164837199872), clock 43, endpoint 160273683353 + 282429536481 z. -/
def route1104 : Chain :=
  ⟨⟨44924621582098, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44924621582098 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 4760555 (mod 8388608): B = 44926235340562 (mod 79164837199872), clock 43, endpoint 17808826736 + 31381059609 z. -/
def route1105 : Chain :=
  ⟨⟨44926235340562, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44926235340562 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 4760617 (mod 8388608): B = 44926820445970 (mod 79164837199872), clock 43, endpoint 160281528050 + 282429536481 z. -/
def route1106 : Chain :=
  ⟨⟨44926820445970, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44926820445970 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 4760765 (mod 8388608): B = 44928217149202 (mod 79164837199872), clock 43, endpoint 17809612328 + 31381059609 z. -/
def route1107 : Chain :=
  ⟨⟨44928217149202, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44928217149202 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 4761055 (mod 8388608): B = 44930953932562 (mod 79164837199872), clock 43, endpoint 53432091578 + 94143178827 z. -/
def route1108 : Chain :=
  ⟨⟨44930953932562, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44930953932562 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 4761092 (mod 8388608): B = 44931303108370 (mod 79164837199872), clock 43, endpoint 160297520456 + 282429536481 z. -/
def route1109 : Chain :=
  ⟨⟨44931303108370, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44931303108370 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 4761437 (mod 8388608): B = 44934558936850 (mod 79164837199872), clock 43, endpoint 53436378665 + 94143178827 z. -/
def route1110 : Chain :=
  ⟨⟨44934558936850, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44934558936850 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 4761917 (mod 8388608): B = 44939088785170 (mod 79164837199872), clock 43, endpoint 17813921861 + 31381059609 z. -/
def route1111 : Chain :=
  ⟨⟨44939088785170, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44939088785170 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 4761975 (mod 8388608): B = 44939636141842 (mod 79164837199872), clock 43, endpoint 160327249499 + 282429536481 z. -/
def route1112 : Chain :=
  ⟨⟨44939636141842, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44939636141842 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 4762044 (mod 8388608): B = 44940287307538 (mod 79164837199872), clock 43, endpoint 160329572606 + 282429536481 z. -/
def route1113 : Chain :=
  ⟨⟨44940287307538, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44940287307538 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 4762226 (mod 8388608): B = 44942004875026 (mod 79164837199872), clock 43, endpoint 17815077803 + 31381059609 z. -/
def route1114 : Chain :=
  ⟨⟨44942004875026, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44942004875026 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 4762455 (mod 8388608): B = 44944165990162 (mod 79164837199872), clock 43, endpoint 481030230737 + 847288609443 z. -/
def route1115 : Chain :=
  ⟨⟨44944165990162, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44944165990162 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 4762726 (mod 8388608): B = 44946723467026 (mod 79164837199872), clock 43, endpoint 53450844779 + 94143178827 z. -/
def route1116 : Chain :=
  ⟨⟨44946723467026, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44946723467026 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 4763156 (mod 8388608): B = 44950781456146 (mod 79164837199872), clock 43, endpoint 481101035012 + 847288609443 z. -/
def route1117 : Chain :=
  ⟨⟨44950781456146, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44950781456146 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 4763158 (mod 8388608): B = 44950800330514 (mod 79164837199872), clock 43, endpoint 160367079008 + 282429536481 z. -/
def route1118 : Chain :=
  ⟨⟨44950800330514, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44950800330514 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 4763549 (mod 8388608): B = 44954490269458 (mod 79164837199872), clock 43, endpoint 5940009011 + 10460353203 z. -/
def route1119 : Chain :=
  ⟨⟨44954490269458, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44954490269458 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 4763598 (mod 8388608): B = 44954952691474 (mod 79164837199872), clock 43, endpoint 53460631010 + 94143178827 z. -/
def route1120 : Chain :=
  ⟨⟨44954952691474, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44954952691474 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 4763908 (mod 8388608): B = 44957878218514 (mod 79164837199872), clock 43, endpoint 53464110059 + 94143178827 z. -/
def route1121 : Chain :=
  ⟨⟨44957878218514, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44957878218514 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 4764283 (mod 8388608): B = 44961417162514 (mod 79164837199872), clock 43, endpoint 160404955760 + 282429536481 z. -/
def route1122 : Chain :=
  ⟨⟨44961417162514, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44961417162514 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 4764317 (mod 8388608): B = 44961738026770 (mod 79164837199872), clock 43, endpoint 17822900054 + 31381059609 z. -/
def route1123 : Chain :=
  ⟨⟨44961738026770, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44961738026770 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 4764631 (mod 8388608): B = 44964701302546 (mod 79164837199872), clock 43, endpoint 160416672302 + 282429536481 z. -/
def route1124 : Chain :=
  ⟨⟨44964701302546, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44964701302546 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 4764834 (mod 8388608): B = 44966617050898 (mod 79164837199872), clock 43, endpoint 481270520855 + 847288609443 z. -/
def route1125 : Chain :=
  ⟨⟨44966617050898, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44966617050898 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 4766647 (mod 8388608): B = 44983726665490 (mod 79164837199872), clock 43, endpoint 17831616383 + 31381059609 z. -/
def route1126 : Chain :=
  ⟨⟨44983726665490, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44983726665490 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 4766682 (mod 8388608): B = 44984056966930 (mod 79164837199872), clock 43, endpoint 17831747315 + 31381059609 z. -/
def route1127 : Chain :=
  ⟨⟨44984056966930, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44984056966930 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 4767022 (mod 8388608): B = 44987265609490 (mod 79164837199872), clock 43, endpoint 160497173027 + 282429536481 z. -/
def route1128 : Chain :=
  ⟨⟨44987265609490, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44987265609490 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 4767146 (mod 8388608): B = 44988435820306 (mod 79164837199872), clock 43, endpoint 53500449296 + 94143178827 z. -/
def route1129 : Chain :=
  ⟨⟨44988435820306, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44988435820306 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 4768171 (mod 8388608): B = 44998108933906 (mod 79164837199872), clock 43, endpoint 160535857817 + 282429536481 z. -/
def route1130 : Chain :=
  ⟨⟨44998108933906, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44998108933906 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 4768310 (mod 8388608): B = 44999420702482 (mod 79164837199872), clock 43, endpoint 160540537700 + 282429536481 z. -/
def route1131 : Chain :=
  ⟨⟨44999420702482, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44999420702482 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 4768466 (mod 8388608): B = 45000892903186 (mod 79164837199872), clock 43, endpoint 481637369828 + 847288609443 z. -/
def route1132 : Chain :=
  ⟨⟨45000892903186, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45000892903186 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 4768628 (mod 8388608): B = 45002421726994 (mod 79164837199872), clock 43, endpoint 481653732584 + 847288609443 z. -/
def route1133 : Chain :=
  ⟨⟨45002421726994, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45002421726994 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 4768818 (mod 8388608): B = 45004214791954 (mod 79164837199872), clock 43, endpoint 53519213720 + 94143178827 z. -/
def route1134 : Chain :=
  ⟨⟨45004214791954, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45004214791954 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 4769270 (mod 8388608): B = 45008480399122 (mod 79164837199872), clock 43, endpoint 53524286399 + 94143178827 z. -/
def route1135 : Chain :=
  ⟨⟨45008480399122, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45008480399122 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 4769582 (mod 8388608): B = 45011424800530 (mod 79164837199872), clock 43, endpoint 53527787894 + 94143178827 z. -/
def route1136 : Chain :=
  ⟨⟨45011424800530, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45011424800530 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 4770384 (mod 8388608): B = 45018993422098 (mod 79164837199872), clock 43, endpoint 53536788533 + 94143178827 z. -/
def route1137 : Chain :=
  ⟨⟨45018993422098, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45018993422098 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 4770559 (mod 8388608): B = 45020644929298 (mod 79164837199872), clock 43, endpoint 53538752513 + 94143178827 z. -/
def route1138 : Chain :=
  ⟨⟨45020644929298, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45020644929298 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 4770767 (mod 8388608): B = 45022607863570 (mod 79164837199872), clock 43, endpoint 5949009650 + 10460353203 z. -/
def route1139 : Chain :=
  ⟨⟨45022607863570, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45022607863570 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 4770771 (mod 8388608): B = 45022645612306 (mod 79164837199872), clock 43, endpoint 481870185599 + 847288609443 z. -/
def route1140 : Chain :=
  ⟨⟨45022645612306, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45022645612306 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 4770863 (mod 8388608): B = 45023513833234 (mod 79164837199872), clock 43, endpoint 5949129359 + 10460353203 z. -/
def route1141 : Chain :=
  ⟨⟨45023513833234, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45023513833234 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 4771004 (mod 8388608): B = 45024844476178 (mod 79164837199872), clock 43, endpoint 481893719687 + 847288609443 z. -/
def route1142 : Chain :=
  ⟨⟨45024844476178, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45024844476178 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 4771567 (mod 8388608): B = 45030157610770 (mod 79164837199872), clock 43, endpoint 53550065036 + 94143178827 z. -/
def route1143 : Chain :=
  ⟨⟨45030157610770, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45030157610770 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 4771826 (mod 8388608): B = 45032601841426 (mod 79164837199872), clock 43, endpoint 160658915177 + 282429536481 z. -/
def route1144 : Chain :=
  ⟨⟨45032601841426, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45032601841426 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 4771964 (mod 8388608): B = 45033904172818 (mod 79164837199872), clock 43, endpoint 1445972052521 + 2541865828329 z. -/
def route1145 : Chain :=
  ⟨⟨45033904172818, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45033904172818 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 4772302 (mod 8388608): B = 45037093941010 (mod 79164837199872), clock 43, endpoint 160674941252 + 282429536481 z. -/
def route1146 : Chain :=
  ⟨⟨45037093941010, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45037093941010 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 4772650 (mod 8388608): B = 45040378081042 (mod 79164837199872), clock 43, endpoint 53562219266 + 94143178827 z. -/
def route1147 : Chain :=
  ⟨⟨45040378081042, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45040378081042 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 4772880 (mod 8388608): B = 45042548633362 (mod 79164837199872), clock 43, endpoint 482083204454 + 847288609443 z. -/
def route1148 : Chain :=
  ⟨⟨45042548633362, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45042548633362 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 4772910 (mod 8388608): B = 45042831748882 (mod 79164837199872), clock 43, endpoint 482086234595 + 847288609443 z. -/
def route1149 : Chain :=
  ⟨⟨45042831748882, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45042831748882 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 4773239 (mod 8388608): B = 45045936582418 (mod 79164837199872), clock 43, endpoint 53568829460 + 94143178827 z. -/
def route1150 : Chain :=
  ⟨⟨45045936582418, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45045936582418 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 4773508 (mod 8388608): B = 45048475184914 (mod 79164837199872), clock 43, endpoint 160715545130 + 282429536481 z. -/
def route1151 : Chain :=
  ⟨⟨45048475184914, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45048475184914 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 4773705 (mod 8388608): B = 45050334310162 (mod 79164837199872), clock 43, endpoint 1446499599932 + 2541865828329 z. -/
def route1152 : Chain :=
  ⟨⟨45050334310162, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45050334310162 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 4773818 (mod 8388608): B = 45051400711954 (mod 79164837199872), clock 43, endpoint 17858442476 + 31381059609 z. -/
def route1153 : Chain :=
  ⟨⟨45051400711954, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45051400711954 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 4773945 (mod 8388608): B = 45052599234322 (mod 79164837199872), clock 43, endpoint 53576752715 + 94143178827 z. -/
def route1154 : Chain :=
  ⟨⟨45052599234322, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45052599234322 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 4774019 (mod 8388608): B = 45053297585938 (mod 79164837199872), clock 43, endpoint 160732749593 + 282429536481 z. -/
def route1155 : Chain :=
  ⟨⟨45053297585938, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45053297585938 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 4774263 (mod 8388608): B = 45055600258834 (mod 79164837199872), clock 43, endpoint 160740964640 + 282429536481 z. -/
def route1156 : Chain :=
  ⟨⟨45055600258834, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45055600258834 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 4774319 (mod 8388608): B = 45056128741138 (mod 79164837199872), clock 43, endpoint 5953438892 + 10460353203 z. -/
def route1157 : Chain :=
  ⟨⟨45056128741138, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45056128741138 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 4774448 (mod 8388608): B = 45057346137874 (mod 79164837199872), clock 43, endpoint 160747193261 + 282429536481 z. -/
def route1158 : Chain :=
  ⟨⟨45057346137874, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45057346137874 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 4774808 (mod 8388608): B = 45060743524114 (mod 79164837199872), clock 43, endpoint 53586437942 + 94143178827 z. -/
def route1159 : Chain :=
  ⟨⟨45060743524114, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45060743524114 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 4774908 (mod 8388608): B = 45061687242514 (mod 79164837199872), clock 43, endpoint 53587560215 + 94143178827 z. -/
def route1160 : Chain :=
  ⟨⟨45061687242514, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45061687242514 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 4775083 (mod 8388608): B = 45063338749714 (mod 79164837199872), clock 43, endpoint 53589524195 + 94143178827 z. -/
def route1161 : Chain :=
  ⟨⟨45063338749714, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45063338749714 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 4775187 (mod 8388608): B = 45064320216850 (mod 79164837199872), clock 43, endpoint 53590691360 + 94143178827 z. -/
def route1162 : Chain :=
  ⟨⟨45064320216850, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45064320216850 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 4775215 (mod 8388608): B = 45064584458002 (mod 79164837199872), clock 43, endpoint 5954556179 + 10460353203 z. -/
def route1163 : Chain :=
  ⟨⟨45064584458002, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45064584458002 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 4775594 (mod 8388608): B = 45068161150738 (mod 79164837199872), clock 43, endpoint 17865086339 + 31381059609 z. -/
def route1164 : Chain :=
  ⟨⟨45068161150738, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45068161150738 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 4775709 (mod 8388608): B = 45069246426898 (mod 79164837199872), clock 43, endpoint 53596549631 + 94143178827 z. -/
def route1165 : Chain :=
  ⟨⟨45069246426898, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45069246426898 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 4775879 (mod 8388608): B = 45070850748178 (mod 79164837199872), clock 43, endpoint 160795372490 + 282429536481 z. -/
def route1166 : Chain :=
  ⟨⟨45070850748178, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45070850748178 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 4776154 (mod 8388608): B = 45073445973778 (mod 79164837199872), clock 43, endpoint 17867181251 + 31381059609 z. -/
def route1167 : Chain :=
  ⟨⟨45073445973778, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45073445973778 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 4776242 (mod 8388608): B = 45074276445970 (mod 79164837199872), clock 43, endpoint 1447268346497 + 2541865828329 z. -/
def route1168 : Chain :=
  ⟨⟨45074276445970, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45074276445970 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 4776387 (mod 8388608): B = 45075644837650 (mod 79164837199872), clock 43, endpoint 482437427843 + 847288609443 z. -/
def route1169 : Chain :=
  ⟨⟨45075644837650, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45075644837650 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 4776479 (mod 8388608): B = 45076513058578 (mod 79164837199872), clock 43, endpoint 53605191143 + 94143178827 z. -/
def route1170 : Chain :=
  ⟨⟨45076513058578, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45076513058578 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 4777154 (mod 8388608): B = 45082883157778 (mod 79164837199872), clock 43, endpoint 160838299478 + 282429536481 z. -/
def route1171 : Chain :=
  ⟨⟨45082883157778, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45082883157778 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 4777171 (mod 8388608): B = 45083043589906 (mod 79164837199872), clock 43, endpoint 53612957279 + 94143178827 z. -/
def route1172 : Chain :=
  ⟨⟨45083043589906, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45083043589906 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 4777311 (mod 8388608): B = 45084364795666 (mod 79164837199872), clock 43, endpoint 53614528463 + 94143178827 z. -/
def route1173 : Chain :=
  ⟨⟨45084364795666, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45084364795666 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 4777915 (mod 8388608): B = 45090064854802 (mod 79164837199872), clock 43, endpoint 482591762984 + 847288609443 z. -/
def route1174 : Chain :=
  ⟨⟨45090064854802, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45090064854802 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 4777967 (mod 8388608): B = 45090555588370 (mod 79164837199872), clock 43, endpoint 5957987843 + 10460353203 z. -/
def route1175 : Chain :=
  ⟨⟨45090555588370, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45090555588370 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 4778236 (mod 8388608): B = 45093094190866 (mod 79164837199872), clock 43, endpoint 482624185484 + 847288609443 z. -/
def route1176 : Chain :=
  ⟨⟨45093094190866, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45093094190866 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 4778274 (mod 8388608): B = 45093452803858 (mod 79164837199872), clock 43, endpoint 17875111988 + 31381059609 z. -/
def route1177 : Chain :=
  ⟨⟨45093452803858, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45093452803858 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 4778285 (mod 8388608): B = 45093556612882 (mod 79164837199872), clock 43, endpoint 53625459413 + 94143178827 z. -/
def route1178 : Chain :=
  ⟨⟨45093556612882, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45093556612882 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 4778320 (mod 8388608): B = 45093886914322 (mod 79164837199872), clock 43, endpoint 53625852209 + 94143178827 z. -/
def route1179 : Chain :=
  ⟨⟨45093886914322, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45093886914322 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 4778494 (mod 8388608): B = 45095528984338 (mod 79164837199872), clock 43, endpoint 53627804966 + 94143178827 z. -/
def route1180 : Chain :=
  ⟨⟨45095528984338, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45095528984338 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 4778529 (mod 8388608): B = 45095859285778 (mod 79164837199872), clock 43, endpoint 53628197762 + 94143178827 z. -/
def route1181 : Chain :=
  ⟨⟨45095859285778, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45095859285778 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 4778719 (mod 8388608): B = 45097652350738 (mod 79164837199872), clock 43, endpoint 160890990248 + 282429536481 z. -/
def route1182 : Chain :=
  ⟨⟨45097652350738, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45097652350738 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 4778998 (mod 8388608): B = 45100285325074 (mod 79164837199872), clock 43, endpoint 482701151045 + 847288609443 z. -/
def route1183 : Chain :=
  ⟨⟨45100285325074, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45100285325074 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 4779206 (mod 8388608): B = 45102248259346 (mod 79164837199872), clock 43, endpoint 160907386673 + 282429536481 z. -/
def route1184 : Chain :=
  ⟨⟨45102248259346, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45102248259346 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 4779230 (mod 8388608): B = 45102474751762 (mod 79164837199872), clock 43, endpoint 482724584129 + 847288609443 z. -/
def route1185 : Chain :=
  ⟨⟨45102474751762, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45102474751762 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 4779423 (mod 8388608): B = 45104296128274 (mod 79164837199872), clock 43, endpoint 17879410298 + 31381059609 z. -/
def route1186 : Chain :=
  ⟨⟨45104296128274, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45104296128274 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 4779745 (mod 8388608): B = 45107334901522 (mod 79164837199872), clock 43, endpoint 4344989413835 + 7625597484987 z. -/
def route1187 : Chain :=
  ⟨⟨45107334901522, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45107334901522 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 4779818 (mod 8388608): B = 45108023815954 (mod 79164837199872), clock 43, endpoint 53642663876 + 94143178827 z. -/
def route1188 : Chain :=
  ⟨⟨45108023815954, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45108023815954 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 4780018 (mod 8388608): B = 45109911252754 (mod 79164837199872), clock 43, endpoint 160934725271 + 282429536481 z. -/
def route1189 : Chain :=
  ⟨⟨45109911252754, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45109911252754 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 4780077 (mod 8388608): B = 45110468046610 (mod 79164837199872), clock 43, endpoint 160936711697 + 282429536481 z. -/
def route1190 : Chain :=
  ⟨⟨45110468046610, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45110468046610 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 4780321 (mod 8388608): B = 45112770719506 (mod 79164837199872), clock 43, endpoint 160944926744 + 282429536481 z. -/
def route1191 : Chain :=
  ⟨⟨45112770719506, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45112770719506 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 4780366 (mod 8388608): B = 45113195392786 (mod 79164837199872), clock 43, endpoint 160946441813 + 282429536481 z. -/
def route1192 : Chain :=
  ⟨⟨45113195392786, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45113195392786 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 4780923 (mod 8388608): B = 45118451904274 (mod 79164837199872), clock 43, endpoint 160965195014 + 282429536481 z. -/
def route1193 : Chain :=
  ⟨⟨45118451904274, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45118451904274 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 4781000 (mod 8388608): B = 45119178567442 (mod 79164837199872), clock 43, endpoint 53655929156 + 94143178827 z. -/
def route1194 : Chain :=
  ⟨⟨45119178567442, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45119178567442 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 4781172 (mod 8388608): B = 45120801763090 (mod 79164837199872), clock 43, endpoint 482920735205 + 847288609443 z. -/
def route1195 : Chain :=
  ⟨⟨45120801763090, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45120801763090 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 4781279 (mod 8388608): B = 45121811541778 (mod 79164837199872), clock 43, endpoint 53659060301 + 94143178827 z. -/
def route1196 : Chain :=
  ⟨⟨45121811541778, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45121811541778 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 4782081 (mod 8388608): B = 45129380163346 (mod 79164837199872), clock 43, endpoint 53668060940 + 94143178827 z. -/
def route1197 : Chain :=
  ⟨⟨45129380163346, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45129380163346 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 4782211 (mod 8388608): B = 45130606997266 (mod 79164837199872), clock 43, endpoint 161008559687 + 282429536481 z. -/
def route1198 : Chain :=
  ⟨⟨45130606997266, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45130606997266 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 4782254 (mod 8388608): B = 45131012796178 (mod 79164837199872), clock 43, endpoint 53670002474 + 94143178827 z. -/
def route1199 : Chain :=
  ⟨⟨45131012796178, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45131012796178 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 4782351 (mod 8388608): B = 45131928203026 (mod 79164837199872), clock 43, endpoint 17890363694 + 31381059609 z. -/
def route1200 : Chain :=
  ⟨⟨45131928203026, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45131928203026 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 4782455 (mod 8388608): B = 45132909670162 (mod 79164837199872), clock 43, endpoint 161016774734 + 282429536481 z. -/
def route1201 : Chain :=
  ⟨⟨45132909670162, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45132909670162 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 4782638 (mod 8388608): B = 45134636674834 (mod 79164837199872), clock 43, endpoint 53674312007 + 94143178827 z. -/
def route1202 : Chain :=
  ⟨⟨45134636674834, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45134636674834 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 4783070 (mod 8388608): B = 45138713538322 (mod 79164837199872), clock 43, endpoint 161037480692 + 282429536481 z. -/
def route1203 : Chain :=
  ⟨⟨45138713538322, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45138713538322 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 4783278 (mod 8388608): B = 45140676472594 (mod 79164837199872), clock 43, endpoint 13044603178262 + 22876792454961 z. -/
def route1204 : Chain :=
  ⟨⟨45140676472594, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45140676472594 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 4784137 (mod 8388608): B = 45148783013650 (mod 79164837199872), clock 43, endpoint 53691134897 + 94143178827 z. -/
def route1205 : Chain :=
  ⟨⟨45148783013650, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45148783013650 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 4784265 (mod 8388608): B = 45149990973202 (mod 79164837199872), clock 43, endpoint 161077714220 + 282429536481 z. -/
def route1206 : Chain :=
  ⟨⟨45149990973202, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45149990973202 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 4784626 (mod 8388608): B = 45153397796626 (mod 79164837199872), clock 43, endpoint 483269605346 + 847288609443 z. -/
def route1207 : Chain :=
  ⟨⟨45153397796626, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45153397796626 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 4784830 (mod 8388608): B = 45155322982162 (mod 79164837199872), clock 43, endpoint 53698912256 + 94143178827 z. -/
def route1208 : Chain :=
  ⟨⟨45155322982162, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45155322982162 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 4785280 (mod 8388608): B = 45159569714962 (mod 79164837199872), clock 43, endpoint 483335662403 + 847288609443 z. -/
def route1209 : Chain :=
  ⟨⟨45159569714962, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45159569714962 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 4785426 (mod 8388608): B = 45160947543826 (mod 79164837199872), clock 43, endpoint 53705601011 + 94143178827 z. -/
def route1210 : Chain :=
  ⟨⟨45160947543826, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45160947543826 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 4785474 (mod 8388608): B = 45161400528658 (mod 79164837199872), clock 43, endpoint 161118419105 + 282429536481 z. -/
def route1211 : Chain :=
  ⟨⟨45161400528658, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45161400528658 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 4785518 (mod 8388608): B = 45161815764754 (mod 79164837199872), clock 43, endpoint 161119900505 + 282429536481 z. -/
def route1212 : Chain :=
  ⟨⟨45161815764754, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45161815764754 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 4785561 (mod 8388608): B = 45162221563666 (mod 79164837199872), clock 43, endpoint 53707116080 + 94143178827 z. -/
def route1213 : Chain :=
  ⟨⟨45162221563666, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45162221563666 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 4785663 (mod 8388608): B = 45163184156434 (mod 79164837199872), clock 43, endpoint 483374347193 + 847288609443 z. -/
def route1214 : Chain :=
  ⟨⟨45163184156434, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45163184156434 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 4785872 (mod 8388608): B = 45165156527890 (mod 79164837199872), clock 43, endpoint 483395457170 + 847288609443 z. -/
def route1215 : Chain :=
  ⟨⟨45165156527890, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45165156527890 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 4786236 (mod 8388608): B = 45168591662866 (mod 79164837199872), clock 43, endpoint 483432222869 + 847288609443 z. -/
def route1216 : Chain :=
  ⟨⟨45168591662866, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45168591662866 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 4786620 (mod 8388608): B = 45172215541522 (mod 79164837199872), clock 43, endpoint 1450413025994 + 2541865828329 z. -/
def route1217 : Chain :=
  ⟨⟨45172215541522, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45172215541522 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 4786658 (mod 8388608): B = 45172574154514 (mod 79164837199872), clock 43, endpoint 161158282283 + 282429536481 z. -/
def route1218 : Chain :=
  ⟨⟨45172574154514, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45172574154514 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 4786707 (mod 8388608): B = 45173036576530 (mod 79164837199872), clock 43, endpoint 483479796071 + 847288609443 z. -/
def route1219 : Chain :=
  ⟨⟨45173036576530, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45173036576530 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 4787143 (mod 8388608): B = 45177151188754 (mod 79164837199872), clock 43, endpoint 161174611370 + 282429536481 z. -/
def route1220 : Chain :=
  ⟨⟨45177151188754, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45177151188754 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 4787649 (mod 8388608): B = 45181926403858 (mod 79164837199872), clock 43, endpoint 53730549164 + 94143178827 z. -/
def route1221 : Chain :=
  ⟨⟨45181926403858, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45181926403858 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 4787791 (mod 8388608): B = 45183266483986 (mod 79164837199872), clock 43, endpoint 53732142794 + 94143178827 z. -/
def route1222 : Chain :=
  ⟨⟨45183266483986, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45183266483986 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 4788218 (mod 8388608): B = 45187296161554 (mod 79164837199872), clock 43, endpoint 53736934904 + 94143178827 z. -/
def route1223 : Chain :=
  ⟨⟨45187296161554, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45187296161554 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 4788299 (mod 8388608): B = 45188060573458 (mod 79164837199872), clock 43, endpoint 5970871550 + 10460353203 z. -/
def route1224 : Chain :=
  ⟨⟨45188060573458, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45188060573458 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 4788685 (mod 8388608): B = 45191703326482 (mod 79164837199872), clock 43, endpoint 17914058642 + 31381059609 z. -/
def route1225 : Chain :=
  ⟨⟨45191703326482, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45191703326482 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 4788863 (mod 8388608): B = 45193383145234 (mod 79164837199872), clock 43, endpoint 17914724525 + 31381059609 z. -/
def route1226 : Chain :=
  ⟨⟨45193383145234, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45193383145234 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 4789719 (mod 8388608): B = 45201461374738 (mod 79164837199872), clock 43, endpoint 161261340716 + 282429536481 z. -/
def route1227 : Chain :=
  ⟨⟨45201461374738, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45201461374738 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 4789761 (mod 8388608): B = 45201857736466 (mod 79164837199872), clock 43, endpoint 17918083865 + 31381059609 z. -/
def route1228 : Chain :=
  ⟨⟨45201857736466, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45201857736466 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 4790633 (mod 8388608): B = 45210086960914 (mod 79164837199872), clock 43, endpoint 17921345942 + 31381059609 z. -/
def route1229 : Chain :=
  ⟨⟨45210086960914, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45210086960914 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 4791006 (mod 8388608): B = 45213607030546 (mod 79164837199872), clock 43, endpoint 1451742045482 + 2541865828329 z. -/
def route1230 : Chain :=
  ⟨⟨45213607030546, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45213607030546 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 4791372 (mod 8388608): B = 45217061039890 (mod 79164837199872), clock 43, endpoint 483950982872 + 847288609443 z. -/
def route1231 : Chain :=
  ⟨⟨45217061039890, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45217061039890 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 4791618 (mod 8388608): B = 45219382587154 (mod 79164837199872), clock 43, endpoint 53775092225 + 94143178827 z. -/
def route1232 : Chain :=
  ⟨⟨45219382587154, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45219382587154 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 4791792 (mod 8388608): B = 45221024657170 (mod 79164837199872), clock 43, endpoint 53777044982 + 94143178827 z. -/
def route1233 : Chain :=
  ⟨⟨45221024657170, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45221024657170 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 4792662 (mod 8388608): B = 45229235007250 (mod 79164837199872), clock 43, endpoint 53786808767 + 94143178827 z. -/
def route1234 : Chain :=
  ⟨⟨45229235007250, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45229235007250 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 4792793 (mod 8388608): B = 45230471278354 (mod 79164837199872), clock 43, endpoint 1992158480 + 3486784401 z. -/
def route1235 : Chain :=
  ⟨⟨45230471278354, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45230471278354 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 4793003 (mod 8388608): B = 45232453086994 (mod 79164837199872), clock 43, endpoint 161371907165 + 282429536481 z. -/
def route1236 : Chain :=
  ⟨⟨45232453086994, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45232453086994 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 4794199 (mod 8388608): B = 45243739959058 (mod 79164837199872), clock 43, endpoint 484236523082 + 847288609443 z. -/
def route1237 : Chain :=
  ⟨⟨45243739959058, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45243739959058 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 4794429 (mod 8388608): B = 45245910511378 (mod 79164837199872), clock 43, endpoint 5978515484 + 10460353203 z. -/
def route1238 : Chain :=
  ⟨⟨45245910511378, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45245910511378 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 4794516 (mod 8388608): B = 45246731546386 (mod 79164837199872), clock 43, endpoint 484268541563 + 847288609443 z. -/
def route1239 : Chain :=
  ⟨⟨45246731546386, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45246731546386 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 4795254 (mod 8388608): B = 45253696188178 (mod 79164837199872), clock 43, endpoint 161447694338 + 282429536481 z. -/
def route1240 : Chain :=
  ⟨⟨45253696188178, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45253696188178 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 4795990 (mod 8388608): B = 45260641955602 (mod 79164837199872), clock 43, endpoint 484417422452 + 847288609443 z. -/
def route1241 : Chain :=
  ⟨⟨45260641955602, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45260641955602 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 4796039 (mod 8388608): B = 45261104377618 (mod 79164837199872), clock 43, endpoint 53824707965 + 94143178827 z. -/
def route1242 : Chain :=
  ⟨⟨45261104377618, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45261104377618 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 4796082 (mod 8388608): B = 45261510176530 (mod 79164837199872), clock 43, endpoint 53825190545 + 94143178827 z. -/
def route1243 : Chain :=
  ⟨⟨45261510176530, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45261510176530 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 4796385 (mod 8388608): B = 45264369643282 (mod 79164837199872), clock 43, endpoint 484457319299 + 847288609443 z. -/
def route1244 : Chain :=
  ⟨⟨45264369643282, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45264369643282 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 4797104 (mod 8388608): B = 45271154978578 (mod 79164837199872), clock 43, endpoint 484529941658 + 847288609443 z. -/
def route1245 : Chain :=
  ⟨⟨45271154978578, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45271154978578 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 4797351 (mod 8388608): B = 45273485963026 (mod 79164837199872), clock 43, endpoint 5982159134 + 10460353203 z. -/
def route1246 : Chain :=
  ⟨⟨45273485963026, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45273485963026 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 4797543 (mod 8388608): B = 45275297902354 (mod 79164837199872), clock 43, endpoint 53841586970 + 94143178827 z. -/
def route1247 : Chain :=
  ⟨⟨45275297902354, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45275297902354 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 4797917 (mod 8388608): B = 45278827409170 (mod 79164837199872), clock 43, endpoint 484612058459 + 847288609443 z. -/
def route1248 : Chain :=
  ⟨⟨45278827409170, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45278827409170 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 4798058 (mod 8388608): B = 45280158052114 (mod 79164837199872), clock 43, endpoint 53847366680 + 94143178827 z. -/
def route1249 : Chain :=
  ⟨⟨45280158052114, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45280158052114 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 4798145 (mod 8388608): B = 45280979087122 (mod 79164837199872), clock 43, endpoint 161545029176 + 282429536481 z. -/
def route1250 : Chain :=
  ⟨⟨45280979087122, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45280979087122 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 4798337 (mod 8388608): B = 45282791026450 (mod 79164837199872), clock 43, endpoint 53850497825 + 94143178827 z. -/
def route1251 : Chain :=
  ⟨⟨45282791026450, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45282791026450 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 4798526 (mod 8388608): B = 45284574654226 (mod 79164837199872), clock 43, endpoint 161557856768 + 282429536481 z. -/
def route1252 : Chain :=
  ⟨⟨45284574654226, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45284574654226 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 4798624 (mod 8388608): B = 45285499498258 (mod 79164837199872), clock 43, endpoint 484683468761 + 847288609443 z. -/
def route1253 : Chain :=
  ⟨⟨45285499498258, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45285499498258 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 4798894 (mod 8388608): B = 45288047537938 (mod 79164837199872), clock 43, endpoint 53856748892 + 94143178827 z. -/
def route1254 : Chain :=
  ⟨⟨45288047537938, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45288047537938 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 4799166 (mod 8388608): B = 45290614451986 (mod 79164837199872), clock 43, endpoint 17953267160 + 31381059609 z. -/
def route1255 : Chain :=
  ⟨⟨45290614451986, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45290614451986 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 4799719 (mod 8388608): B = 45295833214738 (mod 79164837199872), clock 43, endpoint 5985111962 + 10460353203 z. -/
def route1256 : Chain :=
  ⟨⟨45295833214738, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45295833214738 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 4800043 (mod 8388608): B = 45298890862354 (mod 79164837199872), clock 43, endpoint 53869643822 + 94143178827 z. -/
def route1257 : Chain :=
  ⟨⟨45298890862354, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45298890862354 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 4800456 (mod 8388608): B = 45302788419346 (mod 79164837199872), clock 43, endpoint 161622836441 + 282429536481 z. -/
def route1258 : Chain :=
  ⟨⟨45302788419346, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45302788419346 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 4800473 (mod 8388608): B = 45302948851474 (mod 79164837199872), clock 43, endpoint 17958156536 + 31381059609 z. -/
def route1259 : Chain :=
  ⟨⟨45302948851474, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45302948851474 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 4800530 (mod 8388608): B = 45303486770962 (mod 79164837199872), clock 43, endpoint 53875109297 + 94143178827 z. -/
def route1260 : Chain :=
  ⟨⟨45303486770962, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45303486770962 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 4800754 (mod 8388608): B = 45305600700178 (mod 79164837199872), clock 43, endpoint 161632869572 + 282429536481 z. -/
def route1261 : Chain :=
  ⟨⟨45305600700178, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45305600700178 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 4800916 (mod 8388608): B = 45307129523986 (mod 79164837199872), clock 43, endpoint 161638323824 + 282429536481 z. -/
def route1262 : Chain :=
  ⟨⟨45307129523986, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45307129523986 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 4800982 (mod 8388608): B = 45307752378130 (mod 79164837199872), clock 43, endpoint 53880181976 + 94143178827 z. -/
def route1263 : Chain :=
  ⟨⟨45307752378130, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45307752378130 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 4801005 (mod 8388608): B = 45307969433362 (mod 79164837199872), clock 43, endpoint 1995571856 + 3486784401 z. -/
def route1264 : Chain :=
  ⟨⟨45307969433362, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45307969433362 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 4801257 (mod 8388608): B = 45310347603730 (mod 79164837199872), clock 43, endpoint 17961089411 + 31381059609 z. -/
def route1265 : Chain :=
  ⟨⟨45310347603730, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45310347603730 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 4801600 (mod 8388608): B = 45313584557842 (mod 79164837199872), clock 43, endpoint 5987457515 + 10460353203 z. -/
def route1266 : Chain :=
  ⟨⟨45313584557842, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45313584557842 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 4802253 (mod 8388608): B = 45319747038994 (mod 79164837199872), clock 43, endpoint 161683338242 + 282429536481 z. -/
def route1267 : Chain :=
  ⟨⟨45319747038994, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45319747038994 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 4802547 (mod 8388608): B = 45322521571090 (mod 79164837199872), clock 43, endpoint 485079710096 + 847288609443 z. -/
def route1268 : Chain :=
  ⟨⟨45322521571090, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45322521571090 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 4802755 (mod 8388608): B = 45324484505362 (mod 79164837199872), clock 43, endpoint 485100719066 + 847288609443 z. -/
def route1269 : Chain :=
  ⟨⟨45324484505362, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45324484505362 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 4803794 (mod 8388608): B = 45334289739538 (mod 79164837199872), clock 43, endpoint 161735220974 + 282429536481 z. -/
def route1270 : Chain :=
  ⟨⟨45334289739538, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45334289739538 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 4803892 (mod 8388608): B = 45335214583570 (mod 79164837199872), clock 43, endpoint 485215561379 + 847288609443 z. -/
def route1271 : Chain :=
  ⟨⟨45335214583570, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45335214583570 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 4804394 (mod 8388608): B = 45339952049938 (mod 79164837199872), clock 43, endpoint 53918473970 + 94143178827 z. -/
def route1272 : Chain :=
  ⟨⟨45339952049938, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45339952049938 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 4804455 (mod 8388608): B = 45340527718162 (mod 79164837199872), clock 43, endpoint 5991017618 + 10460353203 z. -/
def route1273 : Chain :=
  ⟨⟨45340527718162, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45340527718162 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 4804560 (mod 8388608): B = 45341518622482 (mod 79164837199872), clock 43, endpoint 161761010834 + 282429536481 z. -/
def route1274 : Chain :=
  ⟨⟨45341518622482, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45341518622482 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 4805080 (mod 8388608): B = 45346425958162 (mod 79164837199872), clock 43, endpoint 17975390924 + 31381059609 z. -/
def route1275 : Chain :=
  ⟨⟨45346425958162, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45346425958162 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 4805180 (mod 8388608): B = 45347369676562 (mod 79164837199872), clock 43, endpoint 485345655398 + 847288609443 z. -/
def route1276 : Chain :=
  ⟨⟨45347369676562, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45347369676562 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 4805473 (mod 8388608): B = 45350134771474 (mod 79164837199872), clock 43, endpoint 53930583308 + 94143178827 z. -/
def route1277 : Chain :=
  ⟨⟨45350134771474, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45350134771474 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 4805604 (mod 8388608): B = 45351371042578 (mod 79164837199872), clock 43, endpoint 161796160460 + 282429536481 z. -/
def route1278 : Chain :=
  ⟨⟨45351371042578, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45351371042578 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 4805949 (mod 8388608): B = 45354626871058 (mod 79164837199872), clock 43, endpoint 17978641778 + 31381059609 z. -/
def route1279 : Chain :=
  ⟨⟨45354626871058, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45354626871058 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 4805962 (mod 8388608): B = 45354749554450 (mod 79164837199872), clock 43, endpoint 53936071229 + 94143178827 z. -/
def route1280 : Chain :=
  ⟨⟨45354749554450, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45354749554450 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 4806193 (mod 8388608): B = 45356929543954 (mod 79164837199872), clock 43, endpoint 5993184854 + 10460353203 z. -/
def route1281 : Chain :=
  ⟨⟨45356929543954, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45356929543954 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 4806399 (mod 8388608): B = 45358873603858 (mod 79164837199872), clock 43, endpoint 485468780096 + 847288609443 z. -/
def route1282 : Chain :=
  ⟨⟨45358873603858, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45358873603858 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 4806532 (mod 8388608): B = 45360128749330 (mod 79164837199872), clock 43, endpoint 1456446641150 + 2541865828329 z. -/
def route1283 : Chain :=
  ⟨⟨45360128749330, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45360128749330 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 4806586 (mod 8388608): B = 45360638357266 (mod 79164837199872), clock 43, endpoint 485487667973 + 847288609443 z. -/
def route1284 : Chain :=
  ⟨⟨45360638357266, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45360638357266 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 4806751 (mod 8388608): B = 45362195492626 (mod 79164837199872), clock 43, endpoint 17981641991 + 31381059609 z. -/
def route1285 : Chain :=
  ⟨⟨45362195492626, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45362195492626 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 4806785 (mod 8388608): B = 45362516356882 (mod 79164837199872), clock 43, endpoint 5993923061 + 10460353203 z. -/
def route1286 : Chain :=
  ⟨⟨45362516356882, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45362516356882 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 4806881 (mod 8388608): B = 45363422326546 (mod 79164837199872), clock 43, endpoint 161839154783 + 282429536481 z. -/
def route1287 : Chain :=
  ⟨⟨45363422326546, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45363422326546 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 4806935 (mod 8388608): B = 45363931934482 (mod 79164837199872), clock 43, endpoint 53946990956 + 94143178827 z. -/
def route1288 : Chain :=
  ⟨⟨45363931934482, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45363931934482 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 4807214 (mod 8388608): B = 45366564908818 (mod 79164837199872), clock 43, endpoint 53950122101 + 94143178827 z. -/
def route1289 : Chain :=
  ⟨⟨45366564908818, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45366564908818 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 4807294 (mod 8388608): B = 45367319883538 (mod 79164837199872), clock 43, endpoint 1456677537830 + 2541865828329 z. -/
def route1290 : Chain :=
  ⟨⟨45367319883538, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45367319883538 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 4807911 (mod 8388608): B = 45373142626066 (mod 79164837199872), clock 43, endpoint 53957944352 + 94143178827 z. -/
def route1291 : Chain :=
  ⟨⟨45373142626066, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45373142626066 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 4808168 (mod 8388608): B = 45375567982354 (mod 79164837199872), clock 43, endpoint 1456942372085 + 2541865828329 z. -/
def route1292 : Chain :=
  ⟨⟨45375567982354, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45375567982354 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 4808362 (mod 8388608): B = 45377398796050 (mod 79164837199872), clock 43, endpoint 485667052274 + 847288609443 z. -/
def route1293 : Chain :=
  ⟨⟨45377398796050, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45377398796050 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 4808989 (mod 8388608): B = 45383315910418 (mod 79164837199872), clock 43, endpoint 53970042467 + 94143178827 z. -/
def route1294 : Chain :=
  ⟨⟨45383315910418, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45383315910418 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 4809040 (mod 8388608): B = 45383797206802 (mod 79164837199872), clock 43, endpoint 161911844480 + 282429536481 z. -/
def route1295 : Chain :=
  ⟨⟨45383797206802, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45383797206802 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 4809120 (mod 8388608): B = 45384552181522 (mod 79164837199872), clock 43, endpoint 161914537937 + 282429536481 z. -/
def route1296 : Chain :=
  ⟨⟨45384552181522, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45384552181522 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 4809230 (mod 8388608): B = 45385590271762 (mod 79164837199872), clock 43, endpoint 485754724325 + 847288609443 z. -/
def route1297 : Chain :=
  ⟨⟨45385590271762, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45385590271762 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 4809248 (mod 8388608): B = 45385760141074 (mod 79164837199872), clock 43, endpoint 161918847470 + 282429536481 z. -/
def route1298 : Chain :=
  ⟨⟨45385760141074, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45385760141074 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 4809250 (mod 8388608): B = 45385779015442 (mod 79164837199872), clock 43, endpoint 161918914808 + 282429536481 z. -/
def route1299 : Chain :=
  ⟨⟨45385779015442, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45385779015442 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 4809302 (mod 8388608): B = 45386269749010 (mod 79164837199872), clock 43, endpoint 53973555185 + 94143178827 z. -/
def route1300 : Chain :=
  ⟨⟨45386269749010, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45386269749010 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 4809404 (mod 8388608): B = 45387232341778 (mod 79164837199872), clock 43, endpoint 485772299138 + 847288609443 z. -/
def route1301 : Chain :=
  ⟨⟨45387232341778, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45387232341778 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 4809479 (mod 8388608): B = 45387940130578 (mod 79164837199872), clock 43, endpoint 53975541611 + 94143178827 z. -/
def route1302 : Chain :=
  ⟨⟨45387940130578, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45387940130578 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 4809501 (mod 8388608): B = 45388147748626 (mod 79164837199872), clock 43, endpoint 17991929504 + 31381059609 z. -/
def route1303 : Chain :=
  ⟨⟨45388147748626, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45388147748626 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 4809807 (mod 8388608): B = 45391035526930 (mod 79164837199872), clock 43, endpoint 161937668009 + 282429536481 z. -/
def route1304 : Chain :=
  ⟨⟨45391035526930, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45391035526930 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 4809823 (mod 8388608): B = 45391186521874 (mod 79164837199872), clock 43, endpoint 4372331580893 + 7625597484987 z. -/
def route1305 : Chain :=
  ⟨⟨45391186521874, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45391186521874 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 4810036 (mod 8388608): B = 45393196642066 (mod 79164837199872), clock 43, endpoint 1457508402272 + 2541865828329 z. -/
def route1306 : Chain :=
  ⟨⟨45393196642066, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45393196642066 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 4810258 (mod 8388608): B = 45395291696914 (mod 79164837199872), clock 43, endpoint 161952852377 + 282429536481 z. -/
def route1307 : Chain :=
  ⟨⟨45395291696914, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45395291696914 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 4810270 (mod 8388608): B = 45395404943122 (mod 79164837199872), clock 43, endpoint 485859769184 + 847288609443 z. -/
def route1308 : Chain :=
  ⟨⟨45395404943122, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45395404943122 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 4810555 (mod 8388608): B = 45398094540562 (mod 79164837199872), clock 43, endpoint 53987617280 + 94143178827 z. -/
def route1309 : Chain :=
  ⟨⟨45398094540562, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45398094540562 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 4810653 (mod 8388608): B = 45399019384594 (mod 79164837199872), clock 43, endpoint 17996239037 + 31381059609 z. -/
def route1310 : Chain :=
  ⟨⟨45399019384594, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45399019384594 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 4811499 (mod 8388608): B = 45407003242258 (mod 79164837199872), clock 43, endpoint 161994634643 + 282429536481 z. -/
def route1311 : Chain :=
  ⟨⟨45407003242258, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45407003242258 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 4811511 (mod 8388608): B = 45407116488466 (mod 79164837199872), clock 43, endpoint 161995038662 + 282429536481 z. -/
def route1312 : Chain :=
  ⟨⟨45407116488466, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45407116488466 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 4811627 (mod 8388608): B = 45408211201810 (mod 79164837199872), clock 43, endpoint 161998944176 + 282429536481 z. -/
def route1313 : Chain :=
  ⟨⟨45408211201810, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45408211201810 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 4811737 (mod 8388608): B = 45409249292050 (mod 79164837199872), clock 43, endpoint 2000032688 + 3486784401 z. -/
def route1314 : Chain :=
  ⟨⟨45409249292050, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45409249292050 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 4812264 (mod 8388608): B = 45414222688018 (mod 79164837199872), clock 43, endpoint 1458183517508 + 2541865828329 z. -/
def route1315 : Chain :=
  ⟨⟨45414222688018, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45414222688018 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 4812270 (mod 8388608): B = 45414279311122 (mod 79164837199872), clock 43, endpoint 486061778531 + 847288609443 z. -/
def route1316 : Chain :=
  ⟨⟨45414279311122, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45414279311122 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 4812560 (mod 8388608): B = 45417016094482 (mod 79164837199872), clock 43, endpoint 486091069886 + 847288609443 z. -/
def route1317 : Chain :=
  ⟨⟨45417016094482, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45417016094482 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 4812624 (mod 8388608): B = 45417620074258 (mod 79164837199872), clock 43, endpoint 1458292602557 + 2541865828329 z. -/
def route1318 : Chain :=
  ⟨⟨45417620074258, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45417620074258 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 4812714 (mod 8388608): B = 45418469420818 (mod 79164837199872), clock 43, endpoint 54011847179 + 94143178827 z. -/
def route1319 : Chain :=
  ⟨⟨45418469420818, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45418469420818 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 4812868 (mod 8388608): B = 45419922747154 (mod 79164837199872), clock 43, endpoint 162040726442 + 282429536481 z. -/
def route1320 : Chain :=
  ⟨⟨45419922747154, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45419922747154 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 4813023 (mod 8388608): B = 45421385510674 (mod 79164837199872), clock 43, endpoint 162045945017 + 282429536481 z. -/
def route1321 : Chain :=
  ⟨⟨45421385510674, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45421385510674 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 4813184 (mod 8388608): B = 45422904897298 (mod 79164837199872), clock 43, endpoint 162051365603 + 282429536481 z. -/
def route1322 : Chain :=
  ⟨⟨45422904897298, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45422904897298 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 4813531 (mod 8388608): B = 45426179600146 (mod 79164837199872), clock 43, endpoint 162063048476 + 282429536481 z. -/
def route1323 : Chain :=
  ⟨⟨45426179600146, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45426179600146 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 4813642 (mod 8388608): B = 45427227127570 (mod 79164837199872), clock 43, endpoint 18007420628 + 31381059609 z. -/
def route1324 : Chain :=
  ⟨⟨45427227127570, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45427227127570 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 4813723 (mod 8388608): B = 45427991539474 (mod 79164837199872), clock 43, endpoint 54023170925 + 94143178827 z. -/
def route1325 : Chain :=
  ⟨⟨45427991539474, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45427991539474 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 4813776 (mod 8388608): B = 45428491710226 (mod 79164837199872), clock 43, endpoint 162071297192 + 282429536481 z. -/
def route1326 : Chain :=
  ⟨⟨45428491710226, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45428491710226 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 4813844 (mod 8388608): B = 45429133438738 (mod 79164837199872), clock 43, endpoint 486220759886 + 847288609443 z. -/
def route1327 : Chain :=
  ⟨⟨45429133438738, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45429133438738 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 4813890 (mod 8388608): B = 45429567549202 (mod 79164837199872), clock 43, endpoint 18008348375 + 31381059609 z. -/
def route1328 : Chain :=
  ⟨⟨45429567549202, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45429567549202 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 4814199 (mod 8388608): B = 45432483639058 (mod 79164837199872), clock 43, endpoint 18009504317 + 31381059609 z. -/
def route1329 : Chain :=
  ⟨⟨45432483639058, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45432483639058 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 4814212 (mod 8388608): B = 45432606322450 (mod 79164837199872), clock 43, endpoint 54028658846 + 94143178827 z. -/
def route1330 : Chain :=
  ⟨⟨45432606322450, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45432606322450 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 4814315 (mod 8388608): B = 45433578352402 (mod 79164837199872), clock 43, endpoint 54029814788 + 94143178827 z. -/
def route1331 : Chain :=
  ⟨⟨45433578352402, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45433578352402 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 4814610 (mod 8388608): B = 45436362321682 (mod 79164837199872), clock 43, endpoint 162099376490 + 282429536481 z. -/
def route1332 : Chain :=
  ⟨⟨45436362321682, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45436362321682 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 4814721 (mod 8388608): B = 45437409849106 (mod 79164837199872), clock 43, endpoint 18011457074 + 31381059609 z. -/
def route1333 : Chain :=
  ⟨⟨45437409849106, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45437409849106 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 4814974 (mod 8388608): B = 45439797456658 (mod 79164837199872), clock 43, endpoint 486334895168 + 847288609443 z. -/
def route1334 : Chain :=
  ⟨⟨45439797456658, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45439797456658 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 4815073 (mod 8388608): B = 45440731737874 (mod 79164837199872), clock 43, endpoint 162114964877 + 282429536481 z. -/
def route1335 : Chain :=
  ⟨⟨45440731737874, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45440731737874 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 4815629 (mod 8388608): B = 45445978812178 (mod 79164837199872), clock 43, endpoint 18014853824 + 31381059609 z. -/
def route1336 : Chain :=
  ⟨⟨45445978812178, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45445978812178 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 4815762 (mod 8388608): B = 45447233957650 (mod 79164837199872), clock 43, endpoint 162138162287 + 282429536481 z. -/
def route1337 : Chain :=
  ⟨⟨45447233957650, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45447233957650 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 4815883 (mod 8388608): B = 45448375856914 (mod 79164837199872), clock 43, endpoint 54047412047 + 94143178827 z. -/
def route1338 : Chain :=
  ⟨⟨45448375856914, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45448375856914 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 4816281 (mod 8388608): B = 45452131856146 (mod 79164837199872), clock 43, endpoint 162155636093 + 282429536481 z. -/
def route1339 : Chain :=
  ⟨⟨45452131856146, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45452131856146 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 4816308 (mod 8388608): B = 45452386660114 (mod 79164837199872), clock 43, endpoint 486469635401 + 847288609443 z. -/
def route1340 : Chain :=
  ⟨⟨45452386660114, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45452386660114 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 4816326 (mod 8388608): B = 45452556529426 (mod 79164837199872), clock 43, endpoint 162157151162 + 282429536481 z. -/
def route1341 : Chain :=
  ⟨⟨45452556529426, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45452556529426 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 4817044 (mod 8388608): B = 45459332427538 (mod 79164837199872), clock 43, endpoint 486543974840 + 847288609443 z. -/
def route1342 : Chain :=
  ⟨⟨45459332427538, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45459332427538 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 4818249 (mod 8388608): B = 45470704234258 (mod 79164837199872), clock 43, endpoint 54073965053 + 94143178827 z. -/
def route1343 : Chain :=
  ⟨⟨45470704234258, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45470704234258 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 4818343 (mod 8388608): B = 45471591329554 (mod 79164837199872), clock 43, endpoint 18025006664 + 31381059609 z. -/
def route1344 : Chain :=
  ⟨⟨45471591329554, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45471591329554 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 4818508 (mod 8388608): B = 45473148464914 (mod 79164837199872), clock 43, endpoint 162230615228 + 282429536481 z. -/
def route1345 : Chain :=
  ⟨⟨45473148464914, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45473148464914 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 4818544 (mod 8388608): B = 45473488203538 (mod 79164837199872), clock 43, endpoint 162231827285 + 282429536481 z. -/
def route1346 : Chain :=
  ⟨⟨45473488203538, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45473488203538 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 4818560 (mod 8388608): B = 45473639198482 (mod 79164837199872), clock 43, endpoint 486697097927 + 847288609443 z. -/
def route1347 : Chain :=
  ⟨⟨45473639198482, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45473639198482 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 4818578 (mod 8388608): B = 45473809067794 (mod 79164837199872), clock 43, endpoint 162232972004 + 282429536481 z. -/
def route1348 : Chain :=
  ⟨⟨45473809067794, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45473809067794 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 4818688 (mod 8388608): B = 45474847158034 (mod 79164837199872), clock 43, endpoint 486710026523 + 847288609443 z. -/
def route1349 : Chain :=
  ⟨⟨45474847158034, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45474847158034 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 4818738 (mod 8388608): B = 45475319017234 (mod 79164837199872), clock 43, endpoint 54079452974 + 94143178827 z. -/
def route1350 : Chain :=
  ⟨⟨45475319017234, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45475319017234 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 4819070 (mod 8388608): B = 45478452162322 (mod 79164837199872), clock 43, endpoint 486748610309 + 847288609443 z. -/
def route1351 : Chain :=
  ⟨⟨45478452162322, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45478452162322 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 4819142 (mod 8388608): B = 45479131639570 (mod 79164837199872), clock 43, endpoint 18027995654 + 31381059609 z. -/
def route1352 : Chain :=
  ⟨⟨45479131639570, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45479131639570 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 4819699 (mod 8388608): B = 45484388151058 (mod 79164837199872), clock 43, endpoint 18030079343 + 31381059609 z. -/
def route1353 : Chain :=
  ⟨⟨45484388151058, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45484388151058 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 4820178 (mod 8388608): B = 45488908562194 (mod 79164837199872), clock 43, endpoint 1460581570460 + 2541865828329 z. -/
def route1354 : Chain :=
  ⟨⟨45488908562194, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45488908562194 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 4820190 (mod 8388608): B = 45489021808402 (mod 79164837199872), clock 43, endpoint 162287245181 + 282429536481 z. -/
def route1355 : Chain :=
  ⟨⟨45489021808402, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45489021808402 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 4820199 (mod 8388608): B = 45489106743058 (mod 79164837199872), clock 43, endpoint 54095849399 + 94143178827 z. -/
def route1356 : Chain :=
  ⟨⟨45489106743058, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45489106743058 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 4820608 (mod 8388608): B = 45492966551314 (mod 79164837199872), clock 43, endpoint 162301318499 + 282429536481 z. -/
def route1357 : Chain :=
  ⟨⟨45492966551314, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45492966551314 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 4820689 (mod 8388608): B = 45493730963218 (mod 79164837199872), clock 43, endpoint 162304045625 + 282429536481 z. -/
def route1358 : Chain :=
  ⟨⟨45493730963218, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45493730963218 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 4820736 (mod 8388608): B = 45494174510866 (mod 79164837199872), clock 43, endpoint 162305628032 + 282429536481 z. -/
def route1359 : Chain :=
  ⟨⟨45494174510866, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45494174510866 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 4820782 (mod 8388608): B = 45494608621330 (mod 79164837199872), clock 43, endpoint 162307176770 + 282429536481 z. -/
def route1360 : Chain :=
  ⟨⟨45494608621330, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45494608621330 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 4820876 (mod 8388608): B = 45495495716626 (mod 79164837199872), clock 43, endpoint 486931024748 + 847288609443 z. -/
def route1361 : Chain :=
  ⟨⟨45495495716626, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45495495716626 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 4820991 (mod 8388608): B = 45496580992786 (mod 79164837199872), clock 43, endpoint 162314213429 + 282429536481 z. -/
def route1362 : Chain :=
  ⟨⟨45496580992786, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45496580992786 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 4821068 (mod 8388608): B = 45497307655954 (mod 79164837199872), clock 43, endpoint 54105601961 + 94143178827 z. -/
def route1363 : Chain :=
  ⟨⟨45497307655954, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45497307655954 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 4821298 (mod 8388608): B = 45499478208274 (mod 79164837199872), clock 43, endpoint 486973648721 + 847288609443 z. -/
def route1364 : Chain :=
  ⟨⟨45499478208274, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45499478208274 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 4821328 (mod 8388608): B = 45499761323794 (mod 79164837199872), clock 43, endpoint 162325559621 + 282429536481 z. -/
def route1365 : Chain :=
  ⟨⟨45499761323794, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45499761323794 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 4821384 (mod 8388608): B = 45500289806098 (mod 79164837199872), clock 43, endpoint 486982335122 + 847288609443 z. -/
def route1366 : Chain :=
  ⟨⟨45500289806098, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45500289806098 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 4821623 (mod 8388608): B = 45502545293074 (mod 79164837199872), clock 43, endpoint 487006475240 + 847288609443 z. -/
def route1367 : Chain :=
  ⟨⟨45502545293074, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45502545293074 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 4821896 (mod 8388608): B = 45505121644306 (mod 79164837199872), clock 43, endpoint 162344683172 + 282429536481 z. -/
def route1368 : Chain :=
  ⟨⟨45505121644306, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45505121644306 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 4821929 (mod 8388608): B = 45505433071378 (mod 79164837199872), clock 43, endpoint 6012807194 + 10460353203 z. -/
def route1369 : Chain :=
  ⟨⟨45505433071378, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45505433071378 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 4822788 (mod 8388608): B = 45513539612434 (mod 79164837199872), clock 43, endpoint 487124145683 + 847288609443 z. -/
def route1370 : Chain :=
  ⟨⟨45513539612434, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45513539612434 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 4822847 (mod 8388608): B = 45514096406290 (mod 79164837199872), clock 43, endpoint 54125567219 + 94143178827 z. -/
def route1371 : Chain :=
  ⟨⟨45514096406290, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45514096406290 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 4823054 (mod 8388608): B = 45516049903378 (mod 79164837199872), clock 43, endpoint 54127890326 + 94143178827 z. -/
def route1372 : Chain :=
  ⟨⟨45516049903378, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45516049903378 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 4823100 (mod 8388608): B = 45516484013842 (mod 79164837199872), clock 43, endpoint 487155659141 + 847288609443 z. -/
def route1373 : Chain :=
  ⟨⟨45516484013842, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45516484013842 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 4823227 (mod 8388608): B = 45517682536210 (mod 79164837199872), clock 43, endpoint 54129831860 + 94143178827 z. -/
def route1374 : Chain :=
  ⟨⟨45517682536210, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45517682536210 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 4824078 (mod 8388608): B = 45525713579794 (mod 79164837199872), clock 43, endpoint 162418147238 + 282429536481 z. -/
def route1375 : Chain :=
  ⟨⟨45525713579794, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45525713579794 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 4824287 (mod 8388608): B = 45527685951250 (mod 79164837199872), clock 43, endpoint 162425183897 + 282429536481 z. -/
def route1376 : Chain :=
  ⟨⟨45527685951250, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45527685951250 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 4824507 (mod 8388608): B = 45529762131730 (mod 79164837199872), clock 43, endpoint 162432590906 + 282429536481 z. -/
def route1377 : Chain :=
  ⟨⟨45529762131730, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45529762131730 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 4824820 (mod 8388608): B = 45532715970322 (mod 79164837199872), clock 43, endpoint 162443129060 + 282429536481 z. -/
def route1378 : Chain :=
  ⟨⟨45532715970322, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45532715970322 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 4824830 (mod 8388608): B = 45532810342162 (mod 79164837199872), clock 43, endpoint 54147821915 + 94143178827 z. -/
def route1379 : Chain :=
  ⟨⟨45532810342162, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45532810342162 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 4825784 (mod 8388608): B = 45541813415698 (mod 79164837199872), clock 43, endpoint 162475585229 + 282429536481 z. -/
def route1380 : Chain :=
  ⟨⟨45541813415698, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45541813415698 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 4825872 (mod 8388608): B = 45542643887890 (mod 79164837199872), clock 43, endpoint 54159516011 + 94143178827 z. -/
def route1381 : Chain :=
  ⟨⟨45542643887890, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45542643887890 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 4826236 (mod 8388608): B = 45546079022866 (mod 79164837199872), clock 43, endpoint 162490803266 + 282429536481 z. -/
def route1382 : Chain :=
  ⟨⟨45546079022866, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45546079022866 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 4826593 (mod 8388608): B = 45549448097554 (mod 79164837199872), clock 43, endpoint 18055869203 + 31381059609 z. -/
def route1383 : Chain :=
  ⟨⟨45549448097554, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45549448097554 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 4827091 (mod 8388608): B = 45554147815186 (mod 79164837199872), clock 43, endpoint 54173196533 + 94143178827 z. -/
def route1384 : Chain :=
  ⟨⟨45554147815186, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45554147815186 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 4827614 (mod 8388608): B = 45559083462418 (mod 79164837199872), clock 43, endpoint 487611594236 + 847288609443 z. -/
def route1385 : Chain :=
  ⟨⟨45559083462418, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45559083462418 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 4827707 (mod 8388608): B = 45559961120530 (mod 79164837199872), clock 43, endpoint 18060036581 + 31381059609 z. -/
def route1386 : Chain :=
  ⟨⟨45559961120530, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45559961120530 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 4827984 (mod 8388608): B = 45562575220498 (mod 79164837199872), clock 43, endpoint 18061072814 + 31381059609 z. -/
def route1387 : Chain :=
  ⟨⟨45562575220498, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45562575220498 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 4828067 (mod 8388608): B = 45563358506770 (mod 79164837199872), clock 43, endpoint 54184149929 + 94143178827 z. -/
def route1388 : Chain :=
  ⟨⟨45563358506770, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45563358506770 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 4828118 (mod 8388608): B = 45563839803154 (mod 79164837199872), clock 43, endpoint 162554166866 + 282429536481 z. -/
def route1389 : Chain :=
  ⟨⟨45563839803154, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45563839803154 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 4828272 (mod 8388608): B = 45565293129490 (mod 79164837199872), clock 43, endpoint 487678055312 + 847288609443 z. -/
def route1390 : Chain :=
  ⟨⟨45565293129490, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45565293129490 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 4828504 (mod 8388608): B = 45567482556178 (mod 79164837199872), clock 43, endpoint 487701488396 + 847288609443 z. -/
def route1391 : Chain :=
  ⟨⟨45567482556178, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45567482556178 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 4828856 (mod 8388608): B = 45570804444946 (mod 79164837199872), clock 43, endpoint 18064334891 + 31381059609 z. -/
def route1392 : Chain :=
  ⟨⟨45570804444946, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45570804444946 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 4828890 (mod 8388608): B = 45571125309202 (mod 79164837199872), clock 43, endpoint 6021487361 + 10460353203 z. -/
def route1393 : Chain :=
  ⟨⟨45571125309202, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45571125309202 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 4829057 (mod 8388608): B = 45572701318930 (mod 79164837199872), clock 43, endpoint 162585781328 + 282429536481 z. -/
def route1394 : Chain :=
  ⟨⟨45572701318930, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45572701318930 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 4829508 (mod 8388608): B = 45576957488914 (mod 79164837199872), clock 43, endpoint 162600965696 + 282429536481 z. -/
def route1395 : Chain :=
  ⟨⟨45576957488914, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45576957488914 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 4829520 (mod 8388608): B = 45577070735122 (mod 79164837199872), clock 43, endpoint 162601369715 + 282429536481 z. -/
def route1396 : Chain :=
  ⟨⟨45577070735122, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45577070735122 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 4829595 (mod 8388608): B = 45577778523922 (mod 79164837199872), clock 43, endpoint 487811684495 + 847288609443 z. -/
def route1397 : Chain :=
  ⟨⟨45577778523922, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45577778523922 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 4829648 (mod 8388608): B = 45578278694674 (mod 79164837199872), clock 43, endpoint 162605679248 + 282429536481 z. -/
def route1398 : Chain :=
  ⟨⟨45578278694674, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45578278694674 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 4830355 (mod 8388608): B = 45584950783762 (mod 79164837199872), clock 43, endpoint 162629482682 + 282429536481 z. -/
def route1399 : Chain :=
  ⟨⟨45584950783762, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45584950783762 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 4830537 (mod 8388608): B = 45586668351250 (mod 79164837199872), clock 43, endpoint 54211870100 + 94143178827 z. -/
def route1400 : Chain :=
  ⟨⟨45586668351250, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45586668351250 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 4830692 (mod 8388608): B = 45588131114770 (mod 79164837199872), clock 43, endpoint 162640828874 + 282429536481 z. -/
def route1401 : Chain :=
  ⟨⟨45588131114770, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45588131114770 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 4831356 (mod 8388608): B = 45594397404946 (mod 79164837199872), clock 43, endpoint 1463968661168 + 2541865828329 z. -/
def route1402 : Chain :=
  ⟨⟨45594397404946, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45594397404946 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 4831376 (mod 8388608): B = 45594586148626 (mod 79164837199872), clock 43, endpoint 162663857939 + 282429536481 z. -/
def route1403 : Chain :=
  ⟨⟨45594586148626, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45594586148626 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 4833035 (mod 8388608): B = 45610242436882 (mod 79164837199872), clock 43, endpoint 18079968170 + 31381059609 z. -/
def route1404 : Chain :=
  ⟨⟨45610242436882, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45610242436882 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 4833073 (mod 8388608): B = 45610601049874 (mod 79164837199872), clock 43, endpoint 18080110325 + 31381059609 z. -/
def route1405 : Chain :=
  ⟨⟨45610601049874, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45610601049874 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 4833252 (mod 8388608): B = 45612290305810 (mod 79164837199872), clock 43, endpoint 54242339843 + 94143178827 z. -/
def route1406 : Chain :=
  ⟨⟨45612290305810, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45612290305810 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 4833277 (mod 8388608): B = 45612526235410 (mod 79164837199872), clock 43, endpoint 18080873471 + 31381059609 z. -/
def route1407 : Chain :=
  ⟨⟨45612526235410, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45612526235410 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 4833360 (mod 8388608): B = 45613309521682 (mod 79164837199872), clock 43, endpoint 54243551900 + 94143178827 z. -/
def route1408 : Chain :=
  ⟨⟨45613309521682, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45613309521682 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 4834646 (mod 8388608): B = 45625445740306 (mod 79164837199872), clock 43, endpoint 54257984345 + 94143178827 z. -/
def route1409 : Chain :=
  ⟨⟨45625445740306, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45625445740306 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 4834738 (mod 8388608): B = 45626313961234 (mod 79164837199872), clock 43, endpoint 18086338946 + 31381059609 z. -/
def route1410 : Chain :=
  ⟨⟨45626313961234, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45626313961234 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 4834784 (mod 8388608): B = 45626748071698 (mod 79164837199872), clock 43, endpoint 54259533083 + 94143178827 z. -/
def route1411 : Chain :=
  ⟨⟨45626748071698, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45626748071698 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 4834823 (mod 8388608): B = 45627116121874 (mod 79164837199872), clock 43, endpoint 162779912309 + 282429536481 z. -/
def route1412 : Chain :=
  ⟨⟨45627116121874, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45627116121874 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 4835403 (mod 8388608): B = 45632589688594 (mod 79164837199872), clock 43, endpoint 18088826654 + 31381059609 z. -/
def route1413 : Chain :=
  ⟨⟨45632589688594, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45632589688594 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 4835460 (mod 8388608): B = 45633127608082 (mod 79164837199872), clock 43, endpoint 1465212230705 + 2541865828329 z. -/
def route1414 : Chain :=
  ⟨⟨45633127608082, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45633127608082 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 4835481 (mod 8388608): B = 45633325788946 (mod 79164837199872), clock 43, endpoint 54267355334 + 94143178827 z. -/
def route1415 : Chain :=
  ⟨⟨45633325788946, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45633325788946 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 4835645 (mod 8388608): B = 45634873487122 (mod 79164837199872), clock 43, endpoint 18089731955 + 31381059609 z. -/
def route1416 : Chain :=
  ⟨⟨45634873487122, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45634873487122 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 4836279 (mod 8388608): B = 45640856661778 (mod 79164837199872), clock 43, endpoint 488486799731 + 847288609443 z. -/
def route1417 : Chain :=
  ⟨⟨45640856661778, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45640856661778 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 4836580 (mod 8388608): B = 45643697254162 (mod 79164837199872), clock 43, endpoint 488517202136 + 847288609443 z. -/
def route1418 : Chain :=
  ⟨⟨45643697254162, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45643697254162 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 4837065 (mod 8388608): B = 45648274288402 (mod 79164837199872), clock 43, endpoint 162855396470 + 282429536481 z. -/
def route1419 : Chain :=
  ⟨⟨45648274288402, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45648274288402 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 4837116 (mod 8388608): B = 45648755584786 (mod 79164837199872), clock 43, endpoint 54285704516 + 94143178827 z. -/
def route1420 : Chain :=
  ⟨⟨45648755584786, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45648755584786 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 4837307 (mod 8388608): B = 45650558086930 (mod 79164837199872), clock 43, endpoint 488590632533 + 847288609443 z. -/
def route1421 : Chain :=
  ⟨⟨45650558086930, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45650558086930 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 4837358 (mod 8388608): B = 45651039383314 (mod 79164837199872), clock 43, endpoint 488595783773 + 847288609443 z. -/
def route1422 : Chain :=
  ⟨⟨45651039383314, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45651039383314 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 4837375 (mod 8388608): B = 45651199815442 (mod 79164837199872), clock 43, endpoint 1465792502555 + 2541865828329 z. -/
def route1423 : Chain :=
  ⟨⟨45651199815442, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45651199815442 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 4837501 (mod 8388608): B = 45652388900626 (mod 79164837199872), clock 43, endpoint 54290025272 + 94143178827 z. -/
def route1424 : Chain :=
  ⟨⟨45652388900626, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45652388900626 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 4837569 (mod 8388608): B = 45653030629138 (mod 79164837199872), clock 43, endpoint 54290788418 + 94143178827 z. -/
def route1425 : Chain :=
  ⟨⟨45653030629138, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45653030629138 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 4837698 (mod 8388608): B = 45654248025874 (mod 79164837199872), clock 43, endpoint 18097412051 + 31381059609 z. -/
def route1426 : Chain :=
  ⟨⟨45654248025874, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45654248025874 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 4837837 (mod 8388608): B = 45655559794450 (mod 79164837199872), clock 43, endpoint 6032644013 + 10460353203 z. -/
def route1427 : Chain :=
  ⟨⟨45655559794450, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45655559794450 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 4838234 (mod 8388608): B = 45659306356498 (mod 79164837199872), clock 43, endpoint 162894754622 + 282429536481 z. -/
def route1428 : Chain :=
  ⟨⟨45659306356498, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45659306356498 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 4838370 (mod 8388608): B = 45660589813522 (mod 79164837199872), clock 43, endpoint 54299777834 + 94143178827 z. -/
def route1429 : Chain :=
  ⟨⟨45660589813522, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45660589813522 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 4838628 (mod 8388608): B = 45663024606994 (mod 79164837199872), clock 43, endpoint 1466172179120 + 2541865828329 z. -/
def route1430 : Chain :=
  ⟨⟨45663024606994, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45663024606994 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 4838749 (mod 8388608): B = 45664166506258 (mod 79164837199872), clock 43, endpoint 162912093758 + 282429536481 z. -/
def route1431 : Chain :=
  ⟨⟨45664166506258, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45664166506258 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 4838814 (mod 8388608): B = 45664779923218 (mod 79164837199872), clock 43, endpoint 162914282192 + 282429536481 z. -/
def route1432 : Chain :=
  ⟨⟨45664779923218, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45664779923218 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 4839137 (mod 8388608): B = 45667828133650 (mod 79164837199872), clock 43, endpoint 54308385677 + 94143178827 z. -/
def route1433 : Chain :=
  ⟨⟨45667828133650, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45667828133650 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 4839240 (mod 8388608): B = 45668800163602 (mod 79164837199872), clock 43, endpoint 54309541619 + 94143178827 z. -/
def route1434 : Chain :=
  ⟨⟨45668800163602, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45668800163602 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 4839261 (mod 8388608): B = 45668998344466 (mod 79164837199872), clock 43, endpoint 488787995666 + 847288609443 z. -/
def route1435 : Chain :=
  ⟨⟨45668998344466, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45668998344466 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 4839264 (mod 8388608): B = 45669026656018 (mod 79164837199872), clock 43, endpoint 18103270322 + 31381059609 z. -/
def route1436 : Chain :=
  ⟨⟨45669026656018, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45669026656018 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 4839275 (mod 8388608): B = 45669130465042 (mod 79164837199872), clock 43, endpoint 54309934415 + 94143178827 z. -/
def route1437 : Chain :=
  ⟨⟨45669130465042, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45669130465042 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 4839406 (mod 8388608): B = 45670366736146 (mod 79164837199872), clock 43, endpoint 162934213781 + 282429536481 z. -/
def route1438 : Chain :=
  ⟨⟨45670366736146, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45670366736146 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 4839743 (mod 8388608): B = 45673547067154 (mod 79164837199872), clock 43, endpoint 162945559973 + 282429536481 z. -/
def route1439 : Chain :=
  ⟨⟨45673547067154, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45673547067154 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 4839891 (mod 8388608): B = 45674943770386 (mod 79164837199872), clock 43, endpoint 488851628609 + 847288609443 z. -/
def route1440 : Chain :=
  ⟨⟨45674943770386, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45674943770386 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 4840648 (mod 8388608): B = 45682087718674 (mod 79164837199872), clock 43, endpoint 162976029716 + 282429536481 z. -/
def route1441 : Chain :=
  ⟨⟨45682087718674, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45682087718674 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 4840946 (mod 8388608): B = 45684899999506 (mod 79164837199872), clock 43, endpoint 54328687616 + 94143178827 z. -/
def route1442 : Chain :=
  ⟨⟨45684899999506, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45684899999506 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 4841286 (mod 8388608): B = 45688108642066 (mod 79164837199872), clock 43, endpoint 162997510043 + 282429536481 z. -/
def route1443 : Chain :=
  ⟨⟨45688108642066, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45688108642066 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 4841448 (mod 8388608): B = 45689637465874 (mod 79164837199872), clock 43, endpoint 1467026678657 + 2541865828329 z. -/
def route1444 : Chain :=
  ⟨⟨45689637465874, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45689637465874 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 4841764 (mod 8388608): B = 45692619616018 (mod 79164837199872), clock 43, endpoint 489040810361 + 847288609443 z. -/
def route1445 : Chain :=
  ⟨⟨45692619616018, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45692619616018 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 4841944 (mod 8388608): B = 45694318309138 (mod 79164837199872), clock 43, endpoint 18113295971 + 31381059609 z. -/
def route1446 : Chain :=
  ⟨⟨45694318309138, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45694318309138 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 4842017 (mod 8388608): B = 45695007223570 (mod 79164837199872), clock 43, endpoint 163022121515 + 282429536481 z. -/
def route1447 : Chain :=
  ⟨⟨45695007223570, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45695007223570 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 4842025 (mod 8388608): B = 45695082721042 (mod 79164837199872), clock 43, endpoint 54340796954 + 94143178827 z. -/
def route1448 : Chain :=
  ⟨⟨45695082721042, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45695082721042 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 4842156 (mod 8388608): B = 45696318992146 (mod 79164837199872), clock 43, endpoint 163026801398 + 282429536481 z. -/
def route1449 : Chain :=
  ⟨⟨45696318992146, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45696318992146 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 4842445 (mod 8388608): B = 45699046338322 (mod 79164837199872), clock 43, endpoint 54345510506 + 94143178827 z. -/
def route1450 : Chain :=
  ⟨⟨45699046338322, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45699046338322 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 4842672 (mod 8388608): B = 45701188579090 (mod 79164837199872), clock 43, endpoint 489132522605 + 847288609443 z. -/
def route1451 : Chain :=
  ⟨⟨45701188579090, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45701188579090 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 4842721 (mod 8388608): B = 45701651001106 (mod 79164837199872), clock 43, endpoint 54348607982 + 94143178827 z. -/
def route1452 : Chain :=
  ⟨⟨45701651001106, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45701651001106 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 4842724 (mod 8388608): B = 45701679312658 (mod 79164837199872), clock 43, endpoint 1467413324543 + 2541865828329 z. -/
def route1453 : Chain :=
  ⟨⟨45701679312658, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45701679312658 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 4843002 (mod 8388608): B = 45704302849810 (mod 79164837199872), clock 43, endpoint 6039084620 + 10460353203 z. -/
def route1454 : Chain :=
  ⟨⟨45704302849810, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45704302849810 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 4843375 (mod 8388608): B = 45707822919442 (mod 79164837199872), clock 43, endpoint 6039549740 + 10460353203 z. -/
def route1455 : Chain :=
  ⟨⟨45707822919442, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45707822919442 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 4843453 (mod 8388608): B = 45708559019794 (mod 79164837199872), clock 43, endpoint 489211407263 + 847288609443 z. -/
def route1456 : Chain :=
  ⟨⟨45708559019794, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45708559019794 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 4843479 (mod 8388608): B = 45708804386578 (mod 79164837199872), clock 43, endpoint 163071344459 + 282429536481 z. -/
def route1457 : Chain :=
  ⟨⟨45708804386578, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45708804386578 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 4844148 (mod 8388608): B = 45715117862674 (mod 79164837199872), clock 43, endpoint 54364622834 + 94143178827 z. -/
def route1458 : Chain :=
  ⟨⟨45715117862674, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45715117862674 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 4844163 (mod 8388608): B = 45715259420434 (mod 79164837199872), clock 43, endpoint 1467849361718 + 2541865828329 z. -/
def route1459 : Chain :=
  ⟨⟨45715259420434, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45715259420434 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 4844691 (mod 8388608): B = 45720242253586 (mod 79164837199872), clock 43, endpoint 489336451040 + 847288609443 z. -/
def route1460 : Chain :=
  ⟨⟨45720242253586, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45720242253586 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 4844976 (mod 8388608): B = 45722931851026 (mod 79164837199872), clock 43, endpoint 163121745791 + 282429536481 z. -/
def route1461 : Chain :=
  ⟨⟨45722931851026, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45722931851026 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 4845264 (mod 8388608): B = 45725649760018 (mod 79164837199872), clock 43, endpoint 54377147414 + 94143178827 z. -/
def route1462 : Chain :=
  ⟨⟨45725649760018, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45725649760018 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 4845782 (mod 8388608): B = 45730538221330 (mod 79164837199872), clock 43, endpoint 489446647139 + 847288609443 z. -/
def route1463 : Chain :=
  ⟨⟨45730538221330, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45730538221330 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 4846343 (mod 8388608): B = 45735832481554 (mod 79164837199872), clock 43, endpoint 54389256752 + 94143178827 z. -/
def route1464 : Chain :=
  ⟨⟨45735832481554, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45735832481554 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 4846739 (mod 8388608): B = 45739569606418 (mod 79164837199872), clock 43, endpoint 1468629925832 + 2541865828329 z. -/
def route1465 : Chain :=
  ⟨⟨45739569606418, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45739569606418 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 4846823 (mod 8388608): B = 45740362329874 (mod 79164837199872), clock 43, endpoint 18131547890 + 31381059609 z. -/
def route1466 : Chain :=
  ⟨⟨45740362329874, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45740362329874 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 4846927 (mod 8388608): B = 45741343797010 (mod 79164837199872), clock 43, endpoint 6043978982 + 10460353203 z. -/
def route1467 : Chain :=
  ⟨⟨45741343797010, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45741343797010 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 4847070 (mod 8388608): B = 45742693314322 (mod 79164837199872), clock 43, endpoint 489576741158 + 847288609443 z. -/
def route1468 : Chain :=
  ⟨⟨45742693314322, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45742693314322 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 4847204 (mod 8388608): B = 45743957896978 (mod 79164837199872), clock 43, endpoint 163196758595 + 282429536481 z. -/
def route1469 : Chain :=
  ⟨⟨45743957896978, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45743957896978 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 4847807 (mod 8388608): B = 45749648518930 (mod 79164837199872), clock 43, endpoint 54405686846 + 94143178827 z. -/
def route1470 : Chain :=
  ⟨⟨45749648518930, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45749648518930 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 4847889 (mod 8388608): B = 45750422368018 (mod 79164837199872), clock 43, endpoint 163219821329 + 282429536481 z. -/
def route1471 : Chain :=
  ⟨⟨45750422368018, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45750422368018 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 4848046 (mod 8388608): B = 45751904005906 (mod 79164837199872), clock 43, endpoint 489675321722 + 847288609443 z. -/
def route1472 : Chain :=
  ⟨⟨45751904005906, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45751904005906 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 4848106 (mod 8388608): B = 45752470236946 (mod 79164837199872), clock 43, endpoint 18136347482 + 31381059609 z. -/
def route1473 : Chain :=
  ⟨⟨45752470236946, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45752470236946 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 4848259 (mod 8388608): B = 45753914126098 (mod 79164837199872), clock 43, endpoint 1469090507141 + 2541865828329 z. -/
def route1474 : Chain :=
  ⟨⟨45753914126098, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45753914126098 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 4848899 (mod 8388608): B = 45759953923858 (mod 79164837199872), clock 43, endpoint 163253826236 + 282429536481 z. -/
def route1475 : Chain :=
  ⟨⟨45759953923858, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45759953923858 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 4849188 (mod 8388608): B = 45762681270034 (mod 79164837199872), clock 43, endpoint 163263556352 + 282429536481 z. -/
def route1476 : Chain :=
  ⟨⟨45762681270034, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45762681270034 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 4849231 (mod 8388608): B = 45763087068946 (mod 79164837199872), clock 43, endpoint 54421668029 + 94143178827 z. -/
def route1477 : Chain :=
  ⟨⟨45763087068946, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45763087068946 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 4850516 (mod 8388608): B = 45775213850386 (mod 79164837199872), clock 43, endpoint 489924803261 + 847288609443 z. -/
def route1478 : Chain :=
  ⟨⟨45775213850386, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45775213850386 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 4850729 (mod 8388608): B = 45777223970578 (mod 79164837199872), clock 43, endpoint 54438479696 + 94143178827 z. -/
def route1479 : Chain :=
  ⟨⟨45777223970578, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45777223970578 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 4850795 (mod 8388608): B = 45777846824722 (mod 79164837199872), clock 43, endpoint 489952983566 + 847288609443 z. -/
def route1480 : Chain :=
  ⟨⟨45777846824722, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45777846824722 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 4851251 (mod 8388608): B = 45782150180626 (mod 79164837199872), clock 43, endpoint 54444337967 + 94143178827 z. -/
def route1481 : Chain :=
  ⟨⟨45782150180626, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45782150180626 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 4851865 (mod 8388608): B = 45787944611602 (mod 79164837199872), clock 43, endpoint 18150409577 + 31381059609 z. -/
def route1482 : Chain :=
  ⟨⟨45787944611602, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45787944611602 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 4851880 (mod 8388608): B = 45788086169362 (mod 79164837199872), clock 43, endpoint 163354191212 + 282429536481 z. -/
def route1483 : Chain :=
  ⟨⟨45788086169362, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45788086169362 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 4851997 (mod 8388608): B = 45789190319890 (mod 79164837199872), clock 43, endpoint 163358130395 + 282429536481 z. -/
def route1484 : Chain :=
  ⟨⟨45789190319890, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45789190319890 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 4852906 (mod 8388608): B = 45797768720146 (mod 79164837199872), clock 43, endpoint 163388734814 + 282429536481 z. -/
def route1485 : Chain :=
  ⟨⟨45797768720146, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45797768720146 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 4853011 (mod 8388608): B = 45798759624466 (mod 79164837199872), clock 43, endpoint 490176809921 + 847288609443 z. -/
def route1486 : Chain :=
  ⟨⟨45798759624466, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45798759624466 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 4853048 (mod 8388608): B = 45799108800274 (mod 79164837199872), clock 43, endpoint 6051611693 + 10460353203 z. -/
def route1487 : Chain :=
  ⟨⟨45799108800274, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45799108800274 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 4853831 (mod 8388608): B = 45806498115346 (mod 79164837199872), clock 43, endpoint 490259633753 + 847288609443 z. -/
def route1488 : Chain :=
  ⟨⟨45806498115346, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45806498115346 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 4853965 (mod 8388608): B = 45807762698002 (mod 79164837199872), clock 43, endpoint 18158265497 + 31381059609 z. -/
def route1489 : Chain :=
  ⟨⟨45807762698002, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45807762698002 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 4853994 (mod 8388608): B = 45808036376338 (mod 79164837199872), clock 43, endpoint 18158373983 + 31381059609 z. -/
def route1490 : Chain :=
  ⟨⟨45808036376338, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45808036376338 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 4854340 (mod 8388608): B = 45811301642002 (mod 79164837199872), clock 43, endpoint 163437015044 + 282429536481 z. -/
def route1491 : Chain :=
  ⟨⟨45811301642002, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45811301642002 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 4854625 (mod 8388608): B = 45813991239442 (mod 79164837199872), clock 43, endpoint 490339831466 + 847288609443 z. -/
def route1492 : Chain :=
  ⟨⟨45813991239442, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45813991239442 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 4854676 (mod 8388608): B = 45814472535826 (mod 79164837199872), clock 43, endpoint 1471034948105 + 2541865828329 z. -/
def route1493 : Chain :=
  ⟨⟨45814472535826, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45814472535826 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 4854698 (mod 8388608): B = 45814680153874 (mod 79164837199872), clock 43, endpoint 54483022757 + 94143178827 z. -/
def route1494 : Chain :=
  ⟨⟨45814680153874, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45814680153874 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 4854766 (mod 8388608): B = 45815321882386 (mod 79164837199872), clock 43, endpoint 54483785903 + 94143178827 z. -/
def route1495 : Chain :=
  ⟨⟨45815321882386, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45815321882386 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 4855288 (mod 8388608): B = 45820248092434 (mod 79164837199872), clock 43, endpoint 54489644174 + 94143178827 z. -/
def route1496 : Chain :=
  ⟨⟨45820248092434, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45820248092434 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 4855777 (mod 8388608): B = 45824862875410 (mod 79164837199872), clock 43, endpoint 54495132095 + 94143178827 z. -/
def route1497 : Chain :=
  ⟨⟨45824862875410, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45824862875410 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 4855810 (mod 8388608): B = 45825174302482 (mod 79164837199872), clock 43, endpoint 54495502445 + 94143178827 z. -/
def route1498 : Chain :=
  ⟨⟨45825174302482, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45825174302482 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 4856047 (mod 8388608): B = 45827410915090 (mod 79164837199872), clock 43, endpoint 18166054079 + 31381059609 z. -/
def route1499 : Chain :=
  ⟨⟨45827410915090, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45827410915090 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 4856132 (mod 8388608): B = 45828213075730 (mod 79164837199872), clock 43, endpoint 4414428409547 + 7625597484987 z. -/
def route1500 : Chain :=
  ⟨⟨45828213075730, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45828213075730 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 4856174 (mod 8388608): B = 45828609437458 (mod 79164837199872), clock 43, endpoint 163498762568 + 282429536481 z. -/
def route1501 : Chain :=
  ⟨⟨45828609437458, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45828609437458 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 4856353 (mod 8388608): B = 45830298693394 (mod 79164837199872), clock 43, endpoint 490514367539 + 847288609443 z. -/
def route1502 : Chain :=
  ⟨⟨45830298693394, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45830298693394 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 4856425 (mod 8388608): B = 45830978170642 (mod 79164837199872), clock 43, endpoint 2018607572 + 3486784401 z. -/
def route1503 : Chain :=
  ⟨⟨45830978170642, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45830978170642 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 4856495 (mod 8388608): B = 45831638773522 (mod 79164837199872), clock 43, endpoint 6055910003 + 10460353203 z. -/
def route1504 : Chain :=
  ⟨⟨45831638773522, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45831638773522 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 4856525 (mod 8388608): B = 45831921889042 (mod 79164837199872), clock 43, endpoint 163510580117 + 282429536481 z. -/
def route1505 : Chain :=
  ⟨⟨45831921889042, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45831921889042 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 4857010 (mod 8388608): B = 45836498923282 (mod 79164837199872), clock 43, endpoint 163526909204 + 282429536481 z. -/
def route1506 : Chain :=
  ⟨⟨45836498923282, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45836498923282 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 4857327 (mod 8388608): B = 45839490510610 (mod 79164837199872), clock 43, endpoint 163537582034 + 282429536481 z. -/
def route1507 : Chain :=
  ⟨⟨45839490510610, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45839490510610 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 4857812 (mod 8388608): B = 45844067544850 (mod 79164837199872), clock 43, endpoint 490661733356 + 847288609443 z. -/
def route1508 : Chain :=
  ⟨⟨45844067544850, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45844067544850 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 4857878 (mod 8388608): B = 45844690398994 (mod 79164837199872), clock 43, endpoint 490668399665 + 847288609443 z. -/
def route1509 : Chain :=
  ⟨⟨45844690398994, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45844690398994 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 4857897 (mod 8388608): B = 45844869705490 (mod 79164837199872), clock 43, endpoint 490670318756 + 847288609443 z. -/
def route1510 : Chain :=
  ⟨⟨45844869705490, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45844869705490 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 4858158 (mod 8388608): B = 45847332810514 (mod 79164837199872), clock 43, endpoint 1472090042927 + 2541865828329 z. -/
def route1511 : Chain :=
  ⟨⟨45847332810514, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45847332810514 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 4858622 (mod 8388608): B = 45851711663890 (mod 79164837199872), clock 43, endpoint 163581182381 + 282429536481 z. -/
def route1512 : Chain :=
  ⟨⟨45851711663890, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45851711663890 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 4859119 (mod 8388608): B = 45856401944338 (mod 79164837199872), clock 43, endpoint 54532638497 + 94143178827 z. -/
def route1513 : Chain :=
  ⟨⟨45856401944338, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45856401944338 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 4859599 (mod 8388608): B = 45860931792658 (mod 79164837199872), clock 43, endpoint 18179341805 + 31381059609 z. -/
def route1514 : Chain :=
  ⟨⟨45860931792658, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45860931792658 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 4859652 (mod 8388608): B = 45861431963410 (mod 79164837199872), clock 43, endpoint 490847581955 + 847288609443 z. -/
def route1515 : Chain :=
  ⟨⟨45861431963410, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45861431963410 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 4859657 (mod 8388608): B = 45861479149330 (mod 79164837199872), clock 43, endpoint 163616028995 + 282429536481 z. -/
def route1516 : Chain :=
  ⟨⟨45861479149330, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45861479149330 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 4859762 (mod 8388608): B = 45862470053650 (mod 79164837199872), clock 43, endpoint 163619564159 + 282429536481 z. -/
def route1517 : Chain :=
  ⟨⟨45862470053650, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45862470053650 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 4860115 (mod 8388608): B = 45865801379602 (mod 79164837199872), clock 43, endpoint 18181272116 + 31381059609 z. -/
def route1518 : Chain :=
  ⟨⟨45865801379602, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45865801379602 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 4860502 (mod 8388608): B = 45869453569810 (mod 79164837199872), clock 43, endpoint 163644478643 + 282429536481 z. -/
def route1519 : Chain :=
  ⟨⟨45869453569810, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45869453569810 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 4860711 (mod 8388608): B = 45871425941266 (mod 79164837199872), clock 43, endpoint 163651515302 + 282429536481 z. -/
def route1520 : Chain :=
  ⟨⟨45871425941266, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45871425941266 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 4860962 (mod 8388608): B = 45873794674450 (mod 79164837199872), clock 43, endpoint 54553322009 + 94143178827 z. -/
def route1521 : Chain :=
  ⟨⟨45873794674450, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45873794674450 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 4861470 (mod 8388608): B = 45878588763922 (mod 79164837199872), clock 43, endpoint 491031208451 + 847288609443 z. -/
def route1522 : Chain :=
  ⟨⟨45878588763922, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45878588763922 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 4861755 (mod 8388608): B = 45881278361362 (mod 79164837199872), clock 43, endpoint 163686664928 + 282429536481 z. -/
def route1523 : Chain :=
  ⟨⟨45881278361362, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45881278361362 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 4861894 (mod 8388608): B = 45882590129938 (mod 79164837199872), clock 43, endpoint 163691344811 + 282429536481 z. -/
def route1524 : Chain :=
  ⟨⟨45882590129938, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45882590129938 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 4862004 (mod 8388608): B = 45883628220178 (mod 79164837199872), clock 43, endpoint 491085144947 + 847288609443 z. -/
def route1525 : Chain :=
  ⟨⟨45883628220178, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45883628220178 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 4862066 (mod 8388608): B = 45884213325586 (mod 79164837199872), clock 43, endpoint 491091407237 + 847288609443 z. -/
def route1526 : Chain :=
  ⟨⟨45884213325586, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45884213325586 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 4862103 (mod 8388608): B = 45884562501394 (mod 79164837199872), clock 43, endpoint 163698381470 + 282429536481 z. -/
def route1527 : Chain :=
  ⟨⟨45884562501394, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45884562501394 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 4862215 (mod 8388608): B = 45885619466002 (mod 79164837199872), clock 43, endpoint 18189128036 + 31381059609 z. -/
def route1528 : Chain :=
  ⟨⟨45885619466002, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45885619466002 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 4862387 (mod 8388608): B = 45887242661650 (mod 79164837199872), clock 43, endpoint 491123829737 + 847288609443 z. -/
def route1529 : Chain :=
  ⟨⟨45887242661650, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45887242661650 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 4862529 (mod 8388608): B = 45888582741778 (mod 79164837199872), clock 43, endpoint 54570908045 + 94143178827 z. -/
def route1530 : Chain :=
  ⟨⟨45888582741778, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45888582741778 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 4862634 (mod 8388608): B = 45889573646098 (mod 79164837199872), clock 43, endpoint 54572086433 + 94143178827 z. -/
def route1531 : Chain :=
  ⟨⟨45889573646098, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45889573646098 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 4863145 (mod 8388608): B = 45894396047122 (mod 79164837199872), clock 43, endpoint 18192607085 + 31381059609 z. -/
def route1532 : Chain :=
  ⟨⟨45894396047122, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45894396047122 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 4863353 (mod 8388608): B = 45896358981394 (mod 79164837199872), clock 43, endpoint 18193385195 + 31381059609 z. -/
def route1533 : Chain :=
  ⟨⟨45896358981394, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45896358981394 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 4863415 (mod 8388608): B = 45896944086802 (mod 79164837199872), clock 43, endpoint 163742554181 + 282429536481 z. -/
def route1534 : Chain :=
  ⟨⟨45896944086802, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45896944086802 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 4864014 (mod 8388608): B = 45902596960018 (mod 79164837199872), clock 43, endpoint 18195857939 + 31381059609 z. -/
def route1535 : Chain :=
  ⟨⟨45902596960018, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45902596960018 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 4864078 (mod 8388608): B = 45903200939794 (mod 79164837199872), clock 43, endpoint 163764876215 + 282429536481 z. -/
def route1536 : Chain :=
  ⟨⟨45903200939794, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45903200939794 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 4864105 (mod 8388608): B = 45903455743762 (mod 79164837199872), clock 43, endpoint 18196198364 + 31381059609 z. -/
def route1537 : Chain :=
  ⟨⟨45903455743762, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45903455743762 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 4864110 (mod 8388608): B = 45903502929682 (mod 79164837199872), clock 43, endpoint 1473893582366 + 2541865828329 z. -/
def route1538 : Chain :=
  ⟨⟨45903502929682, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45903502929682 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 4864722 (mod 8388608): B = 45909278486290 (mod 79164837199872), clock 43, endpoint 54595519517 + 94143178827 z. -/
def route1539 : Chain :=
  ⟨⟨45909278486290, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45909278486290 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 4865212 (mod 8388608): B = 45913902706450 (mod 79164837199872), clock 43, endpoint 1474227503813 + 2541865828329 z. -/
def route1540 : Chain :=
  ⟨⟨45913902706450, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45913902706450 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 4865305 (mod 8388608): B = 45914780364562 (mod 79164837199872), clock 43, endpoint 2022298607 + 3486784401 z. -/
def route1541 : Chain :=
  ⟨⟨45914780364562, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45914780364562 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 4865376 (mod 8388608): B = 45915450404626 (mod 79164837199872), clock 43, endpoint 18200953064 + 31381059609 z. -/
def route1542 : Chain :=
  ⟨⟨45915450404626, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45915450404626 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 4865481 (mod 8388608): B = 45916441308946 (mod 79164837199872), clock 43, endpoint 18201345860 + 31381059609 z. -/
def route1543 : Chain :=
  ⟨⟨45916441308946, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45916441308946 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 4865663 (mod 8388608): B = 45918158876434 (mod 79164837199872), clock 43, endpoint 54606080117 + 94143178827 z. -/
def route1544 : Chain :=
  ⟨⟨45918158876434, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45918158876434 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 4865895 (mod 8388608): B = 45920348303122 (mod 79164837199872), clock 43, endpoint 18202894598 + 31381059609 z. -/
def route1545 : Chain :=
  ⟨⟨45920348303122, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45920348303122 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 4866130 (mod 8388608): B = 45922566041362 (mod 79164837199872), clock 43, endpoint 163833963410 + 282429536481 z. -/
def route1546 : Chain :=
  ⟨⟨45922566041362, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45922566041362 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 4866177 (mod 8388608): B = 45923009589010 (mod 79164837199872), clock 43, endpoint 6067983179 + 10460353203 z. -/
def route1547 : Chain :=
  ⟨⟨45923009589010, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45923009589010 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 4866201 (mod 8388608): B = 45923236081426 (mod 79164837199872), clock 43, endpoint 163836353855 + 282429536481 z. -/
def route1548 : Chain :=
  ⟨⟨45923236081426, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45923236081426 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 4866393 (mod 8388608): B = 45925048020754 (mod 79164837199872), clock 43, endpoint 54614272718 + 94143178827 z. -/
def route1549 : Chain :=
  ⟨⟨45925048020754, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45925048020754 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 4866947 (mod 8388608): B = 45930276220690 (mod 79164837199872), clock 43, endpoint 491584411046 + 847288609443 z. -/
def route1550 : Chain :=
  ⟨⟨45930276220690, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45930276220690 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 4867105 (mod 8388608): B = 45931767295762 (mod 79164837199872), clock 43, endpoint 163866789929 + 282429536481 z. -/
def route1551 : Chain :=
  ⟨⟨45931767295762, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45931767295762 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 4867406 (mod 8388608): B = 45934607888146 (mod 79164837199872), clock 43, endpoint 163876924064 + 282429536481 z. -/
def route1552 : Chain :=
  ⟨⟨45934607888146, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45934607888146 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 4867464 (mod 8388608): B = 45935155244818 (mod 79164837199872), clock 43, endpoint 163878876821 + 282429536481 z. -/
def route1553 : Chain :=
  ⟨⟨45935155244818, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45935155244818 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 4867472 (mod 8388608): B = 45935230742290 (mod 79164837199872), clock 43, endpoint 54626382056 + 94143178827 z. -/
def route1554 : Chain :=
  ⟨⟨45935230742290, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45935230742290 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 4868143 (mod 8388608): B = 45941563092754 (mod 79164837199872), clock 43, endpoint 6070434725 + 10460353203 z. -/
def route1555 : Chain :=
  ⟨⟨45941563092754, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45941563092754 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 4868512 (mod 8388608): B = 45945045413650 (mod 79164837199872), clock 43, endpoint 163914161120 + 282429536481 z. -/
def route1556 : Chain :=
  ⟨⟨45945045413650, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45945045413650 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 4868880 (mod 8388608): B = 45948518297362 (mod 79164837199872), clock 43, endpoint 163926551027 + 282429536481 z. -/
def route1557 : Chain :=
  ⟨⟨45948518297362, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45948518297362 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 4869616 (mod 8388608): B = 45955464064786 (mod 79164837199872), clock 43, endpoint 491853992519 + 847288609443 z. -/
def route1558 : Chain :=
  ⟨⟨45955464064786, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45955464064786 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 4869696 (mod 8388608): B = 45956219039506 (mod 79164837199872), clock 43, endpoint 163954024298 + 282429536481 z. -/
def route1559 : Chain :=
  ⟨⟨45956219039506, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45956219039506 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 4870055 (mod 8388608): B = 45959606988562 (mod 79164837199872), clock 43, endpoint 54655370399 + 94143178827 z. -/
def route1560 : Chain :=
  ⟨⟨45959606988562, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45959606988562 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 4870132 (mod 8388608): B = 45960333651730 (mod 79164837199872), clock 43, endpoint 13281464995103 + 22876792454961 z. -/
def route1561 : Chain :=
  ⟨⟨45960333651730, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45960333651730 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 4870388 (mod 8388608): B = 45962749570834 (mod 79164837199872), clock 43, endpoint 163977322709 + 282429536481 z. -/
def route1562 : Chain :=
  ⟨⟨45962749570834, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45962749570834 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 4870551 (mod 8388608): B = 45964287831826 (mod 79164837199872), clock 43, endpoint 163982810630 + 282429536481 z. -/
def route1563 : Chain :=
  ⟨⟨45964287831826, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45964287831826 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 4870918 (mod 8388608): B = 45967751278354 (mod 79164837199872), clock 43, endpoint 54665055623 + 94143178827 z. -/
def route1564 : Chain :=
  ⟨⟨45967751278354, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45967751278354 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 4870964 (mod 8388608): B = 45968185388818 (mod 79164837199872), clock 43, endpoint 1475970440453 + 2541865828329 z. -/
def route1565 : Chain :=
  ⟨⟨45968185388818, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45968185388818 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 4871197 (mod 8388608): B = 45970384252690 (mod 79164837199872), clock 43, endpoint 54668186768 + 94143178827 z. -/
def route1566 : Chain :=
  ⟨⟨45970384252690, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45970384252690 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 4871406 (mod 8388608): B = 45972356624146 (mod 79164837199872), clock 43, endpoint 54670532321 + 94143178827 z. -/
def route1567 : Chain :=
  ⟨⟨45972356624146, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45972356624146 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 4871827 (mod 8388608): B = 45976329678610 (mod 79164837199872), clock 43, endpoint 164025771284 + 282429536481 z. -/
def route1568 : Chain :=
  ⟨⟨45976329678610, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45976329678610 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 4871889 (mod 8388608): B = 45976914784018 (mod 79164837199872), clock 43, endpoint 164027858714 + 282429536481 z. -/
def route1569 : Chain :=
  ⟨⟨45976914784018, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45976914784018 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 4872188 (mod 8388608): B = 45979736502034 (mod 79164837199872), clock 43, endpoint 164037925514 + 282429536481 z. -/
def route1570 : Chain :=
  ⟨⟨45979736502034, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45979736502034 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 4872192 (mod 8388608): B = 45979774250770 (mod 79164837199872), clock 43, endpoint 492114180557 + 847288609443 z. -/
def route1571 : Chain :=
  ⟨⟨45979774250770, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45979774250770 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 4872433 (mod 8388608): B = 45982048612114 (mod 79164837199872), clock 43, endpoint 164046174230 + 282429536481 z. -/
def route1572 : Chain :=
  ⟨⟨45982048612114, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45982048612114 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 4872891 (mod 8388608): B = 45986370842386 (mod 79164837199872), clock 43, endpoint 18229066031 + 31381059609 z. -/
def route1573 : Chain :=
  ⟨⟨45986370842386, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45986370842386 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 4872920 (mod 8388608): B = 45986644520722 (mod 79164837199872), clock 43, endpoint 164062570655 + 282429536481 z. -/
def route1574 : Chain :=
  ⟨⟨45986644520722, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45986644520722 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 4872939 (mod 8388608): B = 45986823827218 (mod 79164837199872), clock 43, endpoint 54687736784 + 94143178827 z. -/
def route1575 : Chain :=
  ⟨⟨45986823827218, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45986823827218 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 4873042 (mod 8388608): B = 45987795857170 (mod 79164837199872), clock 43, endpoint 54688892726 + 94143178827 z. -/
def route1576 : Chain :=
  ⟨⟨45987795857170, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45987795857170 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 4873634 (mod 8388608): B = 45993382670098 (mod 79164837199872), clock 43, endpoint 54695536589 + 94143178827 z. -/
def route1577 : Chain :=
  ⟨⟨45993382670098, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45993382670098 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 4873693 (mod 8388608): B = 45993939463954 (mod 79164837199872), clock 43, endpoint 18232066244 + 31381059609 z. -/
def route1578 : Chain :=
  ⟨⟨45993939463954, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45993939463954 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 4875169 (mod 8388608): B = 46007868747538 (mod 79164837199872), clock 43, endpoint 164138290490 + 282429536481 z. -/
def route1579 : Chain :=
  ⟨⟨46007868747538, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46007868747538 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 4875258 (mod 8388608): B = 46008708656914 (mod 79164837199872), clock 43, endpoint 6079306925 + 10460353203 z. -/
def route1580 : Chain :=
  ⟨⟨46008708656914, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46008708656914 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 4875270 (mod 8388608): B = 46008821903122 (mod 79164837199872), clock 43, endpoint 54713896994 + 94143178827 z. -/
def route1581 : Chain :=
  ⟨⟨46008821903122, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46008821903122 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 4875305 (mod 8388608): B = 46009152204562 (mod 79164837199872), clock 43, endpoint 54714289790 + 94143178827 z. -/
def route1582 : Chain :=
  ⟨⟨46009152204562, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46009152204562 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 4875421 (mod 8388608): B = 46010246917906 (mod 79164837199872), clock 43, endpoint 54715591631 + 94143178827 z. -/
def route1583 : Chain :=
  ⟨⟨46010246917906, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46010246917906 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 4875434 (mod 8388608): B = 46010369601298 (mod 79164837199872), clock 43, endpoint 18238579175 + 31381059609 z. -/
def route1584 : Chain :=
  ⟨⟨46010369601298, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46010369601298 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 4876376 (mod 8388608): B = 46019259428626 (mod 79164837199872), clock 43, endpoint 18242103116 + 31381059609 z. -/
def route1585 : Chain :=
  ⟨⟨46019259428626, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46019259428626 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 4877200 (mod 8388608): B = 46027035668242 (mod 79164837199872), clock 43, endpoint 164206670654 + 282429536481 z. -/
def route1586 : Chain :=
  ⟨⟨46027035668242, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46027035668242 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 4877897 (mod 8388608): B = 46033613385490 (mod 79164837199872), clock 43, endpoint 164230137407 + 282429536481 z. -/
def route1587 : Chain :=
  ⟨⟨46033613385490, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46033613385490 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 4878114 (mod 8388608): B = 46035661254418 (mod 79164837199872), clock 43, endpoint 18248604824 + 31381059609 z. -/
def route1588 : Chain :=
  ⟨⟨46035661254418, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46035661254418 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 4878280 (mod 8388608): B = 46037227826962 (mod 79164837199872), clock 43, endpoint 164243032337 + 282429536481 z. -/
def route1589 : Chain :=
  ⟨⟨46037227826962, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46037227826962 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 4878391 (mod 8388608): B = 46038275354386 (mod 79164837199872), clock 43, endpoint 18249641057 + 31381059609 z. -/
def route1590 : Chain :=
  ⟨⟨46038275354386, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46038275354386 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 4878525 (mod 8388608): B = 46039539937042 (mod 79164837199872), clock 43, endpoint 164251281053 + 282429536481 z. -/
def route1591 : Chain :=
  ⟨⟨46039539937042, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46039539937042 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 4878644 (mod 8388608): B = 46040662961938 (mod 79164837199872), clock 43, endpoint 492765862709 + 847288609443 z. -/
def route1592 : Chain :=
  ⟨⟨46040662961938, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46040662961938 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 4879373 (mod 8388608): B = 46047542669074 (mod 79164837199872), clock 43, endpoint 6084438212 + 10460353203 z. -/
def route1593 : Chain :=
  ⟨⟨46047542669074, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46047542669074 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 4879416 (mod 8388608): B = 46047948467986 (mod 79164837199872), clock 43, endpoint 164281279439 + 282429536481 z. -/
def route1594 : Chain :=
  ⟨⟨46047948467986, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46047948467986 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 4879585 (mod 8388608): B = 46049543352082 (mod 79164837199872), clock 43, endpoint 492860908109 + 847288609443 z. -/
def route1595 : Chain :=
  ⟨⟨46049543352082, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46049543352082 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 4879985 (mod 8388608): B = 46053318225682 (mod 79164837199872), clock 43, endpoint 164300436659 + 282429536481 z. -/
def route1596 : Chain :=
  ⟨⟨46053318225682, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46053318225682 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 4880043 (mod 8388608): B = 46053865582354 (mod 79164837199872), clock 43, endpoint 54767463140 + 94143178827 z. -/
def route1597 : Chain :=
  ⟨⟨46053865582354, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46053865582354 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 4880237 (mod 8388608): B = 46055696396050 (mod 79164837199872), clock 43, endpoint 18256546784 + 31381059609 z. -/
def route1598 : Chain :=
  ⟨⟨46055696396050, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46055696396050 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 4880315 (mod 8388608): B = 46056432496402 (mod 79164837199872), clock 43, endpoint 492934641518 + 847288609443 z. -/
def route1599 : Chain :=
  ⟨⟨46056432496402, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46056432496402 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 4880530 (mod 8388608): B = 46058461490962 (mod 79164837199872), clock 43, endpoint 54772928615 + 94143178827 z. -/
def route1600 : Chain :=
  ⟨⟨46058461490962, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46058461490962 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 4880554 (mod 8388608): B = 46058687983378 (mod 79164837199872), clock 43, endpoint 164319593879 + 282429536481 z. -/
def route1601 : Chain :=
  ⟨⟨46058687983378, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46058687983378 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 4880829 (mod 8388608): B = 46061283208978 (mod 79164837199872), clock 43, endpoint 18258761405 + 31381059609 z. -/
def route1602 : Chain :=
  ⟨⟨46061283208978, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46061283208978 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 4881110 (mod 8388608): B = 46063935057682 (mod 79164837199872), clock 43, endpoint 164338313411 + 282429536481 z. -/
def route1603 : Chain :=
  ⟨⟨46063935057682, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46063935057682 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 4881919 (mod 8388608): B = 46071569739538 (mod 79164837199872), clock 43, endpoint 54788517002 + 94143178827 z. -/
def route1604 : Chain :=
  ⟨⟨46071569739538, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46071569739538 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 4882740 (mod 8388608): B = 46079317667602 (mod 79164837199872), clock 43, endpoint 493179577850 + 847288609443 z. -/
def route1605 : Chain :=
  ⟨⟨46079317667602, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46079317667602 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 4883242 (mod 8388608): B = 46084055133970 (mod 79164837199872), clock 43, endpoint 493230282203 + 847288609443 z. -/
def route1606 : Chain :=
  ⟨⟨46084055133970, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46084055133970 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 4883848 (mod 8388608): B = 46089774067474 (mod 79164837199872), clock 43, endpoint 1479874473083 + 2541865828329 z. -/
def route1607 : Chain :=
  ⟨⟨46089774067474, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46089774067474 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 4883998 (mod 8388608): B = 46091189645074 (mod 79164837199872), clock 43, endpoint 493306641728 + 847288609443 z. -/
def route1608 : Chain :=
  ⟨⟨46091189645074, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46091189645074 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 4884336 (mod 8388608): B = 46094379413266 (mod 79164837199872), clock 43, endpoint 164446927103 + 282429536481 z. -/
def route1609 : Chain :=
  ⟨⟨46094379413266, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46094379413266 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 4884724 (mod 8388608): B = 46098041040658 (mod 79164837199872), clock 43, endpoint 493379971121 + 847288609443 z. -/
def route1610 : Chain :=
  ⟨⟨46098041040658, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46098041040658 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 4885033 (mod 8388608): B = 46100957130514 (mod 79164837199872), clock 43, endpoint 164470393856 + 282429536481 z. -/
def route1611 : Chain :=
  ⟨⟨46100957130514, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46100957130514 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 4885136 (mod 8388608): B = 46101929160466 (mod 79164837199872), clock 43, endpoint 1480264755140 + 2541865828329 z. -/
def route1612 : Chain :=
  ⟨⟨46101929160466, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46101929160466 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 4885191 (mod 8388608): B = 46102448205586 (mod 79164837199872), clock 43, endpoint 54825237812 + 94143178827 z. -/
def route1613 : Chain :=
  ⟨⟨46102448205586, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46102448205586 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 4885250 (mod 8388608): B = 46103004999442 (mod 79164837199872), clock 43, endpoint 18275299985 + 31381059609 z. -/
def route1614 : Chain :=
  ⟨⟨46103004999442, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46103004999442 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 4885599 (mod 8388608): B = 46106298576658 (mod 79164837199872), clock 43, endpoint 6092201855 + 10460353203 z. -/
def route1615 : Chain :=
  ⟨⟨46106298576658, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46106298576658 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 4885743 (mod 8388608): B = 46107657531154 (mod 79164837199872), clock 43, endpoint 18277144256 + 31381059609 z. -/
def route1616 : Chain :=
  ⟨⟨46107657531154, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46107657531154 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 4886043 (mod 8388608): B = 46110488686354 (mod 79164837199872), clock 43, endpoint 164504398763 + 282429536481 z. -/
def route1617 : Chain :=
  ⟨⟨46110488686354, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46110488686354 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 4886979 (mod 8388608): B = 46119321890578 (mod 79164837199872), clock 43, endpoint 493607736659 + 847288609443 z. -/
def route1618 : Chain :=
  ⟨⟨46119321890578, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46119321890578 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 4887227 (mod 8388608): B = 46121662312210 (mod 79164837199872), clock 43, endpoint 164544261941 + 282429536481 z. -/
def route1619 : Chain :=
  ⟨⟨46121662312210, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46121662312210 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 4887338 (mod 8388608): B = 46122709839634 (mod 79164837199872), clock 43, endpoint 18283111013 + 31381059609 z. -/
def route1620 : Chain :=
  ⟨⟨46122709839634, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46122709839634 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 4887521 (mod 8388608): B = 46124436844306 (mod 79164837199872), clock 43, endpoint 493662481193 + 847288609443 z. -/
def route1621 : Chain :=
  ⟨⟨46124436844306, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46124436844306 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 4887565 (mod 8388608): B = 46124852080402 (mod 79164837199872), clock 43, endpoint 6094653401 + 10460353203 z. -/
def route1622 : Chain :=
  ⟨⟨46124852080402, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46124852080402 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 4888105 (mod 8388608): B = 46129948159762 (mod 79164837199872), clock 43, endpoint 18285980294 + 31381059609 z. -/
def route1623 : Chain :=
  ⟨⟨46129948159762, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46129948159762 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 4888290 (mod 8388608): B = 46131694038802 (mod 79164837199872), clock 43, endpoint 54860017088 + 94143178827 z. -/
def route1624 : Chain :=
  ⟨⟨46131694038802, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46131694038802 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 4888688 (mod 8388608): B = 46135450038034 (mod 79164837199872), clock 43, endpoint 164593451216 + 282429536481 z. -/
def route1625 : Chain :=
  ⟨⟨46135450038034, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46135450038034 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 4888769 (mod 8388608): B = 46136214449938 (mod 79164837199872), clock 43, endpoint 164596178342 + 282429536481 z. -/
def route1626 : Chain :=
  ⟨⟨46136214449938, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46136214449938 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 4888777 (mod 8388608): B = 46136289947410 (mod 79164837199872), clock 43, endpoint 54865482563 + 94143178827 z. -/
def route1627 : Chain :=
  ⟨⟨46136289947410, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46136289947410 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 4889232 (mod 8388608): B = 46140583866130 (mod 79164837199872), clock 43, endpoint 1481505900563 + 2541865828329 z. -/
def route1628 : Chain :=
  ⟨⟨46140583866130, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46140583866130 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 4889280 (mod 8388608): B = 46141036850962 (mod 79164837199872), clock 43, endpoint 164613382805 + 282429536481 z. -/
def route1629 : Chain :=
  ⟨⟨46141036850962, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46141036850962 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 4890269 (mod 8388608): B = 46150370225938 (mod 79164837199872), clock 43, endpoint 18294075632 + 31381059609 z. -/
def route1630 : Chain :=
  ⟨⟨46150370225938, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46150370225938 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 4890288 (mod 8388608): B = 46150549532434 (mod 79164837199872), clock 43, endpoint 1481825883368 + 2541865828329 z. -/
def route1631 : Chain :=
  ⟨⟨46150549532434, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46150549532434 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 4890656 (mod 8388608): B = 46154022416146 (mod 79164837199872), clock 43, endpoint 54886570094 + 94143178827 z. -/
def route1632 : Chain :=
  ⟨⟨46154022416146, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46154022416146 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 4890718 (mod 8388608): B = 46154607521554 (mod 79164837199872), clock 43, endpoint 164661797711 + 282429536481 z. -/
def route1633 : Chain :=
  ⟨⟨46154607521554, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46154607521554 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 4890889 (mod 8388608): B = 46156221280018 (mod 79164837199872), clock 43, endpoint 6098798333 + 10460353203 z. -/
def route1634 : Chain :=
  ⟨⟨46156221280018, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46156221280018 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 4891090 (mod 8388608): B = 46158118154002 (mod 79164837199872), clock 43, endpoint 164674322291 + 282429536481 z. -/
def route1635 : Chain :=
  ⟨⟨46158118154002, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46158118154002 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 4891167 (mod 8388608): B = 46158844817170 (mod 79164837199872), clock 43, endpoint 18297434972 + 31381059609 z. -/
def route1636 : Chain :=
  ⟨⟨46158844817170, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46158844817170 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 4891654 (mod 8388608): B = 46163440725778 (mod 79164837199872), clock 43, endpoint 18299256797 + 31381059609 z. -/
def route1637 : Chain :=
  ⟨⟨46163440725778, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46163440725778 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 4891977 (mod 8388608): B = 46166488936210 (mod 79164837199872), clock 43, endpoint 494112558017 + 847288609443 z. -/
def route1638 : Chain :=
  ⟨⟨46166488936210, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46166488936210 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 4891992 (mod 8388608): B = 46166630493970 (mod 79164837199872), clock 43, endpoint 494114073086 + 847288609443 z. -/
def route1639 : Chain :=
  ⟨⟨46166630493970, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46166630493970 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 4892322 (mod 8388608): B = 46169744764690 (mod 79164837199872), clock 43, endpoint 18301755728 + 31381059609 z. -/
def route1640 : Chain :=
  ⟨⟨46169744764690, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46169744764690 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 4892576 (mod 8388608): B = 46172141809426 (mod 79164837199872), clock 43, endpoint 494173059815 + 847288609443 z. -/
def route1641 : Chain :=
  ⟨⟨46172141809426, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46172141809426 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 4892603 (mod 8388608): B = 46172396613394 (mod 79164837199872), clock 43, endpoint 4447582082471 + 7625597484987 z. -/
def route1642 : Chain :=
  ⟨⟨46172396613394, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46172396613394 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 4892615 (mod 8388608): B = 46172509859602 (mod 79164837199872), clock 43, endpoint 494176998998 + 847288609443 z. -/
def route1643 : Chain :=
  ⟨⟨46172509859602, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46172509859602 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 4893307 (mod 8388608): B = 46179040390930 (mod 79164837199872), clock 43, endpoint 494246894231 + 847288609443 z. -/
def route1644 : Chain :=
  ⟨⟨46179040390930, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46179040390930 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 4893457 (mod 8388608): B = 46180455968530 (mod 79164837199872), clock 43, endpoint 164754014978 + 282429536481 z. -/
def route1645 : Chain :=
  ⟨⟨46180455968530, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46180455968530 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 4893712 (mod 8388608): B = 46182862450450 (mod 79164837199872), clock 43, endpoint 164762600375 + 282429536481 z. -/
def route1646 : Chain :=
  ⟨⟨46182862450450, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46182862450450 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 4893793 (mod 8388608): B = 46183626862354 (mod 79164837199872), clock 43, endpoint 54921775835 + 94143178827 z. -/
def route1647 : Chain :=
  ⟨⟨46183626862354, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46183626862354 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 4893851 (mod 8388608): B = 46184174219026 (mod 79164837199872), clock 43, endpoint 164767280258 + 282429536481 z. -/
def route1648 : Chain :=
  ⟨⟨46184174219026, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46184174219026 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 4894033 (mod 8388608): B = 46185891786514 (mod 79164837199872), clock 43, endpoint 54924469292 + 94143178827 z. -/
def route1649 : Chain :=
  ⟨⟨46185891786514, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46185891786514 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 4894098 (mod 8388608): B = 46186505203474 (mod 79164837199872), clock 43, endpoint 18308399591 + 31381059609 z. -/
def route1650 : Chain :=
  ⟨⟨46186505203474, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46186505203474 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 4894207 (mod 8388608): B = 46187533856530 (mod 79164837199872), clock 43, endpoint 54926422049 + 94143178827 z. -/
def route1651 : Chain :=
  ⟨⟨46187533856530, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46187533856530 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 4894441 (mod 8388608): B = 46189742157586 (mod 79164837199872), clock 43, endpoint 6103227575 + 10460353203 z. -/
def route1652 : Chain :=
  ⟨⟨46189742157586, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46189742157586 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 4894443 (mod 8388608): B = 46189761031954 (mod 79164837199872), clock 43, endpoint 164787211847 + 282429536481 z. -/
def route1653 : Chain :=
  ⟨⟨46189761031954, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46189761031954 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 4895286 (mod 8388608): B = 46197716578066 (mod 79164837199872), clock 43, endpoint 54938531387 + 94143178827 z. -/
def route1654 : Chain :=
  ⟨⟨46197716578066, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46197716578066 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 4895326 (mod 8388608): B = 46198094065426 (mod 79164837199872), clock 43, endpoint 494450822666 + 847288609443 z. -/
def route1655 : Chain :=
  ⟨⟨46198094065426, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46198094065426 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 4895671 (mod 8388608): B = 46201349893906 (mod 79164837199872), clock 43, endpoint 54942852143 + 94143178827 z. -/
def route1656 : Chain :=
  ⟨⟨46201349893906, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46201349893906 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 4896285 (mod 8388608): B = 46207144324882 (mod 79164837199872), clock 43, endpoint 18316580969 + 31381059609 z. -/
def route1657 : Chain :=
  ⟨⟨46207144324882, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46207144324882 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 4896818 (mod 8388608): B = 46212174343954 (mod 79164837199872), clock 43, endpoint 54955724627 + 94143178827 z. -/
def route1658 : Chain :=
  ⟨⟨46212174343954, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46212174343954 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 4897147 (mod 8388608): B = 46215279177490 (mod 79164837199872), clock 43, endpoint 164878250726 + 282429536481 z. -/
def route1659 : Chain :=
  ⟨⟨46215279177490, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46215279177490 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 4897180 (mod 8388608): B = 46215590604562 (mod 79164837199872), clock 43, endpoint 494638085330 + 847288609443 z. -/
def route1660 : Chain :=
  ⟨⟨46215590604562, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46215590604562 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 4898243 (mod 8388608): B = 46225622331154 (mod 79164837199872), clock 43, endpoint 494745453299 + 847288609443 z. -/
def route1661 : Chain :=
  ⟨⟨46225622331154, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46225622331154 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 4899082 (mod 8388608): B = 46233540128530 (mod 79164837199872), clock 43, endpoint 18327044306 + 31381059609 z. -/
def route1662 : Chain :=
  ⟨⟨46233540128530, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46233540128530 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 4899151 (mod 8388608): B = 46234191294226 (mod 79164837199872), clock 43, endpoint 54981907283 + 94143178827 z. -/
def route1663 : Chain :=
  ⟨⟨46234191294226, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46234191294226 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 4899670 (mod 8388608): B = 46239089192722 (mod 79164837199872), clock 43, endpoint 494889586967 + 847288609443 z. -/
def route1664 : Chain :=
  ⟨⟨46239089192722, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46239089192722 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 4899782 (mod 8388608): B = 46240146157330 (mod 79164837199872), clock 43, endpoint 494900899490 + 847288609443 z. -/
def route1665 : Chain :=
  ⟨⟨46240146157330, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46240146157330 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 4900002 (mod 8388608): B = 46242222337810 (mod 79164837199872), clock 43, endpoint 164974373507 + 282429536481 z. -/
def route1666 : Chain :=
  ⟨⟨46242222337810, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46242222337810 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 4900291 (mod 8388608): B = 46244949683986 (mod 79164837199872), clock 43, endpoint 164984103623 + 282429536481 z. -/
def route1667 : Chain :=
  ⟨⟨46244949683986, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46244949683986 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 4900643 (mod 8388608): B = 46248271572754 (mod 79164837199872), clock 43, endpoint 164995954838 + 282429536481 z. -/
def route1668 : Chain :=
  ⟨⟨46248271572754, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46248271572754 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 4900647 (mod 8388608): B = 46248309321490 (mod 79164837199872), clock 43, endpoint 54998696504 + 94143178827 z. -/
def route1669 : Chain :=
  ⟨⟨46248309321490, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46248309321490 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 4900803 (mod 8388608): B = 46249781522194 (mod 79164837199872), clock 43, endpoint 495004025261 + 847288609443 z. -/
def route1670 : Chain :=
  ⟨⟨46249781522194, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46249781522194 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 4901057 (mod 8388608): B = 46252178566930 (mod 79164837199872), clock 43, endpoint 165009893483 + 282429536481 z. -/
def route1671 : Chain :=
  ⟨⟨46252178566930, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46252178566930 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 4901146 (mod 8388608): B = 46253018476306 (mod 79164837199872), clock 43, endpoint 55004296652 + 94143178827 z. -/
def route1672 : Chain :=
  ⟨⟨46253018476306, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46253018476306 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 4901464 (mod 8388608): B = 46256019500818 (mod 79164837199872), clock 43, endpoint 165023596451 + 282429536481 z. -/
def route1673 : Chain :=
  ⟨⟨46256019500818, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46256019500818 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 4901568 (mod 8388608): B = 46257000967954 (mod 79164837199872), clock 43, endpoint 165027097946 + 282429536481 z. -/
def route1674 : Chain :=
  ⟨⟨46257000967954, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46257000967954 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 4901623 (mod 8388608): B = 46257520013074 (mod 79164837199872), clock 43, endpoint 55009649900 + 94143178827 z. -/
def route1675 : Chain :=
  ⟨⟨46257520013074, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46257520013074 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 4902996 (mod 8388608): B = 46270477266706 (mod 79164837199872), clock 43, endpoint 495225528509 + 847288609443 z. -/
def route1676 : Chain :=
  ⟨⟨46270477266706, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46270477266706 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 4903049 (mod 8388608): B = 46270977437458 (mod 79164837199872), clock 43, endpoint 55025653529 + 94143178827 z. -/
def route1677 : Chain :=
  ⟨⟨46270977437458, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46270977437458 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 4903076 (mod 8388608): B = 46271232241426 (mod 79164837199872), clock 43, endpoint 165077869628 + 282429536481 z. -/
def route1678 : Chain :=
  ⟨⟨46271232241426, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46271232241426 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 4903297 (mod 8388608): B = 46273317859090 (mod 79164837199872), clock 43, endpoint 165085310306 + 282429536481 z. -/
def route1679 : Chain :=
  ⟨⟨46273317859090, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46273317859090 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 4903360 (mod 8388608): B = 46273912401682 (mod 79164837199872), clock 43, endpoint 495262294211 + 847288609443 z. -/
def route1680 : Chain :=
  ⟨⟨46273912401682, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46273912401682 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 4903766 (mod 8388608): B = 46277743898386 (mod 79164837199872), clock 43, endpoint 495303302108 + 847288609443 z. -/
def route1681 : Chain :=
  ⟨⟨46277743898386, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46277743898386 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 4904513 (mod 8388608): B = 46284793474834 (mod 79164837199872), clock 43, endpoint 55042083623 + 94143178827 z. -/
def route1682 : Chain :=
  ⟨⟨46284793474834, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46284793474834 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 4904692 (mod 8388608): B = 46286482730770 (mod 79164837199872), clock 43, endpoint 1486190497304 + 2541865828329 z. -/
def route1683 : Chain :=
  ⟨⟨46286482730770, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46286482730770 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 4905270 (mod 8388608): B = 46291937423122 (mod 79164837199872), clock 43, endpoint 18350193080 + 31381059609 z. -/
def route1684 : Chain :=
  ⟨⟨46291937423122, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46291937423122 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 4905695 (mod 8388608): B = 46295948226322 (mod 79164837199872), clock 43, endpoint 55055348903 + 94143178827 z. -/
def route1685 : Chain :=
  ⟨⟨46295948226322, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46295948226322 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 4905710 (mod 8388608): B = 46296089784082 (mod 79164837199872), clock 43, endpoint 1486498965581 + 2541865828329 z. -/
def route1686 : Chain :=
  ⟨⟨46296089784082, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46296089784082 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 4905816 (mod 8388608): B = 46297090125586 (mod 79164837199872), clock 43, endpoint 495510361688 + 847288609443 z. -/
def route1687 : Chain :=
  ⟨⟨46297090125586, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46297090125586 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 4906763 (mod 8388608): B = 46306027138834 (mod 79164837199872), clock 43, endpoint 18355778264 + 31381059609 z. -/
def route1688 : Chain :=
  ⟨⟨46306027138834, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46306027138834 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 4906928 (mod 8388608): B = 46307584274194 (mod 79164837199872), clock 43, endpoint 1486868036654 + 2541865828329 z. -/
def route1689 : Chain :=
  ⟨⟨46307584274194, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46307584274194 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 4906940 (mod 8388608): B = 46307697520402 (mod 79164837199872), clock 43, endpoint 165207963647 + 282429536481 z. -/
def route1690 : Chain :=
  ⟨⟨46307697520402, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46307697520402 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 4907648 (mod 8388608): B = 46314379046674 (mod 79164837199872), clock 43, endpoint 55077266918 + 94143178827 z. -/
def route1691 : Chain :=
  ⟨⟨46314379046674, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46314379046674 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 4907990 (mod 8388608): B = 46317606563602 (mod 79164837199872), clock 43, endpoint 495729945848 + 847288609443 z. -/
def route1692 : Chain :=
  ⟨⟨46317606563602, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46317606563602 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 4908148 (mod 8388608): B = 46319097638674 (mod 79164837199872), clock 43, endpoint 165248634863 + 282429536481 z. -/
def route1693 : Chain :=
  ⟨⟨46319097638674, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46319097638674 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 4908335 (mod 8388608): B = 46320862392082 (mod 79164837199872), clock 43, endpoint 18361658981 + 31381059609 z. -/
def route1694 : Chain :=
  ⟨⟨46320862392082, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46320862392082 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 4909342 (mod 8388608): B = 46330365636370 (mod 79164837199872), clock 43, endpoint 165288834722 + 282429536481 z. -/
def route1695 : Chain :=
  ⟨⟨46330365636370, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46330365636370 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 4909696 (mod 8388608): B = 46333706399506 (mod 79164837199872), clock 43, endpoint 495902259821 + 847288609443 z. -/
def route1696 : Chain :=
  ⟨⟨46333706399506, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46333706399506 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 4910013 (mod 8388608): B = 46336697986834 (mod 79164837199872), clock 43, endpoint 55103808701 + 94143178827 z. -/
def route1697 : Chain :=
  ⟨⟨46336697986834, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46336697986834 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 4910178 (mod 8388608): B = 46338255122194 (mod 79164837199872), clock 43, endpoint 18368553485 + 31381059609 z. -/
def route1698 : Chain :=
  ⟨⟨46338255122194, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46338255122194 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 4910340 (mod 8388608): B = 46339783946002 (mod 79164837199872), clock 43, endpoint 165322435610 + 282429536481 z. -/
def route1699 : Chain :=
  ⟨⟨46339783946002, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46339783946002 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 4910493 (mod 8388608): B = 46341227835154 (mod 79164837199872), clock 43, endpoint 18369731873 + 31381059609 z. -/
def route1700 : Chain :=
  ⟨⟨46341227835154, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46341227835154 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 4910740 (mod 8388608): B = 46343558819602 (mod 79164837199872), clock 43, endpoint 496007708699 + 847288609443 z. -/
def route1701 : Chain :=
  ⟨⟨46343558819602, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46343558819602 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 4910960 (mod 8388608): B = 46345635000082 (mod 79164837199872), clock 43, endpoint 4464269367536 + 7625597484987 z. -/
def route1702 : Chain :=
  ⟨⟨46345635000082, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46345635000082 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 4911035 (mod 8388608): B = 46346342788882 (mod 79164837199872), clock 43, endpoint 496037505077 + 847288609443 z. -/
def route1703 : Chain :=
  ⟨⟨46346342788882, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46346342788882 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 4911197 (mod 8388608): B = 46347871612690 (mod 79164837199872), clock 43, endpoint 55117096427 + 94143178827 z. -/
def route1704 : Chain :=
  ⟨⟨46347871612690, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46347871612690 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 4911265 (mod 8388608): B = 46348513341202 (mod 79164837199872), clock 43, endpoint 55117859573 + 94143178827 z. -/
def route1705 : Chain :=
  ⟨⟨46348513341202, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46348513341202 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 4912082 (mod 8388608): B = 46356223520530 (mod 79164837199872), clock 43, endpoint 165381085658 + 282429536481 z. -/
def route1706 : Chain :=
  ⟨⟨46356223520530, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46356223520530 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 4912162 (mod 8388608): B = 46356978495250 (mod 79164837199872), clock 43, endpoint 165383779115 + 282429536481 z. -/
def route1707 : Chain :=
  ⟨⟨46356978495250, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46356978495250 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 4912814 (mod 8388608): B = 46363131539218 (mod 79164837199872), clock 43, endpoint 165405730799 + 282429536481 z. -/
def route1708 : Chain :=
  ⟨⟨46363131539218, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46363131539218 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 4912866 (mod 8388608): B = 46363622272786 (mod 79164837199872), clock 43, endpoint 55135827182 + 94143178827 z. -/
def route1709 : Chain :=
  ⟨⟨46363622272786, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46363622272786 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 4912938 (mod 8388608): B = 46364301750034 (mod 79164837199872), clock 43, endpoint 55136635220 + 94143178827 z. -/
def route1710 : Chain :=
  ⟨⟨46364301750034, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46364301750034 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 4913266 (mod 8388608): B = 46367397146386 (mod 79164837199872), clock 43, endpoint 165420948836 + 282429536481 z. -/
def route1711 : Chain :=
  ⟨⟨46367397146386, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46367397146386 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 4913752 (mod 8388608): B = 46371983617810 (mod 79164837199872), clock 43, endpoint 165437311592 + 282429536481 z. -/
def route1712 : Chain :=
  ⟨⟨46371983617810, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46371983617810 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 4913874 (mod 8388608): B = 46373134954258 (mod 79164837199872), clock 43, endpoint 496324257347 + 847288609443 z. -/
def route1713 : Chain :=
  ⟨⟨46373134954258, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46373134954258 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 4913879 (mod 8388608): B = 46373182140178 (mod 79164837199872), clock 43, endpoint 165441587456 + 282429536481 z. -/
def route1714 : Chain :=
  ⟨⟨46373182140178, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46373182140178 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 4914399 (mod 8388608): B = 46378089475858 (mod 79164837199872), clock 43, endpoint 55153031645 + 94143178827 z. -/
def route1715 : Chain :=
  ⟨⟨46378089475858, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46378089475858 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 4914465 (mod 8388608): B = 46378712330002 (mod 79164837199872), clock 43, endpoint 496383951107 + 847288609443 z. -/
def route1716 : Chain :=
  ⟨⟨46378712330002, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46378712330002 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 4915018 (mod 8388608): B = 46383931092754 (mod 79164837199872), clock 43, endpoint 6128886503 + 10460353203 z. -/
def route1717 : Chain :=
  ⟨⟨46383931092754, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46383931092754 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 4915026 (mod 8388608): B = 46384006590226 (mod 79164837199872), clock 43, endpoint 55160068304 + 94143178827 z. -/
def route1718 : Chain :=
  ⟨⟨46384006590226, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46384006590226 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 4915456 (mod 8388608): B = 46388064579346 (mod 79164837199872), clock 43, endpoint 496484046737 + 847288609443 z. -/
def route1719 : Chain :=
  ⟨⟨46388064579346, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46388064579346 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 4915535 (mod 8388608): B = 46388810116882 (mod 79164837199872), clock 43, endpoint 18388593560 + 31381059609 z. -/
def route1720 : Chain :=
  ⟨⟨46388810116882, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46388810116882 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 4915678 (mod 8388608): B = 46390159634194 (mod 79164837199872), clock 43, endpoint 165502156592 + 282429536481 z. -/
def route1721 : Chain :=
  ⟨⟨46390159634194, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46390159634194 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 4915682 (mod 8388608): B = 46390197382930 (mod 79164837199872), clock 43, endpoint 165502291265 + 282429536481 z. -/
def route1722 : Chain :=
  ⟨⟨46390197382930, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46390197382930 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 4916194 (mod 8388608): B = 46395029221138 (mod 79164837199872), clock 43, endpoint 496558588187 + 847288609443 z. -/
def route1723 : Chain :=
  ⟨⟨46395029221138, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46395029221138 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 4916210 (mod 8388608): B = 46395180216082 (mod 79164837199872), clock 43, endpoint 55173356030 + 94143178827 z. -/
def route1724 : Chain :=
  ⟨⟨46395180216082, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46395180216082 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 4916441 (mod 8388608): B = 46397360205586 (mod 79164837199872), clock 43, endpoint 6130660943 + 10460353203 z. -/
def route1725 : Chain :=
  ⟨⟨46397360205586, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46397360205586 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 4916592 (mod 8388608): B = 46398785220370 (mod 79164837199872), clock 43, endpoint 496598788046 + 847288609443 z. -/
def route1726 : Chain :=
  ⟨⟨46398785220370, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46398785220370 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 4916867 (mod 8388608): B = 46401380445970 (mod 79164837199872), clock 43, endpoint 496626564332 + 847288609443 z. -/
def route1727 : Chain :=
  ⟨⟨46401380445970, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46401380445970 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 4916950 (mod 8388608): B = 46402163732242 (mod 79164837199872), clock 43, endpoint 1489904843156 + 2541865828329 z. -/
def route1728 : Chain :=
  ⟨⟨46402163732242, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46402163732242 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 4917267 (mod 8388608): B = 46405155319570 (mod 79164837199872), clock 43, endpoint 1490000898602 + 2541865828329 z. -/
def route1729 : Chain :=
  ⟨⟨46405155319570, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46405155319570 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 4917674 (mod 8388608): B = 46408996253458 (mod 79164837199872), clock 43, endpoint 55189786124 + 94143178827 z. -/
def route1730 : Chain :=
  ⟨⟨46408996253458, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46408996253458 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 4918266 (mod 8388608): B = 46414583066386 (mod 79164837199872), clock 43, endpoint 55196429987 + 94143178827 z. -/
def route1731 : Chain :=
  ⟨⟨46414583066386, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46414583066386 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 4918362 (mod 8388608): B = 46415489036050 (mod 79164837199872), clock 43, endpoint 165592522106 + 282429536481 z. -/
def route1732 : Chain :=
  ⟨⟨46415489036050, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46415489036050 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 4919337 (mod 8388608): B = 46424690290450 (mod 79164837199872), clock 43, endpoint 165625348625 + 282429536481 z. -/
def route1733 : Chain :=
  ⟨⟨46424690290450, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46424690290450 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 4919341 (mod 8388608): B = 46424728039186 (mod 79164837199872), clock 43, endpoint 55208494433 + 94143178827 z. -/
def route1734 : Chain :=
  ⟨⟨46424728039186, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46424728039186 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 4919401 (mod 8388608): B = 46425294270226 (mod 79164837199872), clock 43, endpoint 6134351978 + 10460353203 z. -/
def route1735 : Chain :=
  ⟨⟨46425294270226, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46425294270226 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 4919480 (mod 8388608): B = 46426039807762 (mod 79164837199872), clock 43, endpoint 55210054394 + 94143178827 z. -/
def route1736 : Chain :=
  ⟨⟨46426039807762, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46426039807762 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 4919671 (mod 8388608): B = 46427842309906 (mod 79164837199872), clock 43, endpoint 496909781435 + 847288609443 z. -/
def route1737 : Chain :=
  ⟨⟨46427842309906, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46427842309906 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 4920039 (mod 8388608): B = 46431315193618 (mod 79164837199872), clock 43, endpoint 55216327907 + 94143178827 z. -/
def route1738 : Chain :=
  ⟨⟨46431315193618, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46431315193618 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 4920103 (mod 8388608): B = 46431919173394 (mod 79164837199872), clock 43, endpoint 165651138485 + 282429536481 z. -/
def route1739 : Chain :=
  ⟨⟨46431919173394, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46431919173394 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 4920157 (mod 8388608): B = 46432428781330 (mod 79164837199872), clock 43, endpoint 1490876609123 + 2541865828329 z. -/
def route1740 : Chain :=
  ⟨⟨46432428781330, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46432428781330 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 4920174 (mod 8388608): B = 46432589213458 (mod 79164837199872), clock 43, endpoint 496960586786 + 847288609443 z. -/
def route1741 : Chain :=
  ⟨⟨46432589213458, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46432589213458 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 4920211 (mod 8388608): B = 46432938389266 (mod 79164837199872), clock 43, endpoint 55218258218 + 94143178827 z. -/
def route1742 : Chain :=
  ⟨⟨46432938389266, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46432938389266 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 4920491 (mod 8388608): B = 46435580800786 (mod 79164837199872), clock 43, endpoint 55221400586 + 94143178827 z. -/
def route1743 : Chain :=
  ⟨⟨46435580800786, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46435580800786 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 4920541 (mod 8388608): B = 46436052659986 (mod 79164837199872), clock 43, endpoint 165665885168 + 282429536481 z. -/
def route1744 : Chain :=
  ⟨⟨46436052659986, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46436052659986 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 4920558 (mod 8388608): B = 46436213092114 (mod 79164837199872), clock 43, endpoint 496999372583 + 847288609443 z. -/
def route1745 : Chain :=
  ⟨⟨46436213092114, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46436213092114 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 4920563 (mod 8388608): B = 46436260278034 (mod 79164837199872), clock 43, endpoint 165666625868 + 282429536481 z. -/
def route1746 : Chain :=
  ⟨⟨46436260278034, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46436260278034 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 4920618 (mod 8388608): B = 46436779323154 (mod 79164837199872), clock 43, endpoint 18407608625 + 31381059609 z. -/
def route1747 : Chain :=
  ⟨⟨46436779323154, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46436779323154 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 4920963 (mod 8388608): B = 46440035151634 (mod 79164837199872), clock 43, endpoint 497040279473 + 847288609443 z. -/
def route1748 : Chain :=
  ⟨⟨46440035151634, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46440035151634 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 4921116 (mod 8388608): B = 46441479040786 (mod 79164837199872), clock 43, endpoint 55228414799 + 94143178827 z. -/
def route1749 : Chain :=
  ⟨⟨46441479040786, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46441479040786 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 4921539 (mod 8388608): B = 46445470969618 (mod 79164837199872), clock 43, endpoint 497098458164 + 847288609443 z. -/
def route1750 : Chain :=
  ⟨⟨46445470969618, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46445470969618 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 4921567 (mod 8388608): B = 46445735210770 (mod 79164837199872), clock 43, endpoint 497101286297 + 847288609443 z. -/
def route1751 : Chain :=
  ⟨⟨46445735210770, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46445735210770 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 4921758 (mod 8388608): B = 46447537712914 (mod 79164837199872), clock 43, endpoint 165706859396 + 282429536481 z. -/
def route1752 : Chain :=
  ⟨⟨46447537712914, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46447537712914 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 4922095 (mod 8388608): B = 46450718043922 (mod 79164837199872), clock 43, endpoint 55239401864 + 94143178827 z. -/
def route1753 : Chain :=
  ⟨⟨46450718043922, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46450718043922 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 4922706 (mod 8388608): B = 46456484163346 (mod 79164837199872), clock 43, endpoint 18415419653 + 31381059609 z. -/
def route1754 : Chain :=
  ⟨⟨46456484163346, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46456484163346 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 4922991 (mod 8388608): B = 46459173760786 (mod 79164837199872), clock 43, endpoint 6138828605 + 10460353203 z. -/
def route1755 : Chain :=
  ⟨⟨46459173760786, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46459173760786 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 4923263 (mod 8388608): B = 46461740674834 (mod 79164837199872), clock 43, endpoint 18417503342 + 31381059609 z. -/
def route1756 : Chain :=
  ⟨⟨46461740674834, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46461740674834 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 4923298 (mod 8388608): B = 46462070976274 (mod 79164837199872), clock 43, endpoint 18417634274 + 31381059609 z. -/
def route1757 : Chain :=
  ⟨⟨46462070976274, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46462070976274 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 4923795 (mod 8388608): B = 46466761256722 (mod 79164837199872), clock 43, endpoint 497326324709 + 847288609443 z. -/
def route1758 : Chain :=
  ⟨⟨46466761256722, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46466761256722 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 4924632 (mod 8388608): B = 46474660179730 (mod 79164837199872), clock 43, endpoint 55267873958 + 94143178827 z. -/
def route1759 : Chain :=
  ⟨⟨46474660179730, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46474660179730 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 4924676 (mod 8388608): B = 46475075415826 (mod 79164837199872), clock 43, endpoint 497415309824 + 847288609443 z. -/
def route1760 : Chain :=
  ⟨⟨46475075415826, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46475075415826 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 4924893 (mod 8388608): B = 46477123284754 (mod 79164837199872), clock 43, endpoint 165812409281 + 282429536481 z. -/
def route1761 : Chain :=
  ⟨⟨46477123284754, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46477123284754 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 4925808 (mod 8388608): B = 46485758308114 (mod 79164837199872), clock 43, endpoint 165843215705 + 282429536481 z. -/
def route1762 : Chain :=
  ⟨⟨46485758308114, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46485758308114 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 4925964 (mod 8388608): B = 46487230508818 (mod 79164837199872), clock 43, endpoint 497545403843 + 847288609443 z. -/
def route1763 : Chain :=
  ⟨⟨46487230508818, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46487230508818 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 4925971 (mod 8388608): B = 46487296569106 (mod 79164837199872), clock 43, endpoint 165848703626 + 282429536481 z. -/
def route1764 : Chain :=
  ⟨⟨46487296569106, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46487296569106 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 4926199 (mod 8388608): B = 46489448247058 (mod 79164837199872), clock 43, endpoint 55285459994 + 94143178827 z. -/
def route1765 : Chain :=
  ⟨⟨46489448247058, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46489448247058 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 4926269 (mod 8388608): B = 46490108849938 (mod 79164837199872), clock 43, endpoint 55286245586 + 94143178827 z. -/
def route1766 : Chain :=
  ⟨⟨46490108849938, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46490108849938 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 4926447 (mod 8388608): B = 46491788668690 (mod 79164837199872), clock 43, endpoint 6143138138 + 10460353203 z. -/
def route1767 : Chain :=
  ⟨⟨46491788668690, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46491788668690 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 4926505 (mod 8388608): B = 46492336025362 (mod 79164837199872), clock 43, endpoint 165866682458 + 282429536481 z. -/
def route1768 : Chain :=
  ⟨⟨46492336025362, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46492336025362 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 4926815 (mod 8388608): B = 46495261552402 (mod 79164837199872), clock 43, endpoint 18430791068 + 31381059609 z. -/
def route1769 : Chain :=
  ⟨⟨46495261552402, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46495261552402 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 4927719 (mod 8388608): B = 46503792766738 (mod 79164837199872), clock 43, endpoint 18434172854 + 31381059609 z. -/
def route1770 : Chain :=
  ⟨⟨46503792766738, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46503792766738 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 4927800 (mod 8388608): B = 46504557178642 (mod 79164837199872), clock 43, endpoint 55303427603 + 94143178827 z. -/
def route1771 : Chain :=
  ⟨⟨46504557178642, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46504557178642 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 4928384 (mod 8388608): B = 46510068494098 (mod 79164837199872), clock 43, endpoint 165929945051 + 282429536481 z. -/
def route1772 : Chain :=
  ⟨⟨46510068494098, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46510068494098 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 4928558 (mod 8388608): B = 46511710564114 (mod 79164837199872), clock 43, endpoint 165935803322 + 282429536481 z. -/
def route1773 : Chain :=
  ⟨⟨46511710564114, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46511710564114 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 4929185 (mod 8388608): B = 46517627678482 (mod 79164837199872), clock 43, endpoint 165956913299 + 282429536481 z. -/
def route1774 : Chain :=
  ⟨⟨46517627678482, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46517627678482 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 4929278 (mod 8388608): B = 46518505336594 (mod 79164837199872), clock 43, endpoint 165960044444 + 282429536481 z. -/
def route1775 : Chain :=
  ⟨⟨46518505336594, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46518505336594 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 4929774 (mod 8388608): B = 46523186179858 (mod 79164837199872), clock 43, endpoint 497930231648 + 847288609443 z. -/
def route1776 : Chain :=
  ⟨⟨46523186179858, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46523186179858 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 4929871 (mod 8388608): B = 46524101586706 (mod 79164837199872), clock 43, endpoint 165980009702 + 282429536481 z. -/
def route1777 : Chain :=
  ⟨⟨46524101586706, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46524101586706 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 4929904 (mod 8388608): B = 46524413013778 (mod 79164837199872), clock 43, endpoint 165981120752 + 282429536481 z. -/
def route1778 : Chain :=
  ⟨⟨46524413013778, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46524413013778 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 4929961 (mod 8388608): B = 46524950933266 (mod 79164837199872), clock 43, endpoint 6147519995 + 10460353203 z. -/
def route1779 : Chain :=
  ⟨⟨46524950933266, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46524950933266 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 4930174 (mod 8388608): B = 46526961053458 (mod 79164837199872), clock 43, endpoint 1493911900550 + 2541865828329 z. -/
def route1780 : Chain :=
  ⟨⟨46526961053458, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46526961053458 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 4930306 (mod 8388608): B = 46528206761746 (mod 79164837199872), clock 43, endpoint 18443850599 + 31381059609 z. -/
def route1781 : Chain :=
  ⟨⟨46528206761746, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46528206761746 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 4930550 (mod 8388608): B = 46530509434642 (mod 79164837199872), clock 43, endpoint 55334290142 + 94143178827 z. -/
def route1782 : Chain :=
  ⟨⟨46530509434642, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46530509434642 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 4930646 (mod 8388608): B = 46531415404306 (mod 79164837199872), clock 43, endpoint 1494054923168 + 2541865828329 z. -/
def route1783 : Chain :=
  ⟨⟨46531415404306, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46531415404306 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 4930768 (mod 8388608): B = 46532566740754 (mod 79164837199872), clock 43, endpoint 498030630293 + 847288609443 z. -/
def route1784 : Chain :=
  ⟨⟨46532566740754, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46532566740754 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 4931076 (mod 8388608): B = 46535473393426 (mod 79164837199872), clock 43, endpoint 166020579911 + 282429536481 z. -/
def route1785 : Chain :=
  ⟨⟨46535473393426, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46535473393426 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 4931316 (mod 8388608): B = 46537738317586 (mod 79164837199872), clock 43, endpoint 55342886762 + 94143178827 z. -/
def route1786 : Chain :=
  ⟨⟨46537738317586, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46537738317586 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 4931378 (mod 8388608): B = 46538323422994 (mod 79164837199872), clock 43, endpoint 166030747715 + 282429536481 z. -/
def route1787 : Chain :=
  ⟨⟨46538323422994, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46538323422994 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 4931421 (mod 8388608): B = 46538729221906 (mod 79164837199872), clock 43, endpoint 55344065150 + 94143178827 z. -/
def route1788 : Chain :=
  ⟨⟨46538729221906, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46538729221906 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 4931758 (mod 8388608): B = 46541909552914 (mod 79164837199872), clock 43, endpoint 18449282405 + 31381059609 z. -/
def route1789 : Chain :=
  ⟨⟨46541909552914, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46541909552914 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 4932028 (mod 8388608): B = 46544457592594 (mod 79164837199872), clock 43, endpoint 166052632061 + 282429536481 z. -/
def route1790 : Chain :=
  ⟨⟨46544457592594, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46544457592594 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 4932080 (mod 8388608): B = 46544948326162 (mod 79164837199872), clock 43, endpoint 498163148426 + 847288609443 z. -/
def route1791 : Chain :=
  ⟨⟨46544948326162, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46544948326162 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 4932470 (mod 8388608): B = 46548628827922 (mod 79164837199872), clock 43, endpoint 498202540247 + 847288609443 z. -/
def route1792 : Chain :=
  ⟨⟨46548628827922, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46548628827922 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 4932883 (mod 8388608): B = 46552526384914 (mod 79164837199872), clock 43, endpoint 55360472798 + 94143178827 z. -/
def route1793 : Chain :=
  ⟨⟨46552526384914, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46552526384914 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 4933289 (mod 8388608): B = 46556357881618 (mod 79164837199872), clock 43, endpoint 18455009744 + 31381059609 z. -/
def route1794 : Chain :=
  ⟨⟨46556357881618, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46556357881618 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 4933725 (mod 8388608): B = 46560472493842 (mod 79164837199872), clock 43, endpoint 55369922348 + 94143178827 z. -/
def route1795 : Chain :=
  ⟨⟨46560472493842, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46560472493842 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 4933739 (mod 8388608): B = 46560604614418 (mod 79164837199872), clock 43, endpoint 498330715178 + 847288609443 z. -/
def route1796 : Chain :=
  ⟨⟨46560604614418, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46560604614418 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 4933849 (mod 8388608): B = 46561642704658 (mod 79164837199872), clock 43, endpoint 18457104656 + 31381059609 z. -/
def route1797 : Chain :=
  ⟨⟨46561642704658, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46561642704658 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 4934091 (mod 8388608): B = 46563926503186 (mod 79164837199872), clock 43, endpoint 18458009957 + 31381059609 z. -/
def route1798 : Chain :=
  ⟨⟨46563926503186, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46563926503186 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 4934311 (mod 8388608): B = 46566002683666 (mod 79164837199872), clock 43, endpoint 55376498873 + 94143178827 z. -/
def route1799 : Chain :=
  ⟨⟨46566002683666, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46566002683666 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 4934327 (mod 8388608): B = 46566153678610 (mod 79164837199872), clock 43, endpoint 166130035310 + 282429536481 z. -/
def route1800 : Chain :=
  ⟨⟨46566153678610, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46566153678610 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 4934632 (mod 8388608): B = 46569032019730 (mod 79164837199872), clock 43, endpoint 498420912350 + 847288609443 z. -/
def route1801 : Chain :=
  ⟨⟨46569032019730, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46569032019730 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 4934779 (mod 8388608): B = 46570419285778 (mod 79164837199872), clock 43, endpoint 166145253347 + 282429536481 z. -/
def route1802 : Chain :=
  ⟨⟨46570419285778, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46570419285778 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 4935108 (mod 8388608): B = 46573524119314 (mod 79164837199872), clock 43, endpoint 498468990575 + 847288609443 z. -/
def route1803 : Chain :=
  ⟨⟨46573524119314, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46573524119314 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 4935137 (mod 8388608): B = 46573797797650 (mod 79164837199872), clock 43, endpoint 6153974318 + 10460353203 z. -/
def route1804 : Chain :=
  ⟨⟨46573797797650, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46573797797650 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 4935950 (mod 8388608): B = 46581470228242 (mod 79164837199872), clock 43, endpoint 55394892947 + 94143178827 z. -/
def route1805 : Chain :=
  ⟨⟨46581470228242, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46581470228242 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 4936147 (mod 8388608): B = 46583329353490 (mod 79164837199872), clock 43, endpoint 166191311477 + 282429536481 z. -/
def route1806 : Chain :=
  ⟨⟨46583329353490, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46583329353490 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 4936460 (mod 8388608): B = 46586283192082 (mod 79164837199872), clock 43, endpoint 166201849631 + 282429536481 z. -/
def route1807 : Chain :=
  ⟨⟨46586283192082, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46586283192082 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 4936491 (mod 8388608): B = 46586575744786 (mod 79164837199872), clock 43, endpoint 18466988150 + 31381059609 z. -/
def route1808 : Chain :=
  ⟨⟨46586575744786, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46586575744786 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 4936609 (mod 8388608): B = 46587689332498 (mod 79164837199872), clock 43, endpoint 55402288733 + 94143178827 z. -/
def route1809 : Chain :=
  ⟨⟨46587689332498, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46587689332498 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 4936638 (mod 8388608): B = 46587963010834 (mod 79164837199872), clock 43, endpoint 166207842575 + 282429536481 z. -/
def route1810 : Chain :=
  ⟨⟨46587963010834, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46587963010834 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 4936841 (mod 8388608): B = 46589878759186 (mod 79164837199872), clock 43, endpoint 18468297470 + 31381059609 z. -/
def route1811 : Chain :=
  ⟨⟨46589878759186, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46589878759186 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 4937181 (mod 8388608): B = 46593087401746 (mod 79164837199872), clock 43, endpoint 166226124422 + 282429536481 z. -/
def route1812 : Chain :=
  ⟨⟨46593087401746, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46593087401746 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 4937234 (mod 8388608): B = 46593587572498 (mod 79164837199872), clock 43, endpoint 55409302946 + 94143178827 z. -/
def route1813 : Chain :=
  ⟨⟨46593587572498, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46593587572498 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 4937328 (mod 8388608): B = 46594474667794 (mod 79164837199872), clock 43, endpoint 18470119295 + 31381059609 z. -/
def route1814 : Chain :=
  ⟨⟨46594474667794, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46594474667794 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 4937634 (mod 8388608): B = 46597362446098 (mod 79164837199872), clock 43, endpoint 166241376128 + 282429536481 z. -/
def route1815 : Chain :=
  ⟨⟨46597362446098, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46597362446098 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 4937739 (mod 8388608): B = 46598353350418 (mod 79164837199872), clock 43, endpoint 166244911292 + 282429536481 z. -/
def route1816 : Chain :=
  ⟨⟨46598353350418, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46598353350418 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 4937774 (mod 8388608): B = 46598683651858 (mod 79164837199872), clock 43, endpoint 166246089680 + 282429536481 z. -/
def route1817 : Chain :=
  ⟨⟨46598683651858, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46598683651858 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 4937993 (mod 8388608): B = 46600750395154 (mod 79164837199872), clock 43, endpoint 18472607003 + 31381059609 z. -/
def route1818 : Chain :=
  ⟨⟨46600750395154, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46600750395154 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 4938468 (mod 8388608): B = 46605233057554 (mod 79164837199872), clock 43, endpoint 166269455426 + 282429536481 z. -/
def route1819 : Chain :=
  ⟨⟨46605233057554, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46605233057554 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 4938975 (mod 8388608): B = 46610017709842 (mod 79164837199872), clock 43, endpoint 55428841739 + 94143178827 z. -/
def route1820 : Chain :=
  ⟨⟨46610017709842, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46610017709842 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 4939267 (mod 8388608): B = 46612773367570 (mod 79164837199872), clock 43, endpoint 498889069010 + 847288609443 z. -/
def route1821 : Chain :=
  ⟨⟨46612773367570, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46612773367570 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 4939631 (mod 8388608): B = 46616208502546 (mod 79164837199872), clock 43, endpoint 2053192736 + 3486784401 z. -/
def route1822 : Chain :=
  ⟨⟨46616208502546, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46616208502546 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 4939826 (mod 8388608): B = 46618048753426 (mod 79164837199872), clock 43, endpoint 166315176875 + 282429536481 z. -/
def route1823 : Chain :=
  ⟨⟨46618048753426, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46618048753426 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 4940254 (mod 8388608): B = 46622087868178 (mod 79164837199872), clock 43, endpoint 1496966281868 + 2541865828329 z. -/
def route1824 : Chain :=
  ⟨⟨46622087868178, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46622087868178 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 4940363 (mod 8388608): B = 46623116521234 (mod 79164837199872), clock 43, endpoint 166333256711 + 282429536481 z. -/
def route1825 : Chain :=
  ⟨⟨46623116521234, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46623116521234 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 4940544 (mod 8388608): B = 46624824651538 (mod 79164837199872), clock 43, endpoint 1497054155933 + 2541865828329 z. -/
def route1826 : Chain :=
  ⟨⟨46624824651538, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46624824651538 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 4941011 (mod 8388608): B = 46629231816466 (mod 79164837199872), clock 43, endpoint 166355073722 + 282429536481 z. -/
def route1827 : Chain :=
  ⟨⟨46629231816466, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46629231816466 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 4941372 (mod 8388608): B = 46632638639890 (mod 79164837199872), clock 43, endpoint 1497305051540 + 2541865828329 z. -/
def route1828 : Chain :=
  ⟨⟨46632638639890, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46632638639890 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 4941545 (mod 8388608): B = 46634271272722 (mod 79164837199872), clock 43, endpoint 18485894729 + 31381059609 z. -/
def route1829 : Chain :=
  ⟨⟨46634271272722, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46634271272722 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 4941552 (mod 8388608): B = 46634337333010 (mod 79164837199872), clock 43, endpoint 55457762744 + 94143178827 z. -/
def route1830 : Chain :=
  ⟨⟨46634337333010, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46634337333010 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 4941567 (mod 8388608): B = 46634478890770 (mod 79164837199872), clock 43, endpoint 166373793254 + 282429536481 z. -/
def route1831 : Chain :=
  ⟨⟨46634478890770, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46634478890770 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 4941784 (mod 8388608): B = 46636526759698 (mod 79164837199872), clock 43, endpoint 18486788807 + 31381059609 z. -/
def route1832 : Chain :=
  ⟨⟨46636526759698, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46636526759698 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 4942109 (mod 8388608): B = 46639593844498 (mod 79164837199872), clock 43, endpoint 55464013811 + 94143178827 z. -/
def route1833 : Chain :=
  ⟨⟨46639593844498, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46639593844498 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 4942144 (mod 8388608): B = 46639924145938 (mod 79164837199872), clock 43, endpoint 55464406607 + 94143178827 z. -/
def route1834 : Chain :=
  ⟨⟨46639924145938, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46639924145938 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 4942212 (mod 8388608): B = 46640565874450 (mod 79164837199872), clock 43, endpoint 55465169753 + 94143178827 z. -/
def route1835 : Chain :=
  ⟨⟨46640565874450, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46640565874450 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 4942385 (mod 8388608): B = 46642198507282 (mod 79164837199872), clock 43, endpoint 18489037097 + 31381059609 z. -/
def route1836 : Chain :=
  ⟨⟨46642198507282, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46642198507282 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 4942414 (mod 8388608): B = 46642472185618 (mod 79164837199872), clock 43, endpoint 18489145583 + 31381059609 z. -/
def route1837 : Chain :=
  ⟨⟨46642472185618, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46642472185618 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 4942448 (mod 8388608): B = 46642793049874 (mod 79164837199872), clock 43, endpoint 166403454959 + 282429536481 z. -/
def route1838 : Chain :=
  ⟨⟨46642793049874, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46642793049874 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 4942653 (mod 8388608): B = 46644727672594 (mod 79164837199872), clock 43, endpoint 18490039661 + 31381059609 z. -/
def route1839 : Chain :=
  ⟨⟨46644727672594, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46644727672594 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 4942908 (mod 8388608): B = 46647134154514 (mod 79164837199872), clock 43, endpoint 55472980781 + 94143178827 z. -/
def route1840 : Chain :=
  ⟨⟨46647134154514, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46647134154514 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 4943005 (mod 8388608): B = 46648049561362 (mod 79164837199872), clock 43, endpoint 6163785488 + 10460353203 z. -/
def route1841 : Chain :=
  ⟨⟨46648049561362, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46648049561362 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 4943713 (mod 8388608): B = 46654731087634 (mod 79164837199872), clock 43, endpoint 55482015089 + 94143178827 z. -/
def route1842 : Chain :=
  ⟨⟨46654731087634, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46654731087634 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 4943866 (mod 8388608): B = 46656174976786 (mod 79164837199872), clock 43, endpoint 166451196503 + 282429536481 z. -/
def route1843 : Chain :=
  ⟨⟨46656174976786, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46656174976786 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 4943918 (mod 8388608): B = 46656665710354 (mod 79164837199872), clock 43, endpoint 55484315750 + 94143178827 z. -/
def route1844 : Chain :=
  ⟨⟨46656665710354, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46656665710354 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 4944685 (mod 8388608): B = 46663904030482 (mod 79164837199872), clock 43, endpoint 6165880400 + 10460353203 z. -/
def route1845 : Chain :=
  ⟨⟨46663904030482, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46663904030482 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 4945024 (mod 8388608): B = 46667103235858 (mod 79164837199872), clock 43, endpoint 166490184305 + 282429536481 z. -/
def route1846 : Chain :=
  ⟨⟨46667103235858, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46667103235858 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 4945092 (mod 8388608): B = 46667744964370 (mod 79164837199872), clock 43, endpoint 499477421231 + 847288609443 z. -/
def route1847 : Chain :=
  ⟨⟨46667744964370, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46667744964370 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 4945501 (mod 8388608): B = 46671604772626 (mod 79164837199872), clock 43, endpoint 166506244049 + 282429536481 z. -/
def route1848 : Chain :=
  ⟨⟨46671604772626, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46671604772626 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 4945537 (mod 8388608): B = 46671944511250 (mod 79164837199872), clock 43, endpoint 166507456106 + 282429536481 z. -/
def route1849 : Chain :=
  ⟨⟨46671944511250, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46671944511250 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 4946660 (mod 8388608): B = 46682542468882 (mod 79164837199872), clock 43, endpoint 166545265520 + 282429536481 z. -/
def route1850 : Chain :=
  ⟨⟨46682542468882, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46682542468882 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 4946762 (mod 8388608): B = 46683505061650 (mod 79164837199872), clock 43, endpoint 18505411076 + 31381059609 z. -/
def route1851 : Chain :=
  ⟨⟨46683505061650, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46683505061650 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 4946979 (mod 8388608): B = 46685552930578 (mod 79164837199872), clock 43, endpoint 499668017051 + 847288609443 z. -/
def route1852 : Chain :=
  ⟨⟨46685552930578, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46685552930578 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 4947016 (mod 8388608): B = 46685902106386 (mod 79164837199872), clock 43, endpoint 55519083803 + 94143178827 z. -/
def route1853 : Chain :=
  ⟨⟨46685902106386, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46685902106386 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 4947122 (mod 8388608): B = 46686902447890 (mod 79164837199872), clock 43, endpoint 55520273414 + 94143178827 z. -/
def route1854 : Chain :=
  ⟨⟨46686902447890, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46686902447890 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 4947124 (mod 8388608): B = 46686921322258 (mod 79164837199872), clock 43, endpoint 166560887576 + 282429536481 z. -/
def route1855 : Chain :=
  ⟨⟨46686921322258, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46686921322258 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 4948513 (mod 8388608): B = 46700029570834 (mod 79164837199872), clock 43, endpoint 55535884247 + 94143178827 z. -/
def route1856 : Chain :=
  ⟨⟨46700029570834, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46700029570834 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 4948644 (mod 8388608): B = 46701265841938 (mod 79164837199872), clock 43, endpoint 166612063277 + 282429536481 z. -/
def route1857 : Chain :=
  ⟨⟨46701265841938, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46701265841938 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 4948668 (mod 8388608): B = 46701492334354 (mod 79164837199872), clock 43, endpoint 166612871315 + 282429536481 z. -/
def route1858 : Chain :=
  ⟨⟨46701492334354, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46701492334354 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 4948703 (mod 8388608): B = 46701822635794 (mod 79164837199872), clock 43, endpoint 166614049703 + 282429536481 z. -/
def route1859 : Chain :=
  ⟨⟨46701822635794, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46701822635794 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 4948804 (mod 8388608): B = 46702775791378 (mod 79164837199872), clock 43, endpoint 499852350578 + 847288609443 z. -/
def route1860 : Chain :=
  ⟨⟨46702775791378, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46702775791378 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 4949190 (mod 8388608): B = 46706418544402 (mod 79164837199872), clock 43, endpoint 166630446128 + 282429536481 z. -/
def route1861 : Chain :=
  ⟨⟨46706418544402, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46706418544402 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 4949314 (mod 8388608): B = 46707588755218 (mod 79164837199872), clock 43, endpoint 55544873663 + 94143178827 z. -/
def route1862 : Chain :=
  ⟨⟨46707588755218, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46707588755218 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 4949802 (mod 8388608): B = 46712194101010 (mod 79164837199872), clock 43, endpoint 55550350361 + 94143178827 z. -/
def route1863 : Chain :=
  ⟨⟨46712194101010, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46712194101010 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 4949891 (mod 8388608): B = 46713034010386 (mod 79164837199872), clock 43, endpoint 499962142658 + 847288609443 z. -/
def route1864 : Chain :=
  ⟨⟨46713034010386, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46713034010386 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 4950384 (mod 8388608): B = 46717686542098 (mod 79164837199872), clock 43, endpoint 1500035813885 + 2541865828329 z. -/
def route1865 : Chain :=
  ⟨⟨46717686542098, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46717686542098 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 4950989 (mod 8388608): B = 46723396038418 (mod 79164837199872), clock 43, endpoint 55563671756 + 94143178827 z. -/
def route1866 : Chain :=
  ⟨⟨46723396038418, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46723396038418 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 4951089 (mod 8388608): B = 46724339756818 (mod 79164837199872), clock 43, endpoint 55564794029 + 94143178827 z. -/
def route1867 : Chain :=
  ⟨⟨46724339756818, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46724339756818 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 4951156 (mod 8388608): B = 46724972048146 (mod 79164837199872), clock 43, endpoint 500089913570 + 847288609443 z. -/
def route1868 : Chain :=
  ⟨⟨46724972048146, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46724972048146 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 4951191 (mod 8388608): B = 46725302349586 (mod 79164837199872), clock 43, endpoint 500093448734 + 847288609443 z. -/
def route1869 : Chain :=
  ⟨⟨46725302349586, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46725302349586 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 4951314 (mod 8388608): B = 46726463123218 (mod 79164837199872), clock 43, endpoint 1500317616935 + 2541865828329 z. -/
def route1870 : Chain :=
  ⟨⟨46726463123218, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46726463123218 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 4951775 (mod 8388608): B = 46730813665042 (mod 79164837199872), clock 43, endpoint 18524164277 + 31381059609 z. -/
def route1871 : Chain :=
  ⟨⟨46730813665042, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46730813665042 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 4951960 (mod 8388608): B = 46732559544082 (mod 79164837199872), clock 43, endpoint 55574569037 + 94143178827 z. -/
def route1872 : Chain :=
  ⟨⟨46732559544082, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46732559544082 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 4952356 (mod 8388608): B = 46736296668946 (mod 79164837199872), clock 43, endpoint 500211119177 + 847288609443 z. -/
def route1873 : Chain :=
  ⟨⟨46736296668946, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46736296668946 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 4952765 (mod 8388608): B = 46740156477202 (mod 79164837199872), clock 43, endpoint 55583603345 + 94143178827 z. -/
def route1874 : Chain :=
  ⟨⟨46740156477202, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46740156477202 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 4953042 (mod 8388608): B = 46742770577170 (mod 79164837199872), clock 43, endpoint 55586712044 + 94143178827 z. -/
def route1875 : Chain :=
  ⟨⟨46742770577170, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46742770577170 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 4953076 (mod 8388608): B = 46743091441426 (mod 79164837199872), clock 43, endpoint 1500851527625 + 2541865828329 z. -/
def route1876 : Chain :=
  ⟨⟨46743091441426, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46743091441426 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 4953106 (mod 8388608): B = 46743374556946 (mod 79164837199872), clock 43, endpoint 500286872684 + 847288609443 z. -/
def route1877 : Chain :=
  ⟨⟨46743374556946, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46743374556946 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 4953386 (mod 8388608): B = 46746016968466 (mod 79164837199872), clock 43, endpoint 500315153996 + 847288609443 z. -/
def route1878 : Chain :=
  ⟨⟨46746016968466, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46746016968466 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 4953470 (mod 8388608): B = 46746809691922 (mod 79164837199872), clock 43, endpoint 500323638383 + 847288609443 z. -/
def route1879 : Chain :=
  ⟨⟨46746809691922, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46746809691922 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 4954210 (mod 8388608): B = 46753793208082 (mod 79164837199872), clock 43, endpoint 18533273402 + 31381059609 z. -/
def route1880 : Chain :=
  ⟨⟨46753793208082, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46753793208082 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 4954989 (mod 8388608): B = 46761144774418 (mod 79164837199872), clock 43, endpoint 55608562721 + 94143178827 z. -/
def route1881 : Chain :=
  ⟨⟨46761144774418, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46761144774418 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 4955410 (mod 8388608): B = 46765117828882 (mod 79164837199872), clock 43, endpoint 55613287496 + 94143178827 z. -/
def route1882 : Chain :=
  ⟨⟨46765117828882, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46765117828882 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 4955438 (mod 8388608): B = 46765382070034 (mod 79164837199872), clock 43, endpoint 500522415581 + 847288609443 z. -/
def route1883 : Chain :=
  ⟨⟨46765382070034, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46765382070034 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 4955580 (mod 8388608): B = 46766722150162 (mod 79164837199872), clock 43, endpoint 55615195361 + 94143178827 z. -/
def route1884 : Chain :=
  ⟨⟨46766722150162, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46766722150162 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 4955647 (mod 8388608): B = 46767354441490 (mod 79164837199872), clock 43, endpoint 500543525558 + 847288609443 z. -/
def route1885 : Chain :=
  ⟨⟨46767354441490, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46767354441490 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 4955662 (mod 8388608): B = 46767495999250 (mod 79164837199872), clock 43, endpoint 500545040627 + 847288609443 z. -/
def route1886 : Chain :=
  ⟨⟨46767495999250, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46767495999250 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 4955856 (mod 8388608): B = 46769326812946 (mod 79164837199872), clock 43, endpoint 500564635535 + 847288609443 z. -/
def route1887 : Chain :=
  ⟨⟨46769326812946, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46769326812946 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 4955966 (mod 8388608): B = 46770364903186 (mod 79164837199872), clock 43, endpoint 166858582016 + 282429536481 z. -/
def route1888 : Chain :=
  ⟨⟨46770364903186, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46770364903186 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 4956082 (mod 8388608): B = 46771459616530 (mod 79164837199872), clock 43, endpoint 1501762387772 + 2541865828329 z. -/
def route1889 : Chain :=
  ⟨⟨46771459616530, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46771459616530 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 4956365 (mod 8388608): B = 46774130339602 (mod 79164837199872), clock 43, endpoint 166872015641 + 282429536481 z. -/
def route1890 : Chain :=
  ⟨⟨46774130339602, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46774130339602 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 4957160 (mod 8388608): B = 46781632900882 (mod 79164837199872), clock 43, endpoint 500696345627 + 847288609443 z. -/
def route1891 : Chain :=
  ⟨⟨46781632900882, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46781632900882 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 4957371 (mod 8388608): B = 46783624146706 (mod 79164837199872), clock 43, endpoint 166905885872 + 282429536481 z. -/
def route1892 : Chain :=
  ⟨⟨46783624146706, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46783624146706 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 4957703 (mod 8388608): B = 46786757291794 (mod 79164837199872), clock 43, endpoint 55639021241 + 94143178827 z. -/
def route1893 : Chain :=
  ⟨⟨46786757291794, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46786757291794 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 4957775 (mod 8388608): B = 46787436769042 (mod 79164837199872), clock 43, endpoint 55639829279 + 94143178827 z. -/
def route1894 : Chain :=
  ⟨⟨46787436769042, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46787436769042 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 4957904 (mod 8388608): B = 46788654165778 (mod 79164837199872), clock 43, endpoint 166923831035 + 282429536481 z. -/
def route1895 : Chain :=
  ⟨⟨46788654165778, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46788654165778 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 4957991 (mod 8388608): B = 46789475200786 (mod 79164837199872), clock 43, endpoint 500780280512 + 847288609443 z. -/
def route1896 : Chain :=
  ⟨⟨46789475200786, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46789475200786 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 4957998 (mod 8388608): B = 46789541261074 (mod 79164837199872), clock 43, endpoint 166926995849 + 282429536481 z. -/
def route1897 : Chain :=
  ⟨⟨46789541261074, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46789541261074 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 4958141 (mod 8388608): B = 46790890778386 (mod 79164837199872), clock 43, endpoint 166931810408 + 282429536481 z. -/
def route1898 : Chain :=
  ⟨⟨46790890778386, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46790890778386 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 4958637 (mod 8388608): B = 46795571621650 (mod 79164837199872), clock 43, endpoint 18549834428 + 31381059609 z. -/
def route1899 : Chain :=
  ⟨⟨46795571621650, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46795571621650 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 4959229 (mod 8388608): B = 46801158434578 (mod 79164837199872), clock 43, endpoint 18552049049 + 31381059609 z. -/
def route1900 : Chain :=
  ⟨⟨46801158434578, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46801158434578 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 4959239 (mod 8388608): B = 46801252806418 (mod 79164837199872), clock 43, endpoint 55656259373 + 94143178827 z. -/
def route1901 : Chain :=
  ⟨⟨46801252806418, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46801252806418 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 4959308 (mod 8388608): B = 46801903972114 (mod 79164837199872), clock 43, endpoint 166971101222 + 282429536481 z. -/
def route1902 : Chain :=
  ⟨⟨46801903972114, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46801903972114 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 4959703 (mod 8388608): B = 46805631659794 (mod 79164837199872), clock 43, endpoint 166984400171 + 282429536481 z. -/
def route1903 : Chain :=
  ⟨⟨46805631659794, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46805631659794 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 4960098 (mod 8388608): B = 46809359347474 (mod 79164837199872), clock 43, endpoint 18555299903 + 31381059609 z. -/
def route1904 : Chain :=
  ⟨⟨46809359347474, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46809359347474 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 4960132 (mod 8388608): B = 46809680211730 (mod 79164837199872), clock 43, endpoint 166998843839 + 282429536481 z. -/
def route1905 : Chain :=
  ⟨⟨46809680211730, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46809680211730 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 4960191 (mod 8388608): B = 46810237005586 (mod 79164837199872), clock 43, endpoint 167000830265 + 282429536481 z. -/
def route1906 : Chain :=
  ⟨⟨46810237005586, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46810237005586 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 4960413 (mod 8388608): B = 46812332060434 (mod 79164837199872), clock 43, endpoint 18556478291 + 31381059609 z. -/
def route1907 : Chain :=
  ⟨⟨46812332060434, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46812332060434 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 4960617 (mod 8388608): B = 46814257245970 (mod 79164837199872), clock 43, endpoint 18557241437 + 31381059609 z. -/
def route1908 : Chain :=
  ⟨⟨46814257245970, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46814257245970 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 4960702 (mod 8388608): B = 46815059406610 (mod 79164837199872), clock 43, endpoint 501054104180 + 847288609443 z. -/
def route1909 : Chain :=
  ⟨⟨46815059406610, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46815059406610 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 4960939 (mod 8388608): B = 46817296019218 (mod 79164837199872), clock 43, endpoint 501078042290 + 847288609443 z. -/
def route1910 : Chain :=
  ⟨⟨46817296019218, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46817296019218 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 4960979 (mod 8388608): B = 46817673506578 (mod 79164837199872), clock 43, endpoint 167027360825 + 282429536481 z. -/
def route1911 : Chain :=
  ⟨⟨46817673506578, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46817673506578 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 4961211 (mod 8388608): B = 46819862933266 (mod 79164837199872), clock 43, endpoint 167035171853 + 282429536481 z. -/
def route1912 : Chain :=
  ⟨⟨46819862933266, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46819862933266 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 4961340 (mod 8388608): B = 46821080330002 (mod 79164837199872), clock 43, endpoint 167039515055 + 282429536481 z. -/
def route1913 : Chain :=
  ⟨⟨46821080330002, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46821080330002 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 4962301 (mod 8388608): B = 46830149463826 (mod 79164837199872), clock 43, endpoint 55690623407 + 94143178827 z. -/
def route1914 : Chain :=
  ⟨⟨46830149463826, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46830149463826 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 4962499 (mod 8388608): B = 46832018026258 (mod 79164837199872), clock 43, endpoint 167078536526 + 282429536481 z. -/
def route1915 : Chain :=
  ⟨⟨46832018026258, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46832018026258 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 4963091 (mod 8388608): B = 46837604839186 (mod 79164837199872), clock 43, endpoint 167098468115 + 282429536481 z. -/
def route1916 : Chain :=
  ⟨⟨46837604839186, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46837604839186 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 4963211 (mod 8388608): B = 46838737301266 (mod 79164837199872), clock 43, endpoint 55700836103 + 94143178827 z. -/
def route1917 : Chain :=
  ⟨⟨46838737301266, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46838737301266 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 4963262 (mod 8388608): B = 46839218597650 (mod 79164837199872), clock 43, endpoint 18567136154 + 31381059609 z. -/
def route1918 : Chain :=
  ⟨⟨46839218597650, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46839218597650 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 4963672 (mod 8388608): B = 46843087843090 (mod 79164837199872), clock 43, endpoint 167118029354 + 282429536481 z. -/
def route1919 : Chain :=
  ⟨⟨46843087843090, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46843087843090 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 4963822 (mod 8388608): B = 46844503420690 (mod 79164837199872), clock 43, endpoint 167123079587 + 282429536481 z. -/
def route1920 : Chain :=
  ⟨⟨46844503420690, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46844503420690 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 4964540 (mod 8388608): B = 46851279318802 (mod 79164837199872), clock 43, endpoint 501441760115 + 847288609443 z. -/
def route1921 : Chain :=
  ⟨⟨46851279318802, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46851279318802 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 4964727 (mod 8388608): B = 46853044072210 (mod 79164837199872), clock 43, endpoint 167153549330 + 282429536481 z. -/
def route1922 : Chain :=
  ⟨⟨46853044072210, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46853044072210 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 4965038 (mod 8388608): B = 46855979036434 (mod 79164837199872), clock 43, endpoint 18573780017 + 31381059609 z. -/
def route1923 : Chain :=
  ⟨⟨46855979036434, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46855979036434 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 4965118 (mod 8388608): B = 46856734011154 (mod 79164837199872), clock 43, endpoint 55722237869 + 94143178827 z. -/
def route1924 : Chain :=
  ⟨⟨46856734011154, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46856734011154 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 4965123 (mod 8388608): B = 46856781197074 (mod 79164837199872), clock 43, endpoint 501500645840 + 847288609443 z. -/
def route1925 : Chain :=
  ⟨⟨46856781197074, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46856781197074 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 4966089 (mod 8388608): B = 46865897516818 (mod 79164837199872), clock 43, endpoint 167199405452 + 282429536481 z. -/
def route1926 : Chain :=
  ⟨⟨46865897516818, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46865897516818 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 4966144 (mod 8388608): B = 46866416561938 (mod 79164837199872), clock 43, endpoint 501603771611 + 847288609443 z. -/
def route1927 : Chain :=
  ⟨⟨46866416561938, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46866416561938 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 4966387 (mod 8388608): B = 46868709797650 (mod 79164837199872), clock 43, endpoint 167209438583 + 282429536481 z. -/
def route1928 : Chain :=
  ⟨⟨46868709797650, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46868709797650 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 4966601 (mod 8388608): B = 46870729355026 (mod 79164837199872), clock 43, endpoint 501649930748 + 847288609443 z. -/
def route1929 : Chain :=
  ⟨⟨46870729355026, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46870729355026 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 4966685 (mod 8388608): B = 46871522078482 (mod 79164837199872), clock 43, endpoint 55739823905 + 94143178827 z. -/
def route1930 : Chain :=
  ⟨⟨46871522078482, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46871522078482 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 4967242 (mod 8388608): B = 46876778589970 (mod 79164837199872), clock 43, endpoint 55746074972 + 94143178827 z. -/
def route1931 : Chain :=
  ⟨⟨46876778589970, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46876778589970 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 4967594 (mod 8388608): B = 46880100478738 (mod 79164837199872), clock 43, endpoint 55750025378 + 94143178827 z. -/
def route1932 : Chain :=
  ⟨⟨46880100478738, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46880100478738 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 4967646 (mod 8388608): B = 46880591212306 (mod 79164837199872), clock 43, endpoint 501755480630 + 847288609443 z. -/
def route1933 : Chain :=
  ⟨⟨46880591212306, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46880591212306 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 4967694 (mod 8388608): B = 46881044197138 (mod 79164837199872), clock 43, endpoint 55751147651 + 94143178827 z. -/
def route1934 : Chain :=
  ⟨⟨46881044197138, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46881044197138 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 4967700 (mod 8388608): B = 46881100820242 (mod 79164837199872), clock 43, endpoint 501760934882 + 847288609443 z. -/
def route1935 : Chain :=
  ⟨⟨46881100820242, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46881100820242 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 4967798 (mod 8388608): B = 46882025664274 (mod 79164837199872), clock 43, endpoint 55752314816 + 94143178827 z. -/
def route1936 : Chain :=
  ⟨⟨46882025664274, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46882025664274 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 4968150 (mod 8388608): B = 46885347553042 (mod 79164837199872), clock 43, endpoint 167268795662 + 282429536481 z. -/
def route1937 : Chain :=
  ⟨⟨46885347553042, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46885347553042 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 4968234 (mod 8388608): B = 46886140276498 (mod 79164837199872), clock 43, endpoint 167271623795 + 282429536481 z. -/
def route1938 : Chain :=
  ⟨⟨46886140276498, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46886140276498 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 4968321 (mod 8388608): B = 46886961311506 (mod 79164837199872), clock 43, endpoint 55758184310 + 94143178827 z. -/
def route1939 : Chain :=
  ⟨⟨46886961311506, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46886961311506 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 4968442 (mod 8388608): B = 46888103210770 (mod 79164837199872), clock 43, endpoint 167278626785 + 282429536481 z. -/
def route1940 : Chain :=
  ⟨⟨46888103210770, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46888103210770 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 4969148 (mod 8388608): B = 46894765862674 (mod 79164837199872), clock 43, endpoint 167302396550 + 282429536481 z. -/
def route1941 : Chain :=
  ⟨⟨46894765862674, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46894765862674 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 4969369 (mod 8388608): B = 46896851480338 (mod 79164837199872), clock 43, endpoint 167309837228 + 282429536481 z. -/
def route1942 : Chain :=
  ⟨⟨46896851480338, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46896851480338 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 4969659 (mod 8388608): B = 46899588263698 (mod 79164837199872), clock 43, endpoint 167319601013 + 282429536481 z. -/
def route1943 : Chain :=
  ⟨⟨46899588263698, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46899588263698 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 4969838 (mod 8388608): B = 46901277519634 (mod 79164837199872), clock 43, endpoint 501976882874 + 847288609443 z. -/
def route1944 : Chain :=
  ⟨⟨46901277519634, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46901277519634 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 4970390 (mod 8388608): B = 46906486845202 (mod 79164837199872), clock 43, endpoint 167344212485 + 282429536481 z. -/
def route1945 : Chain :=
  ⟨⟨46906486845202, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46906486845202 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 4971025 (mod 8388608): B = 46912479457042 (mod 79164837199872), clock 43, endpoint 18596176868 + 31381059609 z. -/
def route1946 : Chain :=
  ⟨⟨46912479457042, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46912479457042 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 4971643 (mod 8388608): B = 46918311636754 (mod 79164837199872), clock 43, endpoint 1506477588932 + 2541865828329 z. -/
def route1947 : Chain :=
  ⟨⟨46918311636754, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46918311636754 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 4971652 (mod 8388608): B = 46918396571410 (mod 79164837199872), clock 43, endpoint 502160105351 + 847288609443 z. -/
def route1948 : Chain :=
  ⟨⟨46918396571410, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46918396571410 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 4971698 (mod 8388608): B = 46918830681874 (mod 79164837199872), clock 43, endpoint 55796083508 + 94143178827 z. -/
def route1949 : Chain :=
  ⟨⟨46918830681874, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46918830681874 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 4971722 (mod 8388608): B = 46919057174290 (mod 79164837199872), clock 43, endpoint 18598784285 + 31381059609 z. -/
def route1950 : Chain :=
  ⟨⟨46919057174290, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46919057174290 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 4972115 (mod 8388608): B = 46922765987602 (mod 79164837199872), clock 43, endpoint 55800763391 + 94143178827 z. -/
def route1951 : Chain :=
  ⟨⟨46922765987602, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46922765987602 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 4972270 (mod 8388608): B = 46924228751122 (mod 79164837199872), clock 43, endpoint 167407508747 + 282429536481 z. -/
def route1952 : Chain :=
  ⟨⟨46924228751122, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46924228751122 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 4972503 (mod 8388608): B = 46926427614994 (mod 79164837199872), clock 43, endpoint 502246060328 + 847288609443 z. -/
def route1953 : Chain :=
  ⟨⟨46926427614994, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46926427614994 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 4972769 (mod 8388608): B = 46928937905938 (mod 79164837199872), clock 43, endpoint 167424309191 + 282429536481 z. -/
def route1954 : Chain :=
  ⟨⟨46928937905938, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46928937905938 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 4973264 (mod 8388608): B = 46933609312018 (mod 79164837199872), clock 43, endpoint 55813658321 + 94143178827 z. -/
def route1955 : Chain :=
  ⟨⟨46933609312018, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46933609312018 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 4973648 (mod 8388608): B = 46937233190674 (mod 79164837199872), clock 43, endpoint 55817967854 + 94143178827 z. -/
def route1956 : Chain :=
  ⟨⟨46937233190674, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46937233190674 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 4973720 (mod 8388608): B = 46937912667922 (mod 79164837199872), clock 43, endpoint 167456327672 + 282429536481 z. -/
def route1957 : Chain :=
  ⟨⟨46937912667922, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46937912667922 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 4973786 (mod 8388608): B = 46938535522066 (mod 79164837199872), clock 43, endpoint 55819516592 + 94143178827 z. -/
def route1958 : Chain :=
  ⟨⟨46938535522066, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46938535522066 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 4973876 (mod 8388608): B = 46939384868626 (mod 79164837199872), clock 43, endpoint 502384739744 + 847288609443 z. -/
def route1959 : Chain :=
  ⟨⟨46939384868626, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46939384868626 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 4975098 (mod 8388608): B = 46950917107474 (mod 79164837199872), clock 43, endpoint 6203804537 + 10460353203 z. -/
def route1960 : Chain :=
  ⟨⟨46950917107474, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46950917107474 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 4975492 (mod 8388608): B = 46954635357970 (mod 79164837199872), clock 43, endpoint 1507643889887 + 2541865828329 z. -/
def route1961 : Chain :=
  ⟨⟨46954635357970, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46954635357970 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 4975803 (mod 8388608): B = 46957570322194 (mod 79164837199872), clock 43, endpoint 502579375751 + 847288609443 z. -/
def route1962 : Chain :=
  ⟨⟨46957570322194, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46957570322194 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 4975832 (mod 8388608): B = 46957844000530 (mod 79164837199872), clock 43, endpoint 167527434962 + 282429536481 z. -/
def route1963 : Chain :=
  ⟨⟨46957844000530, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46957844000530 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 4975873 (mod 8388608): B = 46958230925074 (mod 79164837199872), clock 43, endpoint 502586446079 + 847288609443 z. -/
def route1964 : Chain :=
  ⟨⟨46958230925074, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46958230925074 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 4975946 (mod 8388608): B = 46958919839506 (mod 79164837199872), clock 43, endpoint 55843757714 + 94143178827 z. -/
def route1965 : Chain :=
  ⟨⟨46958919839506, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46958919839506 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 4976104 (mod 8388608): B = 46960410914578 (mod 79164837199872), clock 43, endpoint 502609778156 + 847288609443 z. -/
def route1966 : Chain :=
  ⟨⟨46960410914578, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46960410914578 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 4976516 (mod 8388608): B = 46964299034386 (mod 79164837199872), clock 43, endpoint 1507954176245 + 2541865828329 z. -/
def route1967 : Chain :=
  ⟨⟨46964299034386, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46964299034386 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 4976536 (mod 8388608): B = 46964487778066 (mod 79164837199872), clock 43, endpoint 55850379131 + 94143178827 z. -/
def route1968 : Chain :=
  ⟨⟨46964487778066, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46964487778066 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 4976726 (mod 8388608): B = 46966280843026 (mod 79164837199872), clock 43, endpoint 167557534355 + 282429536481 z. -/
def route1969 : Chain :=
  ⟨⟨46966280843026, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46966280843026 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 4976865 (mod 8388608): B = 46967592611602 (mod 79164837199872), clock 43, endpoint 167562214238 + 282429536481 z. -/
def route1970 : Chain :=
  ⟨⟨46967592611602, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46967592611602 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 4976882 (mod 8388608): B = 46967753043730 (mod 79164837199872), clock 43, endpoint 502688359793 + 847288609443 z. -/
def route1971 : Chain :=
  ⟨⟨46967753043730, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46967753043730 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 4977107 (mod 8388608): B = 46969876410130 (mod 79164837199872), clock 43, endpoint 502711085843 + 847288609443 z. -/
def route1972 : Chain :=
  ⟨⟨46969876410130, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46969876410130 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 4977117 (mod 8388608): B = 46969970781970 (mod 79164837199872), clock 43, endpoint 18618966515 + 31381059609 z. -/
def route1973 : Chain :=
  ⟨⟨46969970781970, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46969970781970 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 4977130 (mod 8388608): B = 46970093465362 (mod 79164837199872), clock 43, endpoint 55857045440 + 94143178827 z. -/
def route1974 : Chain :=
  ⟨⟨46970093465362, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46970093465362 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 4977212 (mod 8388608): B = 46970867314450 (mod 79164837199872), clock 43, endpoint 1508165074001 + 2541865828329 z. -/
def route1975 : Chain :=
  ⟨⟨46970867314450, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46970867314450 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 4977782 (mod 8388608): B = 46976246509330 (mod 79164837199872), clock 43, endpoint 18621454223 + 31381059609 z. -/
def route1976 : Chain :=
  ⟨⟨46976246509330, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46976246509330 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 4978091 (mod 8388608): B = 46979162599186 (mod 79164837199872), clock 43, endpoint 18622610165 + 31381059609 z. -/
def route1977 : Chain :=
  ⟨⟨46979162599186, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46979162599186 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 4978155 (mod 8388608): B = 46979766578962 (mod 79164837199872), clock 43, endpoint 167605646249 + 282429536481 z. -/
def route1978 : Chain :=
  ⟨⟨46979766578962, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46979766578962 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 4978222 (mod 8388608): B = 46980398870290 (mod 79164837199872), clock 43, endpoint 1508471118164 + 2541865828329 z. -/
def route1979 : Chain :=
  ⟨⟨46980398870290, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46980398870290 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 4978699 (mod 8388608): B = 46984900407058 (mod 79164837199872), clock 43, endpoint 55874653922 + 94143178827 z. -/
def route1980 : Chain :=
  ⟨⟨46984900407058, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46984900407058 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 4978756 (mod 8388608): B = 46985438326546 (mod 79164837199872), clock 43, endpoint 167625880850 + 282429536481 z. -/
def route1981 : Chain :=
  ⟨⟨46985438326546, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46985438326546 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 4979460 (mod 8388608): B = 46992082104082 (mod 79164837199872), clock 43, endpoint 55883194427 + 94143178827 z. -/
def route1982 : Chain :=
  ⟨⟨46992082104082, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46992082104082 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 4979567 (mod 8388608): B = 46993091882770 (mod 79164837199872), clock 43, endpoint 18628131755 + 31381059609 z. -/
def route1983 : Chain :=
  ⟨⟨46993091882770, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46993091882770 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 4979695 (mod 8388608): B = 46994299842322 (mod 79164837199872), clock 43, endpoint 18628610591 + 31381059609 z. -/
def route1984 : Chain :=
  ⟨⟨46994299842322, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46994299842322 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 4979972 (mod 8388608): B = 46996913942290 (mod 79164837199872), clock 43, endpoint 503000464232 + 847288609443 z. -/
def route1985 : Chain :=
  ⟨⟨46996913942290, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46996913942290 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 4980111 (mod 8388608): B = 46998225710866 (mod 79164837199872), clock 43, endpoint 6210055604 + 10460353203 z. -/
def route1986 : Chain :=
  ⟨⟨46998225710866, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46998225710866 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 4980294 (mod 8388608): B = 46999952715538 (mod 79164837199872), clock 43, endpoint 503032987739 + 847288609443 z. -/
def route1987 : Chain :=
  ⟨⟨46999952715538, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46999952715538 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 4980505 (mod 8388608): B = 47001943961362 (mod 79164837199872), clock 43, endpoint 55894922192 + 94143178827 z. -/
def route1988 : Chain :=
  ⟨⟨47001943961362, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47001943961362 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 4980620 (mod 8388608): B = 47003029237522 (mod 79164837199872), clock 43, endpoint 1509197745779 + 2541865828329 z. -/
def route1989 : Chain :=
  ⟨⟨47003029237522, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47003029237522 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 4981059 (mod 8388608): B = 47007172161298 (mod 79164837199872), clock 43, endpoint 503110256312 + 847288609443 z. -/
def route1990 : Chain :=
  ⟨⟨47007172161298, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47007172161298 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 4981295 (mod 8388608): B = 47009399336722 (mod 79164837199872), clock 43, endpoint 6211532018 + 10460353203 z. -/
def route1991 : Chain :=
  ⟨⟨47009399336722, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47009399336722 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 4981367 (mod 8388608): B = 47010078813970 (mod 79164837199872), clock 43, endpoint 167713788584 + 282429536481 z. -/
def route1992 : Chain :=
  ⟨⟨47010078813970, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47010078813970 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 4981483 (mod 8388608): B = 47011173527314 (mod 79164837199872), clock 43, endpoint 167717694098 + 282429536481 z. -/
def route1993 : Chain :=
  ⟨⟨47011173527314, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47011173527314 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 4981611 (mod 8388608): B = 47012381486866 (mod 79164837199872), clock 43, endpoint 167722003631 + 282429536481 z. -/
def route1994 : Chain :=
  ⟨⟨47012381486866, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47012381486866 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 4981853 (mod 8388608): B = 47014665285394 (mod 79164837199872), clock 43, endpoint 18636683483 + 31381059609 z. -/
def route1995 : Chain :=
  ⟨⟨47014665285394, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47014665285394 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 4982106 (mod 8388608): B = 47017052892946 (mod 79164837199872), clock 43, endpoint 55912889801 + 94143178827 z. -/
def route1996 : Chain :=
  ⟨⟨47017052892946, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47017052892946 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 4982375 (mod 8388608): B = 47019591495442 (mod 79164837199872), clock 43, endpoint 167747726162 + 282429536481 z. -/
def route1997 : Chain :=
  ⟨⟨47019591495442, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47019591495442 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 4982512 (mod 8388608): B = 47020884389650 (mod 79164837199872), clock 43, endpoint 18639148745 + 31381059609 z. -/
def route1998 : Chain :=
  ⟨⟨47020884389650, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47020884389650 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 4982698 (mod 8388608): B = 47022639705874 (mod 79164837199872), clock 43, endpoint 55919533664 + 94143178827 z. -/
def route1999 : Chain :=
  ⟨⟨47022639705874, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47022639705874 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 4983007 (mod 8388608): B = 47025555795730 (mod 79164837199872), clock 43, endpoint 167769004472 + 282429536481 z. -/
def route2000 : Chain :=
  ⟨⟨47025555795730, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47025555795730 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 4983422 (mod 8388608): B = 47029472227090 (mod 79164837199872), clock 43, endpoint 503348930354 + 847288609443 z. -/
def route2001 : Chain :=
  ⟨⟨47029472227090, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47029472227090 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 4983709 (mod 8388608): B = 47032180698898 (mod 79164837199872), clock 43, endpoint 55930879856 + 94143178827 z. -/
def route2002 : Chain :=
  ⟨⟨47032180698898, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47032180698898 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 4983777 (mod 8388608): B = 47032822427410 (mod 79164837199872), clock 43, endpoint 55931643002 + 94143178827 z. -/
def route2003 : Chain :=
  ⟨⟨47032822427410, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47032822427410 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 4984036 (mod 8388608): B = 47035266658066 (mod 79164837199872), clock 43, endpoint 167803649075 + 282429536481 z. -/
def route2004 : Chain :=
  ⟨⟨47035266658066, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47035266658066 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 4984244 (mod 8388608): B = 47037229592338 (mod 79164837199872), clock 43, endpoint 1510295868587 + 2541865828329 z. -/
def route2005 : Chain :=
  ⟨⟨47037229592338, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47037229592338 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 4984498 (mod 8388608): B = 47039626637074 (mod 79164837199872), clock 43, endpoint 18646578200 + 31381059609 z. -/
def route2006 : Chain :=
  ⟨⟨47039626637074, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47039626637074 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 4984594 (mod 8388608): B = 47040532606738 (mod 79164837199872), clock 43, endpoint 167822435945 + 282429536481 z. -/
def route2007 : Chain :=
  ⟨⟨47040532606738, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47040532606738 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 4984918 (mod 8388608): B = 47043590254354 (mod 79164837199872), clock 43, endpoint 167833344449 + 282429536481 z. -/
def route2008 : Chain :=
  ⟨⟨47043590254354, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47043590254354 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 4984958 (mod 8388608): B = 47043967741714 (mod 79164837199872), clock 43, endpoint 503504073533 + 847288609443 z. -/
def route2009 : Chain :=
  ⟨⟨47043967741714, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47043967741714 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 4985275 (mod 8388608): B = 47046959329042 (mod 79164837199872), clock 43, endpoint 55948454669 + 94143178827 z. -/
def route2010 : Chain :=
  ⟨⟨47046959329042, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47046959329042 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 4985378 (mod 8388608): B = 47047931358994 (mod 79164837199872), clock 43, endpoint 55949610611 + 94143178827 z. -/
def route2011 : Chain :=
  ⟨⟨47047931358994, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47047931358994 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 4985778 (mod 8388608): B = 47051706232594 (mod 79164837199872), clock 43, endpoint 167862299123 + 282429536481 z. -/
def route2012 : Chain :=
  ⟨⟨47051706232594, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47051706232594 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 4986720 (mod 8388608): B = 47060596059922 (mod 79164837199872), clock 43, endpoint 167894014592 + 282429536481 z. -/
def route2013 : Chain :=
  ⟨⟨47060596059922, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47060596059922 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 4986856 (mod 8388608): B = 47061879516946 (mod 79164837199872), clock 43, endpoint 167898593468 + 282429536481 z. -/
def route2014 : Chain :=
  ⟨⟨47061879516946, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47061879516946 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 4988130 (mod 8388608): B = 47073902489362 (mod 79164837199872), clock 43, endpoint 55980495596 + 94143178827 z. -/
def route2015 : Chain :=
  ⟨⟨47073902489362, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47073902489362 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 4988180 (mod 8388608): B = 47074374348562 (mod 79164837199872), clock 43, endpoint 1511488531766 + 2541865828329 z. -/
def route2016 : Chain :=
  ⟨⟨47074374348562, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47074374348562 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 4988284 (mod 8388608): B = 47075355815698 (mod 79164837199872), clock 43, endpoint 503840015075 + 847288609443 z. -/
def route2017 : Chain :=
  ⟨⟨47075355815698, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47075355815698 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 4988302 (mod 8388608): B = 47075525685010 (mod 79164837199872), clock 43, endpoint 55982425907 + 94143178827 z. -/
def route2018 : Chain :=
  ⟨⟨47075525685010, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47075525685010 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 4988338 (mod 8388608): B = 47075865423634 (mod 79164837199872), clock 43, endpoint 55982829926 + 94143178827 z. -/
def route2019 : Chain :=
  ⟨⟨47075865423634, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47075865423634 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 4988720 (mod 8388608): B = 47079470427922 (mod 79164837199872), clock 43, endpoint 55987117013 + 94143178827 z. -/
def route2020 : Chain :=
  ⟨⟨47079470427922, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47079470427922 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 4988996 (mod 8388608): B = 47082075090706 (mod 79164837199872), clock 43, endpoint 503911930403 + 847288609443 z. -/
def route2021 : Chain :=
  ⟨⟨47082075090706, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47082075090706 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 4989486 (mod 8388608): B = 47086699310866 (mod 79164837199872), clock 43, endpoint 55995713633 + 94143178827 z. -/
def route2022 : Chain :=
  ⟨⟨47086699310866, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47086699310866 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 4989904 (mod 8388608): B = 47090644053778 (mod 79164837199872), clock 43, endpoint 56000404739 + 94143178827 z. -/
def route2023 : Chain :=
  ⟨⟨47090644053778, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47090644053778 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 4989936 (mod 8388608): B = 47090946043666 (mod 79164837199872), clock 43, endpoint 504006874796 + 847288609443 z. -/
def route2024 : Chain :=
  ⟨⟨47090946043666, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47090946043666 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 4990175 (mod 8388608): B = 47093201530642 (mod 79164837199872), clock 43, endpoint 168010338305 + 282429536481 z. -/
def route2025 : Chain :=
  ⟨⟨47093201530642, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47093201530642 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 4990406 (mod 8388608): B = 47095381520146 (mod 79164837199872), clock 43, endpoint 1512163040978 + 2541865828329 z. -/
def route2026 : Chain :=
  ⟨⟨47095381520146, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47095381520146 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 4990602 (mod 8388608): B = 47097231208210 (mod 79164837199872), clock 43, endpoint 56008238213 + 94143178827 z. -/
def route2027 : Chain :=
  ⟨⟨47097231208210, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47097231208210 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 4991111 (mod 8388608): B = 47102034734866 (mod 79164837199872), clock 43, endpoint 6223772288 + 10460353203 z. -/
def route2028 : Chain :=
  ⟨⟨47102034734866, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47102034734866 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 4991312 (mod 8388608): B = 47103931608850 (mod 79164837199872), clock 43, endpoint 168048619076 + 282429536481 z. -/
def route2029 : Chain :=
  ⟨⟨47103931608850, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47103931608850 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 4991577 (mod 8388608): B = 47106432462610 (mod 79164837199872), clock 43, endpoint 56019180386 + 94143178827 z. -/
def route2030 : Chain :=
  ⟨⟨47106432462610, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47106432462610 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 4991607 (mod 8388608): B = 47106715578130 (mod 79164837199872), clock 43, endpoint 504175653605 + 847288609443 z. -/
def route2031 : Chain :=
  ⟨⟨47106715578130, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47106715578130 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 4991834 (mod 8388608): B = 47108857818898 (mod 79164837199872), clock 43, endpoint 168066193889 + 282429536481 z. -/
def route2032 : Chain :=
  ⟨⟨47108857818898, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47108857818898 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 4991961 (mod 8388608): B = 47110056341266 (mod 79164837199872), clock 43, endpoint 18674496641 + 31381059609 z. -/
def route2033 : Chain :=
  ⟨⟨47110056341266, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47110056341266 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 4992143 (mod 8388608): B = 47111773908754 (mod 79164837199872), clock 43, endpoint 56025532460 + 94143178827 z. -/
def route2034 : Chain :=
  ⟨⟨47111773908754, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47111773908754 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 4992228 (mod 8388608): B = 47112576069394 (mod 79164837199872), clock 43, endpoint 168079459169 + 282429536481 z. -/
def route2035 : Chain :=
  ⟨⟨47112576069394, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47112576069394 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 4992286 (mod 8388608): B = 47113123426066 (mod 79164837199872), clock 43, endpoint 168081411926 + 282429536481 z. -/
def route2036 : Chain :=
  ⟨⟨47113123426066, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47113123426066 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 4992554 (mod 8388608): B = 47115652591378 (mod 79164837199872), clock 43, endpoint 56030145005 + 94143178827 z. -/
def route2037 : Chain :=
  ⟨⟨47115652591378, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47115652591378 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 4993070 (mod 8388608): B = 47120522178322 (mod 79164837199872), clock 43, endpoint 504323423444 + 847288609443 z. -/
def route2038 : Chain :=
  ⟨⟨47120522178322, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47120522178322 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 4993092 (mod 8388608): B = 47120729796370 (mod 79164837199872), clock 43, endpoint 504325645544 + 847288609443 z. -/
def route2039 : Chain :=
  ⟨⟨47120729796370, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47120729796370 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 4993595 (mod 8388608): B = 47125476699922 (mod 79164837199872), clock 43, endpoint 56041827878 + 94143178827 z. -/
def route2040 : Chain :=
  ⟨⟨47125476699922, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47125476699922 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 4993631 (mod 8388608): B = 47125816438546 (mod 79164837199872), clock 43, endpoint 6226914656 + 10460353203 z. -/
def route2041 : Chain :=
  ⟨⟨47125816438546, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47125816438546 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 4993844 (mod 8388608): B = 47127826558738 (mod 79164837199872), clock 43, endpoint 1513204803173 + 2541865828329 z. -/
def route2042 : Chain :=
  ⟨⟨47127826558738, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47127826558738 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 4994392 (mod 8388608): B = 47132998135570 (mod 79164837199872), clock 43, endpoint 504456951620 + 847288609443 z. -/
def route2043 : Chain :=
  ⟨⟨47132998135570, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47132998135570 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 4994663 (mod 8388608): B = 47135555612434 (mod 79164837199872), clock 43, endpoint 6228201530 + 10460353203 z. -/
def route2044 : Chain :=
  ⟨⟨47135555612434, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47135555612434 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 4995107 (mod 8388608): B = 47139745722130 (mod 79164837199872), clock 43, endpoint 504529169960 + 847288609443 z. -/
def route2045 : Chain :=
  ⟨⟨47139745722130, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47139745722130 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 4995348 (mod 8388608): B = 47142020083474 (mod 79164837199872), clock 43, endpoint 504553512086 + 847288609443 z. -/
def route2046 : Chain :=
  ⟨⟨47142020083474, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47142020083474 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 4995682 (mod 8388608): B = 47145172102930 (mod 79164837199872), clock 43, endpoint 56065249739 + 94143178827 z. -/
def route2047 : Chain :=
  ⟨⟨47145172102930, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47145172102930 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 4995695 (mod 8388608): B = 47145294786322 (mod 79164837199872), clock 43, endpoint 56065395638 + 94143178827 z. -/
def route2048 : Chain :=
  ⟨⟨47145294786322, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47145294786322 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 4996603 (mod 8388608): B = 47153863749394 (mod 79164837199872), clock 43, endpoint 168226757651 + 282429536481 z. -/
def route2049 : Chain :=
  ⟨⟨47153863749394, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47153863749394 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 4996608 (mod 8388608): B = 47153910935314 (mod 79164837199872), clock 43, endpoint 504680777975 + 847288609443 z. -/
def route2050 : Chain :=
  ⟨⟨47153910935314, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47153910935314 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 4996650 (mod 8388608): B = 47154307297042 (mod 79164837199872), clock 43, endpoint 18692037785 + 31381059609 z. -/
def route2051 : Chain :=
  ⟨⟨47154307297042, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47154307297042 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 4996743 (mod 8388608): B = 47155184955154 (mod 79164837199872), clock 43, endpoint 168231471203 + 282429536481 z. -/
def route2052 : Chain :=
  ⟨⟨47155184955154, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47155184955154 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 4996812 (mod 8388608): B = 47155836120850 (mod 79164837199872), clock 43, endpoint 168233794310 + 282429536481 z. -/
def route2053 : Chain :=
  ⟨⟨47155836120850, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47155836120850 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 4996959 (mod 8388608): B = 47157223386898 (mod 79164837199872), clock 43, endpoint 18693193727 + 31381059609 z. -/
def route2054 : Chain :=
  ⟨⟨47157223386898, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47157223386898 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 4997090 (mod 8388608): B = 47158459658002 (mod 79164837199872), clock 43, endpoint 1514188386686 + 2541865828329 z. -/
def route2055 : Chain :=
  ⟨⟨47158459658002, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47158459658002 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 4997214 (mod 8388608): B = 47159629868818 (mod 79164837199872), clock 43, endpoint 56082442979 + 94143178827 z. -/
def route2056 : Chain :=
  ⟨⟨47159629868818, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47159629868818 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 4997409 (mod 8388608): B = 47161470119698 (mod 79164837199872), clock 43, endpoint 504761682719 + 847288609443 z. -/
def route2057 : Chain :=
  ⟨⟨47161470119698, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47161470119698 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 4997519 (mod 8388608): B = 47162508209938 (mod 79164837199872), clock 43, endpoint 18695288639 + 31381059609 z. -/
def route2058 : Chain :=
  ⟨⟨47162508209938, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47162508209938 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 4997540 (mod 8388608): B = 47162706390802 (mod 79164837199872), clock 43, endpoint 504774914330 + 847288609443 z. -/
def route2059 : Chain :=
  ⟨⟨47162706390802, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47162706390802 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 4997692 (mod 8388608): B = 47164140842770 (mod 79164837199872), clock 43, endpoint 504790267040 + 847288609443 z. -/
def route2060 : Chain :=
  ⟨⟨47164140842770, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47164140842770 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 4997761 (mod 8388608): B = 47164792008466 (mod 79164837199872), clock 43, endpoint 18696193940 + 31381059609 z. -/
def route2061 : Chain :=
  ⟨⟨47164792008466, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47164792008466 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 4997834 (mod 8388608): B = 47165480922898 (mod 79164837199872), clock 43, endpoint 18696467027 + 31381059609 z. -/
def route2062 : Chain :=
  ⟨⟨47165480922898, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47165480922898 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 4997892 (mod 8388608): B = 47166028279570 (mod 79164837199872), clock 43, endpoint 168270155993 + 282429536481 z. -/
def route2063 : Chain :=
  ⟨⟨47166028279570, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47166028279570 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 4997930 (mod 8388608): B = 47166386892562 (mod 79164837199872), clock 43, endpoint 168271435388 + 282429536481 z. -/
def route2064 : Chain :=
  ⟨⟨47166386892562, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47166386892562 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 4998224 (mod 8388608): B = 47169161424658 (mod 79164837199872), clock 43, endpoint 56093777948 + 94143178827 z. -/
def route2065 : Chain :=
  ⟨⟨47169161424658, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47169161424658 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 4998320 (mod 8388608): B = 47170067394322 (mod 79164837199872), clock 43, endpoint 168284565992 + 282429536481 z. -/
def route2066 : Chain :=
  ⟨⟨47170067394322, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47170067394322 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 4998971 (mod 8388608): B = 47176211001106 (mod 79164837199872), clock 43, endpoint 168306484007 + 282429536481 z. -/
def route2067 : Chain :=
  ⟨⟨47176211001106, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47176211001106 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 4998989 (mod 8388608): B = 47176380870418 (mod 79164837199872), clock 43, endpoint 18700787783 + 31381059609 z. -/
def route2068 : Chain :=
  ⟨⟨47176380870418, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47176380870418 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 4999017 (mod 8388608): B = 47176645111570 (mod 79164837199872), clock 43, endpoint 6233630843 + 10460353203 z. -/
def route2069 : Chain :=
  ⟨⟨47176645111570, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47176645111570 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 4999327 (mod 8388608): B = 47179570638610 (mod 79164837199872), clock 43, endpoint 18702052211 + 31381059609 z. -/
def route2070 : Chain :=
  ⟨⟨47179570638610, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47179570638610 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 4999474 (mod 8388608): B = 47180957904658 (mod 79164837199872), clock 43, endpoint 4544732316314 + 7625597484987 z. -/
def route2071 : Chain :=
  ⟨⟨47180957904658, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47180957904658 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 5000382 (mod 8388608): B = 47189526867730 (mod 79164837199872), clock 43, endpoint 56117996624 + 94143178827 z. -/
def route2072 : Chain :=
  ⟨⟨47189526867730, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47189526867730 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 5000904 (mod 8388608): B = 47194453077778 (mod 79164837199872), clock 43, endpoint 56123854895 + 94143178827 z. -/
def route2073 : Chain :=
  ⟨⟨47194453077778, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47194453077778 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 5001404 (mod 8388608): B = 47199171669778 (mod 79164837199872), clock 43, endpoint 505165196387 + 847288609443 z. -/
def route2074 : Chain :=
  ⟨⟨47199171669778, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47199171669778 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 5001667 (mod 8388608): B = 47201653649170 (mod 79164837199872), clock 43, endpoint 4546725845546 + 7625597484987 z. -/
def route2075 : Chain :=
  ⟨⟨47201653649170, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47201653649170 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 5001949 (mod 8388608): B = 47204314935058 (mod 79164837199872), clock 43, endpoint 18711860888 + 31381059609 z. -/
def route2076 : Chain :=
  ⟨⟨47204314935058, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47204314935058 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 5001952 (mod 8388608): B = 47204343246610 (mod 79164837199872), clock 43, endpoint 168406848983 + 282429536481 z. -/
def route2077 : Chain :=
  ⟨⟨47204343246610, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47204343246610 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 5002254 (mod 8388608): B = 47207193276178 (mod 79164837199872), clock 43, endpoint 168417016787 + 282429536481 z. -/
def route2078 : Chain :=
  ⟨⟨47207193276178, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47207193276178 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 5003346 (mod 8388608): B = 47217498681106 (mod 79164837199872), clock 43, endpoint 505361347463 + 847288609443 z. -/
def route2079 : Chain :=
  ⟨⟨47217498681106, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47217498681106 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 5003507 (mod 8388608): B = 47219018067730 (mod 79164837199872), clock 43, endpoint 168459203072 + 282429536481 z. -/
def route2080 : Chain :=
  ⟨⟨47219018067730, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47219018067730 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 5003632 (mod 8388608): B = 47220197715730 (mod 79164837199872), clock 43, endpoint 505390234799 + 847288609443 z. -/
def route2081 : Chain :=
  ⟨⟨47220197715730, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47220197715730 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 5003754 (mod 8388608): B = 47221349052178 (mod 79164837199872), clock 43, endpoint 18718613237 + 31381059609 z. -/
def route2082 : Chain :=
  ⟨⟨47221349052178, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47221349052178 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 5004111 (mod 8388608): B = 47224718126866 (mod 79164837199872), clock 43, endpoint 168479538680 + 282429536481 z. -/
def route2083 : Chain :=
  ⟨⟨47224718126866, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47224718126866 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 5004249 (mod 8388608): B = 47226020458258 (mod 79164837199872), clock 43, endpoint 6240154997 + 10460353203 z. -/
def route2084 : Chain :=
  ⟨⟨47226020458258, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47226020458258 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 5004270 (mod 8388608): B = 47226218639122 (mod 79164837199872), clock 43, endpoint 18720543548 + 31381059609 z. -/
def route2085 : Chain :=
  ⟨⟨47226218639122, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47226218639122 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 5004735 (mod 8388608): B = 47230606929682 (mod 79164837199872), clock 43, endpoint 56166849218 + 94143178827 z. -/
def route2086 : Chain :=
  ⟨⟨47230606929682, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47230606929682 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 5004795 (mod 8388608): B = 47231173160722 (mod 79164837199872), clock 43, endpoint 168502567745 + 282429536481 z. -/
def route2087 : Chain :=
  ⟨⟨47231173160722, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47231173160722 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 5004827 (mod 8388608): B = 47231475150610 (mod 79164837199872), clock 43, endpoint 18722627237 + 31381059609 z. -/
def route2088 : Chain :=
  ⟨⟨47231475150610, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47231475150610 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 5005215 (mod 8388608): B = 47235136778002 (mod 79164837199872), clock 43, endpoint 18724078712 + 31381059609 z. -/
def route2089 : Chain :=
  ⟨⟨47235136778002, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47235136778002 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 5005225 (mod 8388608): B = 47235231149842 (mod 79164837199872), clock 43, endpoint 56172348362 + 94143178827 z. -/
def route2090 : Chain :=
  ⟨⟨47235231149842, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47235231149842 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 5005508 (mod 8388608): B = 47237901872914 (mod 79164837199872), clock 43, endpoint 505579719566 + 847288609443 z. -/
def route2091 : Chain :=
  ⟨⟨47237901872914, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47237901872914 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 5005865 (mod 8388608): B = 47241270947602 (mod 79164837199872), clock 43, endpoint 168538592747 + 282429536481 z. -/
def route2092 : Chain :=
  ⟨⟨47241270947602, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47241270947602 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 5006187 (mod 8388608): B = 47244309720850 (mod 79164837199872), clock 43, endpoint 1516944905219 + 2541865828329 z. -/
def route2093 : Chain :=
  ⟨⟨47244309720850, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47244309720850 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 5006228 (mod 8388608): B = 47244696645394 (mod 79164837199872), clock 43, endpoint 505652442932 + 847288609443 z. -/
def route2094 : Chain :=
  ⟨⟨47244696645394, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47244696645394 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 5006371 (mod 8388608): B = 47246046162706 (mod 79164837199872), clock 43, endpoint 56185209623 + 94143178827 z. -/
def route2095 : Chain :=
  ⟨⟨47246046162706, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47246046162706 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 5006393 (mod 8388608): B = 47246253780754 (mod 79164837199872), clock 43, endpoint 18728485508 + 31381059609 z. -/
def route2096 : Chain :=
  ⟨⟨47246253780754, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47246253780754 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 5006564 (mod 8388608): B = 47247867539218 (mod 79164837199872), clock 43, endpoint 505686380501 + 847288609443 z. -/
def route2097 : Chain :=
  ⟨⟨47247867539218, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47247867539218 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 5006622 (mod 8388608): B = 47248414895890 (mod 79164837199872), clock 43, endpoint 505692238772 + 847288609443 z. -/
def route2098 : Chain :=
  ⟨⟨47248414895890, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47248414895890 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 5006639 (mod 8388608): B = 47248575328018 (mod 79164837199872), clock 43, endpoint 18729405773 + 31381059609 z. -/
def route2099 : Chain :=
  ⟨⟨47248575328018, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47248575328018 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 5006680 (mod 8388608): B = 47248962252562 (mod 79164837199872), clock 43, endpoint 4551282873389 + 7625597484987 z. -/
def route2100 : Chain :=
  ⟨⟨47248962252562, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47248962252562 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 5006976 (mod 8388608): B = 47251755659026 (mod 79164837199872), clock 43, endpoint 1517183983280 + 2541865828329 z. -/
def route2101 : Chain :=
  ⟨⟨47251755659026, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47251755659026 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 5007376 (mod 8388608): B = 47255530532626 (mod 79164837199872), clock 43, endpoint 4551915566657 + 7625597484987 z. -/
def route2102 : Chain :=
  ⟨⟨47255530532626, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47255530532626 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 5007393 (mod 8388608): B = 47255690964754 (mod 79164837199872), clock 43, endpoint 505770113375 + 847288609443 z. -/
def route2103 : Chain :=
  ⟨⟨47255690964754, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47255690964754 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 5007577 (mod 8388608): B = 47257427406610 (mod 79164837199872), clock 43, endpoint 18732914750 + 31381059609 z. -/
def route2104 : Chain :=
  ⟨⟨47257427406610, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47257427406610 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 5007767 (mod 8388608): B = 47259220471570 (mod 79164837199872), clock 43, endpoint 505807889123 + 847288609443 z. -/
def route2105 : Chain :=
  ⟨⟨47259220471570, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47259220471570 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 5007778 (mod 8388608): B = 47259324280594 (mod 79164837199872), clock 43, endpoint 168603000059 + 282429536481 z. -/
def route2106 : Chain :=
  ⟨⟨47259324280594, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47259324280594 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 5007972 (mod 8388608): B = 47261155094290 (mod 79164837199872), clock 43, endpoint 56203177232 + 94143178827 z. -/
def route2107 : Chain :=
  ⟨⟨47261155094290, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47261155094290 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 5008042 (mod 8388608): B = 47261815697170 (mod 79164837199872), clock 43, endpoint 56203962824 + 94143178827 z. -/
def route2108 : Chain :=
  ⟨⟨47261815697170, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47261815697170 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 5008354 (mod 8388608): B = 47264760098578 (mod 79164837199872), clock 43, endpoint 56207464319 + 94143178827 z. -/
def route2109 : Chain :=
  ⟨⟨47264760098578, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47264760098578 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 5008384 (mod 8388608): B = 47265043214098 (mod 79164837199872), clock 43, endpoint 1517610627017 + 2541865828329 z. -/
def route2110 : Chain :=
  ⟨⟨47265043214098, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47265043214098 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 5008615 (mod 8388608): B = 47267223203602 (mod 79164837199872), clock 43, endpoint 168631180364 + 282429536481 z. -/
def route2111 : Chain :=
  ⟨⟨47267223203602, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47267223203602 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 5009207 (mod 8388608): B = 47272810016530 (mod 79164837199872), clock 43, endpoint 168651111953 + 282429536481 z. -/
def route2112 : Chain :=
  ⟨⟨47272810016530, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47272810016530 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 5009224 (mod 8388608): B = 47272970448658 (mod 79164837199872), clock 43, endpoint 56217228104 + 94143178827 z. -/
def route2113 : Chain :=
  ⟨⟨47272970448658, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47272970448658 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 5009259 (mod 8388608): B = 47273300750098 (mod 79164837199872), clock 43, endpoint 56217620900 + 94143178827 z. -/
def route2114 : Chain :=
  ⟨⟨47273300750098, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47273300750098 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 5009920 (mod 8388608): B = 47279538728722 (mod 79164837199872), clock 43, endpoint 56225039132 + 94143178827 z. -/
def route2115 : Chain :=
  ⟨⟨47279538728722, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47279538728722 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 5010146 (mod 8388608): B = 47281671532306 (mod 79164837199872), clock 43, endpoint 168682726415 + 282429536481 z. -/
def route2116 : Chain :=
  ⟨⟨47281671532306, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47281671532306 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 5010505 (mod 8388608): B = 47285059481362 (mod 79164837199872), clock 43, endpoint 18743868146 + 31381059609 z. -/
def route2117 : Chain :=
  ⟨⟨47285059481362, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47285059481362 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 5010601 (mod 8388608): B = 47285965451026 (mod 79164837199872), clock 43, endpoint 168698045459 + 282429536481 z. -/
def route2118 : Chain :=
  ⟨⟨47285965451026, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47285965451026 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 5011070 (mod 8388608): B = 47290391490322 (mod 79164837199872), clock 43, endpoint 506141507558 + 847288609443 z. -/
def route2119 : Chain :=
  ⟨⟨47290391490322, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47290391490322 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 5011259 (mod 8388608): B = 47292175118098 (mod 79164837199872), clock 43, endpoint 168720199148 + 282429536481 z. -/
def route2120 : Chain :=
  ⟨⟨47292175118098, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47292175118098 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 5011331 (mod 8388608): B = 47292854595346 (mod 79164837199872), clock 43, endpoint 1518503609333 + 2541865828329 z. -/
def route2121 : Chain :=
  ⟨⟨47292854595346, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47292854595346 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 5011363 (mod 8388608): B = 47293156585234 (mod 79164837199872), clock 43, endpoint 168723700643 + 282429536481 z. -/
def route2122 : Chain :=
  ⟨⟨47293156585234, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47293156585234 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 5011763 (mod 8388608): B = 47296931458834 (mod 79164837199872), clock 43, endpoint 506211503798 + 847288609443 z. -/
def route2123 : Chain :=
  ⟨⟨47296931458834, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47296931458834 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 5012099 (mod 8388608): B = 47300102352658 (mod 79164837199872), clock 43, endpoint 506245441367 + 847288609443 z. -/
def route2124 : Chain :=
  ⟨⟨47300102352658, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47300102352658 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 5012188 (mod 8388608): B = 47300942262034 (mod 79164837199872), clock 43, endpoint 506254430783 + 847288609443 z. -/
def route2125 : Chain :=
  ⟨⟨47300942262034, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47300942262034 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 5012304 (mod 8388608): B = 47302036975378 (mod 79164837199872), clock 43, endpoint 168755382443 + 282429536481 z. -/
def route2126 : Chain :=
  ⟨⟨47302036975378, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47302036975378 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 5012531 (mod 8388608): B = 47304179216146 (mod 79164837199872), clock 43, endpoint 56254341710 + 94143178827 z. -/
def route2127 : Chain :=
  ⟨⟨47304179216146, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47304179216146 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 5012548 (mod 8388608): B = 47304339648274 (mod 79164837199872), clock 43, endpoint 1518872377394 + 2541865828329 z. -/
def route2128 : Chain :=
  ⟨⟨47304339648274, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47304339648274 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 5012592 (mod 8388608): B = 47304754884370 (mod 79164837199872), clock 43, endpoint 1518885710012 + 2541865828329 z. -/
def route2129 : Chain :=
  ⟨⟨47304754884370, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47304754884370 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 5012705 (mod 8388608): B = 47305821286162 (mod 79164837199872), clock 43, endpoint 56256294467 + 94143178827 z. -/
def route2130 : Chain :=
  ⟨⟨47305821286162, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47305821286162 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 5012912 (mod 8388608): B = 47307774783250 (mod 79164837199872), clock 43, endpoint 506327558168 + 847288609443 z. -/
def route2131 : Chain :=
  ⟨⟨47307774783250, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47307774783250 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 5013159 (mod 8388608): B = 47310105767698 (mod 79164837199872), clock 43, endpoint 18753796532 + 31381059609 z. -/
def route2132 : Chain :=
  ⟨⟨47310105767698, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47310105767698 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 5013276 (mod 8388608): B = 47311209918226 (mod 79164837199872), clock 43, endpoint 506364323867 + 847288609443 z. -/
def route2133 : Chain :=
  ⟨⟨47311209918226, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47311209918226 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 5013463 (mod 8388608): B = 47312974671634 (mod 79164837199872), clock 43, endpoint 168794403914 + 282429536481 z. -/
def route2134 : Chain :=
  ⟨⟨47312974671634, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47312974671634 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 5013472 (mod 8388608): B = 47313059606290 (mod 79164837199872), clock 43, endpoint 56264902310 + 94143178827 z. -/
def route2135 : Chain :=
  ⟨⟨47313059606290, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47313059606290 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 5015054 (mod 8388608): B = 47327989231378 (mod 79164837199872), clock 43, endpoint 506543910176 + 847288609443 z. -/
def route2136 : Chain :=
  ⟨⟨47327989231378, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47327989231378 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 5015436 (mod 8388608): B = 47331594235666 (mod 79164837199872), clock 43, endpoint 168860831321 + 282429536481 z. -/
def route2137 : Chain :=
  ⟨⟨47331594235666, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47331594235666 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 5016323 (mod 8388608): B = 47339965017874 (mod 79164837199872), clock 43, endpoint 506672085107 + 847288609443 z. -/
def route2138 : Chain :=
  ⟨⟨47339965017874, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47339965017874 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 5016327 (mod 8388608): B = 47340002766610 (mod 79164837199872), clock 43, endpoint 56296943237 + 94143178827 z. -/
def route2139 : Chain :=
  ⟨⟨47340002766610, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47340002766610 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 5016349 (mod 8388608): B = 47340210384658 (mod 79164837199872), clock 43, endpoint 18765730046 + 31381059609 z. -/
def route2140 : Chain :=
  ⟨⟨47340210384658, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47340210384658 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 5016359 (mod 8388608): B = 47340304756498 (mod 79164837199872), clock 43, endpoint 506675721278 + 847288609443 z. -/
def route2141 : Chain :=
  ⟨⟨47340304756498, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47340304756498 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 5017649 (mod 8388608): B = 47352478723858 (mod 79164837199872), clock 43, endpoint 56311779701 + 94143178827 z. -/
def route2142 : Chain :=
  ⟨⟨47352478723858, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47352478723858 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 5017705 (mod 8388608): B = 47353007206162 (mod 79164837199872), clock 43, endpoint 168937224527 + 282429536481 z. -/
def route2143 : Chain :=
  ⟨⟨47353007206162, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47353007206162 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 5017880 (mod 8388608): B = 47354658713362 (mod 79164837199872), clock 43, endpoint 18771457385 + 31381059609 z. -/
def route2144 : Chain :=
  ⟨⟨47354658713362, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47354658713362 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 5017885 (mod 8388608): B = 47354705899282 (mod 79164837199872), clock 43, endpoint 168943284803 + 282429536481 z. -/
def route2145 : Chain :=
  ⟨⟨47354705899282, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47354705899282 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 5018507 (mod 8388608): B = 47360575827730 (mod 79164837199872), clock 43, endpoint 18773802938 + 31381059609 z. -/
def route2146 : Chain :=
  ⟨⟨47360575827730, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47360575827730 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 5019233 (mod 8388608): B = 47367427223314 (mod 79164837199872), clock 43, endpoint 168988669571 + 282429536481 z. -/
def route2147 : Chain :=
  ⟨⟨47367427223314, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47367427223314 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 5019451 (mod 8388608): B = 47369484529426 (mod 79164837199872), clock 43, endpoint 168996009242 + 282429536481 z. -/
def route2148 : Chain :=
  ⟨⟨47369484529426, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47369484529426 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 5019634 (mod 8388608): B = 47371211534098 (mod 79164837199872), clock 43, endpoint 56334056843 + 94143178827 z. -/
def route2149 : Chain :=
  ⟨⟨47371211534098, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47371211534098 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 5019876 (mod 8388608): B = 47373495332626 (mod 79164837199872), clock 43, endpoint 56336772746 + 94143178827 z. -/
def route2150 : Chain :=
  ⟨⟨47373495332626, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47373495332626 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 5019955 (mod 8388608): B = 47374240870162 (mod 79164837199872), clock 43, endpoint 507038934080 + 847288609443 z. -/
def route2151 : Chain :=
  ⟨⟨47374240870162, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47374240870162 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 5020066 (mod 8388608): B = 47375288397586 (mod 79164837199872), clock 43, endpoint 169016715200 + 282429536481 z. -/
def route2152 : Chain :=
  ⟨⟨47375288397586, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47375288397586 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 5020282 (mod 8388608): B = 47377326829330 (mod 79164837199872), clock 43, endpoint 6260147687 + 10460353203 z. -/
def route2153 : Chain :=
  ⟨⟨47377326829330, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47377326829330 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 5020874 (mod 8388608): B = 47382913642258 (mod 79164837199872), clock 43, endpoint 6260885894 + 10460353203 z. -/
def route2154 : Chain :=
  ⟨⟨47382913642258, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47382913642258 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 5021748 (mod 8388608): B = 47391161741074 (mod 79164837199872), clock 43, endpoint 169073345153 + 282429536481 z. -/
def route2155 : Chain :=
  ⟨⟨47391161741074, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47391161741074 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 5021969 (mod 8388608): B = 47393247358738 (mod 79164837199872), clock 43, endpoint 169080785831 + 282429536481 z. -/
def route2156 : Chain :=
  ⟨⟨47393247358738, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47393247358738 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 5022434 (mod 8388608): B = 47397635649298 (mod 79164837199872), clock 43, endpoint 169096441556 + 282429536481 z. -/
def route2157 : Chain :=
  ⟨⟨47397635649298, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47397635649298 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 5022851 (mod 8388608): B = 47401570955026 (mod 79164837199872), clock 43, endpoint 169110481205 + 282429536481 z. -/
def route2158 : Chain :=
  ⟨⟨47401570955026, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47401570955026 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 5022909 (mod 8388608): B = 47402118311698 (mod 79164837199872), clock 43, endpoint 56370811322 + 94143178827 z. -/
def route2159 : Chain :=
  ⟨⟨47402118311698, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47402118311698 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 5023408 (mod 8388608): B = 47406827466514 (mod 79164837199872), clock 43, endpoint 169129234406 + 282429536481 z. -/
def route2160 : Chain :=
  ⟨⟨47406827466514, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47406827466514 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 5023628 (mod 8388608): B = 47408903646994 (mod 79164837199872), clock 43, endpoint 169136641415 + 282429536481 z. -/
def route2161 : Chain :=
  ⟨⟨47408903646994, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47408903646994 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 5023896 (mod 8388608): B = 47411432812306 (mod 79164837199872), clock 43, endpoint 169145664500 + 282429536481 z. -/
def route2162 : Chain :=
  ⟨⟨47411432812306, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47411432812306 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 5023972 (mod 8388608): B = 47412150038290 (mod 79164837199872), clock 43, endpoint 18794247032 + 31381059609 z. -/
def route2163 : Chain :=
  ⟨⟨47412150038290, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47412150038290 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 5024208 (mod 8388608): B = 47414377213714 (mod 79164837199872), clock 43, endpoint 1522405520867 + 2541865828329 z. -/
def route2164 : Chain :=
  ⟨⟨47414377213714, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47414377213714 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 5024914 (mod 8388608): B = 47421039865618 (mod 79164837199872), clock 43, endpoint 18797770973 + 31381059609 z. -/
def route2165 : Chain :=
  ⟨⟨47421039865618, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47421039865618 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 5025485 (mod 8388608): B = 47426428497682 (mod 79164837199872), clock 43, endpoint 6266635679 + 10460353203 z. -/
def route2166 : Chain :=
  ⟨⟨47426428497682, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47426428497682 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 5025610 (mod 8388608): B = 47427608145682 (mod 79164837199872), clock 43, endpoint 6266791550 + 10460353203 z. -/
def route2167 : Chain :=
  ⟨⟨47427608145682, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47427608145682 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 5026043 (mod 8388608): B = 47431694446354 (mod 79164837199872), clock 43, endpoint 507653850530 + 847288609443 z. -/
def route2168 : Chain :=
  ⟨⟨47431694446354, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47431694446354 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 5026210 (mod 8388608): B = 47433270456082 (mod 79164837199872), clock 43, endpoint 507670718312 + 847288609443 z. -/
def route2169 : Chain :=
  ⟨⟨47433270456082, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47433270456082 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 5026461 (mod 8388608): B = 47435639189266 (mod 79164837199872), clock 43, endpoint 56410674500 + 94143178827 z. -/
def route2170 : Chain :=
  ⟨⟨47435639189266, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47435639189266 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 5026480 (mod 8388608): B = 47435818495762 (mod 79164837199872), clock 43, endpoint 507697989572 + 847288609443 z. -/
def route2171 : Chain :=
  ⟨⟨47435818495762, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47435818495762 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 5026715 (mod 8388608): B = 47438036234002 (mod 79164837199872), clock 43, endpoint 169240575224 + 282429536481 z. -/
def route2172 : Chain :=
  ⟨⟨47438036234002, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47438036234002 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 5026785 (mod 8388608): B = 47438696836882 (mod 79164837199872), clock 43, endpoint 169242932000 + 282429536481 z. -/
def route2173 : Chain :=
  ⟨⟨47438696836882, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47438696836882 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 5026943 (mod 8388608): B = 47440187911954 (mod 79164837199872), clock 43, endpoint 56416083860 + 94143178827 z. -/
def route2174 : Chain :=
  ⟨⟨47440187911954, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47440187911954 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 5027060 (mod 8388608): B = 47441292062482 (mod 79164837199872), clock 43, endpoint 507756572282 + 847288609443 z. -/
def route2175 : Chain :=
  ⟨⟨47441292062482, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47441292062482 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 5028182 (mod 8388608): B = 47451880582930 (mod 79164837199872), clock 43, endpoint 507869899526 + 847288609443 z. -/
def route2176 : Chain :=
  ⟨⟨47451880582930, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47451880582930 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 5028228 (mod 8388608): B = 47452314693394 (mod 79164837199872), clock 43, endpoint 41137838204960 + 68630377364883 z. -/
def route2177 : Chain :=
  ⟨⟨47452314693394, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47452314693394 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 5028285 (mod 8388608): B = 47452852612882 (mod 79164837199872), clock 43, endpoint 169293434339 + 282429536481 z. -/
def route2178 : Chain :=
  ⟨⟨47452852612882, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47452852612882 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 5028352 (mod 8388608): B = 47453484904210 (mod 79164837199872), clock 43, endpoint 169295690108 + 282429536481 z. -/
def route2179 : Chain :=
  ⟨⟨47453484904210, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47453484904210 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 5028718 (mod 8388608): B = 47456938913554 (mod 79164837199872), clock 43, endpoint 56436004226 + 94143178827 z. -/
def route2180 : Chain :=
  ⟨⟨47456938913554, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47456938913554 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 5028847 (mod 8388608): B = 47458156310290 (mod 79164837199872), clock 43, endpoint 6270827996 + 10460353203 z. -/
def route2181 : Chain :=
  ⟨⟨47458156310290, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47458156310290 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 5028909 (mod 8388608): B = 47458741415698 (mod 79164837199872), clock 43, endpoint 169314443309 + 282429536481 z. -/
def route2182 : Chain :=
  ⟨⟨47458741415698, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47458741415698 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 5029198 (mod 8388608): B = 47461468761874 (mod 79164837199872), clock 43, endpoint 169324173425 + 282429536481 z. -/
def route2183 : Chain :=
  ⟨⟨47461468761874, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47461468761874 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 5029275 (mod 8388608): B = 47462195425042 (mod 79164837199872), clock 43, endpoint 56442255293 + 94143178827 z. -/
def route2184 : Chain :=
  ⟨⟨47462195425042, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47462195425042 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 5029370 (mod 8388608): B = 47463091957522 (mod 79164837199872), clock 43, endpoint 18814440485 + 31381059609 z. -/
def route2185 : Chain :=
  ⟨⟨47463091957522, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47463091957522 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 5029591 (mod 8388608): B = 47465177575186 (mod 79164837199872), clock 43, endpoint 508012215110 + 847288609443 z. -/
def route2186 : Chain :=
  ⟨⟨47465177575186, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47465177575186 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 5029746 (mod 8388608): B = 47466640338706 (mod 79164837199872), clock 43, endpoint 169342623614 + 282429536481 z. -/
def route2187 : Chain :=
  ⟨⟨47466640338706, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47466640338706 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 5029832 (mod 8388608): B = 47467451936530 (mod 79164837199872), clock 43, endpoint 56448506360 + 94143178827 z. -/
def route2188 : Chain :=
  ⟨⟨47467451936530, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47467451936530 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 5030230 (mod 8388608): B = 47471207935762 (mod 79164837199872), clock 43, endpoint 1524230271290 + 2541865828329 z. -/
def route2189 : Chain :=
  ⟨⟨47471207935762, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47471207935762 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 5030274 (mod 8388608): B = 47471623171858 (mod 79164837199872), clock 43, endpoint 18817822271 + 31381059609 z. -/
def route2190 : Chain :=
  ⟨⟨47471623171858, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47471623171858 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 5030612 (mod 8388608): B = 47474812940050 (mod 79164837199872), clock 43, endpoint 508115340881 + 847288609443 z. -/
def route2191 : Chain :=
  ⟨⟨47474812940050, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47474812940050 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 5030842 (mod 8388608): B = 47476983492370 (mod 79164837199872), clock 43, endpoint 56459841329 + 94143178827 z. -/
def route2192 : Chain :=
  ⟨⟨47476983492370, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47476983492370 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 5030866 (mod 8388608): B = 47477209984786 (mod 79164837199872), clock 43, endpoint 18820036892 + 31381059609 z. -/
def route2193 : Chain :=
  ⟨⟨47477209984786, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47477209984786 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 5031312 (mod 8388608): B = 47481418968850 (mod 79164837199872), clock 43, endpoint 169395348053 + 282429536481 z. -/
def route2194 : Chain :=
  ⟨⟨47481418968850, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47481418968850 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 5032513 (mod 8388608): B = 47492753026834 (mod 79164837199872), clock 43, endpoint 56478594530 + 94143178827 z. -/
def route2195 : Chain :=
  ⟨⟨47492753026834, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47492753026834 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 5032551 (mod 8388608): B = 47493111639826 (mod 79164837199872), clock 43, endpoint 6275446778 + 10460353203 z. -/
def route2196 : Chain :=
  ⟨⟨47493111639826, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47493111639826 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 5032655 (mod 8388608): B = 47494093106962 (mod 79164837199872), clock 43, endpoint 56480188160 + 94143178827 z. -/
def route2197 : Chain :=
  ⟨⟨47494093106962, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47494093106962 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 5032954 (mod 8388608): B = 47496914824978 (mod 79164837199872), clock 43, endpoint 18827847920 + 31381059609 z. -/
def route2198 : Chain :=
  ⟨⟨47496914824978, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47496914824978 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 5033035 (mod 8388608): B = 47497679236882 (mod 79164837199872), clock 43, endpoint 56484452801 + 94143178827 z. -/
def route2199 : Chain :=
  ⟨⟨47497679236882, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47497679236882 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 5033234 (mod 8388608): B = 47499557236498 (mod 79164837199872), clock 43, endpoint 18828895376 + 31381059609 z. -/
def route2200 : Chain :=
  ⟨⟨47499557236498, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47499557236498 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 5033284 (mod 8388608): B = 47500029095698 (mod 79164837199872), clock 43, endpoint 1525155676103 + 2541865828329 z. -/
def route2201 : Chain :=
  ⟨⟨47500029095698, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47500029095698 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 5033583 (mod 8388608): B = 47502850813714 (mod 79164837199872), clock 43, endpoint 6276733652 + 10460353203 z. -/
def route2202 : Chain :=
  ⟨⟨47502850813714, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47502850813714 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 5033921 (mod 8388608): B = 47506040581906 (mod 79164837199872), clock 43, endpoint 169483188449 + 282429536481 z. -/
def route2203 : Chain :=
  ⟨⟨47506040581906, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47506040581906 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 5034033 (mod 8388608): B = 47507097546514 (mod 79164837199872), clock 43, endpoint 18831884366 + 31381059609 z. -/
def route2204 : Chain :=
  ⟨⟨47507097546514, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47507097546514 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 5034326 (mod 8388608): B = 47509862641426 (mod 79164837199872), clock 43, endpoint 1525471416713 + 2541865828329 z. -/
def route2205 : Chain :=
  ⟨⟨47509862641426, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47509862641426 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 5034701 (mod 8388608): B = 47513401585426 (mod 79164837199872), clock 43, endpoint 18834383297 + 31381059609 z. -/
def route2206 : Chain :=
  ⟨⟨47513401585426, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47513401585426 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 5034706 (mod 8388608): B = 47513448771346 (mod 79164837199872), clock 43, endpoint 56503206002 + 94143178827 z. -/
def route2207 : Chain :=
  ⟨⟨47513448771346, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47513448771346 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 5034880 (mod 8388608): B = 47515090841362 (mod 79164837199872), clock 43, endpoint 56505158759 + 94143178827 z. -/
def route2208 : Chain :=
  ⟨⟨47515090841362, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47515090841362 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 5035293 (mod 8388608): B = 47518988398354 (mod 79164837199872), clock 43, endpoint 18836597918 + 31381059609 z. -/
def route2209 : Chain :=
  ⟨⟨47518988398354, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47518988398354 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 5035959 (mod 8388608): B = 47525273562898 (mod 79164837199872), clock 43, endpoint 56517268097 + 94143178827 z. -/
def route2210 : Chain :=
  ⟨⟨47525273562898, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47525273562898 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 5036003 (mod 8388608): B = 47525688798994 (mod 79164837199872), clock 43, endpoint 508659857075 + 847288609443 z. -/
def route2211 : Chain :=
  ⟨⟨47525688798994, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47525688798994 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 5036274 (mod 8388608): B = 47528246275858 (mod 79164837199872), clock 43, endpoint 56520803261 + 94143178827 z. -/
def route2212 : Chain :=
  ⟨⟨47528246275858, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47528246275858 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 5036672 (mod 8388608): B = 47532002275090 (mod 79164837199872), clock 43, endpoint 169575809735 + 282429536481 z. -/
def route2213 : Chain :=
  ⟨⟨47532002275090, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47532002275090 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 5036820 (mod 8388608): B = 47533398978322 (mod 79164837199872), clock 43, endpoint 508742377892 + 847288609443 z. -/
def route2214 : Chain :=
  ⟨⟨47533398978322, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47533398978322 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 5037273 (mod 8388608): B = 47537674022674 (mod 79164837199872), clock 43, endpoint 18844004927 + 31381059609 z. -/
def route2215 : Chain :=
  ⟨⟨47537674022674, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47537674022674 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 5037346 (mod 8388608): B = 47538362937106 (mod 79164837199872), clock 43, endpoint 18844278014 + 31381059609 z. -/
def route2216 : Chain :=
  ⟨⟨47538362937106, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47538362937106 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 5037353 (mod 8388608): B = 47538428997394 (mod 79164837199872), clock 43, endpoint 56532912599 + 94143178827 z. -/
def route2217 : Chain :=
  ⟨⟨47538428997394, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47538428997394 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 5037456 (mod 8388608): B = 47539401027346 (mod 79164837199872), clock 43, endpoint 56534068541 + 94143178827 z. -/
def route2218 : Chain :=
  ⟨⟨47539401027346, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47539401027346 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 5037751 (mod 8388608): B = 47542184996626 (mod 79164837199872), clock 43, endpoint 169612137749 + 282429536481 z. -/
def route2219 : Chain :=
  ⟨⟨47542184996626, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47542184996626 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 5037773 (mod 8388608): B = 47542392614674 (mod 79164837199872), clock 43, endpoint 56537626151 + 94143178827 z. -/
def route2220 : Chain :=
  ⟨⟨47542392614674, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47542392614674 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 5037790 (mod 8388608): B = 47542553046802 (mod 79164837199872), clock 43, endpoint 508840352426 + 847288609443 z. -/
def route2221 : Chain :=
  ⟨⟨47542553046802, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47542553046802 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 5037833 (mod 8388608): B = 47542958845714 (mod 79164837199872), clock 43, endpoint 18846099839 + 31381059609 z. -/
def route2222 : Chain :=
  ⟨⟨47542958845714, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47542958845714 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 5038115 (mod 8388608): B = 47545620131602 (mod 79164837199872), clock 43, endpoint 508873178945 + 847288609443 z. -/
def route2223 : Chain :=
  ⟨⟨47545620131602, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47545620131602 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 5038128 (mod 8388608): B = 47545742814994 (mod 79164837199872), clock 43, endpoint 1526623476014 + 2541865828329 z. -/
def route2224 : Chain :=
  ⟨⟨47545742814994, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47545742814994 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 5038177 (mod 8388608): B = 47546205237010 (mod 79164837199872), clock 43, endpoint 18847386713 + 31381059609 z. -/
def route2225 : Chain :=
  ⟨⟨47546205237010, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47546205237010 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 5038192 (mod 8388608): B = 47546346794770 (mod 79164837199872), clock 43, endpoint 508880956304 + 847288609443 z. -/
def route2226 : Chain :=
  ⟨⟨47546346794770, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47546346794770 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 5038273 (mod 8388608): B = 47547111206674 (mod 79164837199872), clock 43, endpoint 169629712562 + 282429536481 z. -/
def route2227 : Chain :=
  ⟨⟨47547111206674, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47547111206674 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 5038429 (mod 8388608): B = 47548583407378 (mod 79164837199872), clock 43, endpoint 508904894414 + 847288609443 z. -/
def route2228 : Chain :=
  ⟨⟨47548583407378, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47548583407378 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 5038537 (mod 8388608): B = 47549602623250 (mod 79164837199872), clock 43, endpoint 56546200325 + 94143178827 z. -/
def route2229 : Chain :=
  ⟨⟨47549602623250, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47549602623250 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 5038899 (mod 8388608): B = 47553018883858 (mod 79164837199872), clock 43, endpoint 169650788870 + 282429536481 z. -/
def route2230 : Chain :=
  ⟨⟨47553018883858, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47553018883858 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 5038954 (mod 8388608): B = 47553537928978 (mod 79164837199872), clock 43, endpoint 56550880208 + 94143178827 z. -/
def route2231 : Chain :=
  ⟨⟨47553537928978, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47553537928978 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 5039056 (mod 8388608): B = 47554500521746 (mod 79164837199872), clock 43, endpoint 508968224345 + 847288609443 z. -/
def route2232 : Chain :=
  ⟨⟨47554500521746, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47554500521746 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 5039070 (mod 8388608): B = 47554632642322 (mod 79164837199872), clock 43, endpoint 508969638407 + 847288609443 z. -/
def route2233 : Chain :=
  ⟨⟨47554632642322, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47554632642322 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 5039422 (mod 8388608): B = 47557954531090 (mod 79164837199872), clock 43, endpoint 169668397352 + 282429536481 z. -/
def route2234 : Chain :=
  ⟨⟨47557954531090, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47557954531090 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 5039465 (mod 8388608): B = 47558360330002 (mod 79164837199872), clock 43, endpoint 6284068337 + 10460353203 z. -/
def route2235 : Chain :=
  ⟨⟨47558360330002, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47558360330002 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 5039536 (mod 8388608): B = 47559030370066 (mod 79164837199872), clock 43, endpoint 1527050119754 + 2541865828329 z. -/
def route2236 : Chain :=
  ⟨⟨47559030370066, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47559030370066 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 5040206 (mod 8388608): B = 47565353283346 (mod 79164837199872), clock 43, endpoint 56564931080 + 94143178827 z. -/
def route2237 : Chain :=
  ⟨⟨47565353283346, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47565353283346 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 5040267 (mod 8388608): B = 47565928951570 (mod 79164837199872), clock 43, endpoint 6285068408 + 10460353203 z. -/
def route2238 : Chain :=
  ⟨⟨47565928951570, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47565928951570 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 5040326 (mod 8388608): B = 47566485745426 (mod 79164837199872), clock 43, endpoint 1527289500836 + 2541865828329 z. -/
def route2239 : Chain :=
  ⟨⟨47566485745426, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47566485745426 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 5040554 (mod 8388608): B = 47568637423378 (mod 79164837199872), clock 43, endpoint 18856278866 + 31381059609 z. -/
def route2240 : Chain :=
  ⟨⟨47568637423378, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47568637423378 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 5040766 (mod 8388608): B = 47570638106386 (mod 79164837199872), clock 43, endpoint 1527422826998 + 2541865828329 z. -/
def route2241 : Chain :=
  ⟨⟨47570638106386, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47570638106386 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 5041092 (mod 8388608): B = 47573714628370 (mod 79164837199872), clock 43, endpoint 169724623286 + 282429536481 z. -/
def route2242 : Chain :=
  ⟨⟨47573714628370, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47573714628370 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 5041287 (mod 8388608): B = 47575554879250 (mod 79164837199872), clock 43, endpoint 56577062864 + 94143178827 z. -/
def route2243 : Chain :=
  ⟨⟨47575554879250, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47575554879250 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 5041739 (mod 8388608): B = 47579820486418 (mod 79164837199872), clock 43, endpoint 56582135543 + 94143178827 z. -/
def route2244 : Chain :=
  ⟨⟨47579820486418, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47579820486418 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 5042254 (mod 8388608): B = 47584680636178 (mod 79164837199872), clock 43, endpoint 18862638419 + 31381059609 z. -/
def route2245 : Chain :=
  ⟨⟨47584680636178, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47584680636178 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 5042539 (mod 8388608): B = 47587370233618 (mod 79164837199872), clock 43, endpoint 56591113736 + 94143178827 z. -/
def route2246 : Chain :=
  ⟨⟨47587370233618, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47587370233618 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 5042875 (mod 8388608): B = 47590541127442 (mod 79164837199872), clock 43, endpoint 18864961526 + 31381059609 z. -/
def route2247 : Chain :=
  ⟨⟨47590541127442, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47590541127442 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 5042942 (mod 8388608): B = 47591173418770 (mod 79164837199872), clock 43, endpoint 509360728502 + 847288609443 z. -/
def route2248 : Chain :=
  ⟨⟨47591173418770, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47591173418770 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 5043022 (mod 8388608): B = 47591928393490 (mod 79164837199872), clock 43, endpoint 169789602959 + 282429536481 z. -/
def route2249 : Chain :=
  ⟨⟨47591928393490, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47591928393490 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 5043284 (mod 8388608): B = 47594400935698 (mod 79164837199872), clock 43, endpoint 1528185816299 + 2541865828329 z. -/
def route2250 : Chain :=
  ⟨⟨47594400935698, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47594400935698 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 5044002 (mod 8388608): B = 47601176833810 (mod 79164837199872), clock 43, endpoint 56607532607 + 94143178827 z. -/
def route2251 : Chain :=
  ⟨⟨47601176833810, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47601176833810 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 5044135 (mod 8388608): B = 47602431979282 (mod 79164837199872), clock 43, endpoint 18869675078 + 31381059609 z. -/
def route2252 : Chain :=
  ⟨⟨47602431979282, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47602431979282 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 5044142 (mod 8388608): B = 47602498039570 (mod 79164837199872), clock 43, endpoint 56609103791 + 94143178827 z. -/
def route2253 : Chain :=
  ⟨⟨47602498039570, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47602498039570 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 5044210 (mod 8388608): B = 47603139768082 (mod 79164837199872), clock 43, endpoint 56609866937 + 94143178827 z. -/
def route2254 : Chain :=
  ⟨⟨47603139768082, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47603139768082 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 5044224 (mod 8388608): B = 47603271888658 (mod 79164837199872), clock 43, endpoint 1528470649478 + 2541865828329 z. -/
def route2255 : Chain :=
  ⟨⟨47603271888658, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47603271888658 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 5044383 (mod 8388608): B = 47604772400914 (mod 79164837199872), clock 43, endpoint 18870602825 + 31381059609 z. -/
def route2256 : Chain :=
  ⟨⟨47604772400914, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47604772400914 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 5044627 (mod 8388608): B = 47607075073810 (mod 79164837199872), clock 43, endpoint 56614546820 + 94143178827 z. -/
def route2257 : Chain :=
  ⟨⟨47607075073810, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47607075073810 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 5044975 (mod 8388608): B = 47610359213842 (mod 79164837199872), clock 43, endpoint 18872817446 + 31381059609 z. -/
def route2258 : Chain :=
  ⟨⟨47610359213842, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47610359213842 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 5045153 (mod 8388608): B = 47612039032594 (mod 79164837199872), clock 43, endpoint 169861349945 + 282429536481 z. -/
def route2259 : Chain :=
  ⟨⟨47612039032594, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47612039032594 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 5045254 (mod 8388608): B = 47612992188178 (mod 79164837199872), clock 43, endpoint 56621583479 + 94143178827 z. -/
def route2260 : Chain :=
  ⟨⟨47612992188178, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47612992188178 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 5045289 (mod 8388608): B = 47613322489618 (mod 79164837199872), clock 43, endpoint 56621976275 + 94143178827 z. -/
def route2261 : Chain :=
  ⟨⟨47613322489618, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47613322489618 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 5045293 (mod 8388608): B = 47613360238354 (mod 79164837199872), clock 43, endpoint 169866063497 + 282429536481 z. -/
def route2262 : Chain :=
  ⟨⟨47613360238354, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47613360238354 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 5046621 (mod 8388608): B = 47625892818706 (mod 79164837199872), clock 43, endpoint 509732324696 + 847288609443 z. -/
def route2263 : Chain :=
  ⟨⟨47625892818706, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47625892818706 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 5046960 (mod 8388608): B = 47629092024082 (mod 79164837199872), clock 43, endpoint 56640729476 + 94143178827 z. -/
def route2264 : Chain :=
  ⟨⟨47629092024082, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47629092024082 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 5047447 (mod 8388608): B = 47633687932690 (mod 79164837199872), clock 43, endpoint 56646194951 + 94143178827 z. -/
def route2265 : Chain :=
  ⟨⟨47633687932690, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47633687932690 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 5047497 (mod 8388608): B = 47634159791890 (mod 79164837199872), clock 43, endpoint 1529462414369 + 2541865828329 z. -/
def route2266 : Chain :=
  ⟨⟨47634159791890, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47634159791890 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 5047535 (mod 8388608): B = 47634518404882 (mod 79164837199872), clock 43, endpoint 169941547658 + 282429536481 z. -/
def route2267 : Chain :=
  ⟨⟨47634518404882, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47634518404882 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 5047747 (mod 8388608): B = 47636519087890 (mod 79164837199872), clock 43, endpoint 509846055956 + 847288609443 z. -/
def route2268 : Chain :=
  ⟨⟨47636519087890, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47636519087890 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 5048187 (mod 8388608): B = 47640671448850 (mod 79164837199872), clock 43, endpoint 509890498013 + 847288609443 z. -/
def route2269 : Chain :=
  ⟨⟨47640671448850, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47640671448850 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 5048272 (mod 8388608): B = 47641473609490 (mod 79164837199872), clock 43, endpoint 509899083410 + 847288609443 z. -/
def route2270 : Chain :=
  ⟨⟨47641473609490, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47641473609490 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 5048456 (mod 8388608): B = 47643210051346 (mod 79164837199872), clock 43, endpoint 56657518697 + 94143178827 z. -/
def route2271 : Chain :=
  ⟨⟨47643210051346, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47643210051346 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 5048490 (mod 8388608): B = 47643530915602 (mod 79164837199872), clock 43, endpoint 509921102432 + 847288609443 z. -/
def route2272 : Chain :=
  ⟨⟨47643530915602, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47643530915602 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 5048628 (mod 8388608): B = 47644833246994 (mod 79164837199872), clock 43, endpoint 509935041074 + 847288609443 z. -/
def route2273 : Chain :=
  ⟨⟨47644833246994, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47644833246994 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 5049048 (mod 8388608): B = 47648796864274 (mod 79164837199872), clock 43, endpoint 56664162560 + 94143178827 z. -/
def route2274 : Chain :=
  ⟨⟨47648796864274, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47648796864274 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 5049168 (mod 8388608): B = 47649929326354 (mod 79164837199872), clock 43, endpoint 1529968750796 + 2541865828329 z. -/
def route2275 : Chain :=
  ⟨⟨47649929326354, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47649929326354 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 5049378 (mod 8388608): B = 47651911134994 (mod 79164837199872), clock 43, endpoint 170003598194 + 282429536481 z. -/
def route2276 : Chain :=
  ⟨⟨47651911134994, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47651911134994 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 5050561 (mod 8388608): B = 47663075323666 (mod 79164837199872), clock 43, endpoint 170043427703 + 282429536481 z. -/
def route2277 : Chain :=
  ⟨⟨47663075323666, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47663075323666 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23I
