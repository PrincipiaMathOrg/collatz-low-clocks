import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 A: 2278 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 96 (mod 8388608): B = 907833106 (mod 79164837199872), clock 43, endpoint 359867 + 31381059609 z. -/
def route0 : Chain :=
  ⟨⟨907833106, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907833106 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 107 (mod 8388608): B = 1011642130 (mod 79164837199872), clock 43, endpoint 1203050 + 94143178827 z. -/
def route1 : Chain :=
  ⟨⟨1011642130, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011642130 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 274 (mod 8388608): B = 2587651858 (mod 79164837199872), clock 43, endpoint 1025750 + 31381059609 z. -/
def route2 : Chain :=
  ⟨⟨2587651858, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2587651858 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 308 (mod 8388608): B = 2908516114 (mod 79164837199872), clock 43, endpoint 10376462 + 282429536481 z. -/
def route3 : Chain :=
  ⟨⟨2908516114, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908516114 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 766 (mod 8388608): B = 7230746386 (mod 79164837199872), clock 43, endpoint 77389526 + 847288609443 z. -/
def route4 : Chain :=
  ⟨⟨7230746386, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7230746386 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1385 (mod 8388608): B = 13072363282 (mod 79164837199872), clock 43, endpoint 5181905 + 31381059609 z. -/
def route5 : Chain :=
  ⟨⟨13072363282, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13072363282 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1707 (mod 8388608): B = 16111136530 (mod 79164837199872), clock 43, endpoint 172434926 + 847288609443 z. -/
def route6 : Chain :=
  ⟨⟨16111136530, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16111136530 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1725 (mod 8388608): B = 16281005842 (mod 79164837199872), clock 43, endpoint 58084337 + 282429536481 z. -/
def route7 : Chain :=
  ⟨⟨16281005842, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16281005842 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1872 (mod 8388608): B = 17668271890 (mod 79164837199872), clock 43, endpoint 189100694 + 847288609443 z. -/
def route8 : Chain :=
  ⟨⟨17668271890, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17668271890 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1979 (mod 8388608): B = 18678050578 (mod 79164837199872), clock 43, endpoint 66636065 + 282429536481 z. -/
def route9 : Chain :=
  ⟨⟨18678050578, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18678050578 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3936 (mod 8388608): B = 37146619666 (mod 79164837199872), clock 43, endpoint 44174927 + 94143178827 z. -/
def route10 : Chain :=
  ⟨⟨37146619666, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37146619666 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3938 (mod 8388608): B = 37165494034 (mod 79164837199872), clock 43, endpoint 44197373 + 94143178827 z. -/
def route11 : Chain :=
  ⟨⟨37165494034, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37165494034 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4315 (mod 8388608): B = 40723312402 (mod 79164837199872), clock 43, endpoint 145285037 + 282429536481 z. -/
def route12 : Chain :=
  ⟨⟨40723312402, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40723312402 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4694 (mod 8388608): B = 44300005138 (mod 79164837199872), clock 43, endpoint 158045294 + 282429536481 z. -/
def route13 : Chain :=
  ⟨⟨44300005138, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44300005138 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4752 (mod 8388608): B = 44847361810 (mod 79164837199872), clock 43, endpoint 159998051 + 282429536481 z. -/
def route14 : Chain :=
  ⟨⟨44847361810, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44847361810 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4862 (mod 8388608): B = 45885452050 (mod 79164837199872), clock 43, endpoint 491104667 + 847288609443 z. -/
def route15 : Chain :=
  ⟨⟨45885452050, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45885452050 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 5050 (mod 8388608): B = 47659642642 (mod 79164837199872), clock 43, endpoint 56677061 + 94143178827 z. -/
def route16 : Chain :=
  ⟨⟨47659642642, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47659642642 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5449 (mod 8388608): B = 51425079058 (mod 79164837199872), clock 43, endpoint 183464804 + 282429536481 z. -/
def route17 : Chain :=
  ⟨⟨51425079058, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51425079058 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5568 (mod 8388608): B = 52548103954 (mod 79164837199872), clock 43, endpoint 187471322 + 282429536481 z. -/
def route18 : Chain :=
  ⟨⟨52548103954, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52548103954 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5572 (mod 8388608): B = 52585852690 (mod 79164837199872), clock 43, endpoint 62535332 + 94143178827 z. -/
def route19 : Chain :=
  ⟨⟨52585852690, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52585852690 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5806 (mod 8388608): B = 54794153746 (mod 79164837199872), clock 43, endpoint 21720485 + 31381059609 z. -/
def route20 : Chain :=
  ⟨⟨54794153746, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54794153746 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5982 (mod 8388608): B = 56455098130 (mod 79164837199872), clock 43, endpoint 201409967 + 282429536481 z. -/
def route21 : Chain :=
  ⟨⟨56455098130, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56455098130 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6510 (mod 8388608): B = 61437931282 (mod 79164837199872), clock 43, endpoint 657560369 + 847288609443 z. -/
def route22 : Chain :=
  ⟨⟨61437931282, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61437931282 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6721 (mod 8388608): B = 63429177106 (mod 79164837199872), clock 43, endpoint 75430262 + 94143178827 z. -/
def route23 : Chain :=
  ⟨⟨63429177106, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63429177106 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7129 (mod 8388608): B = 67279548178 (mod 79164837199872), clock 43, endpoint 8889905 + 10460353203 z. -/
def route24 : Chain :=
  ⟨⟨67279548178, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67279548178 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7665 (mod 8388608): B = 72337878802 (mod 79164837199872), clock 43, endpoint 86024531 + 94143178827 z. -/
def route25 : Chain :=
  ⟨⟨72337878802, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72337878802 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7802 (mod 8388608): B = 73630773010 (mod 79164837199872), clock 43, endpoint 87562046 + 94143178827 z. -/
def route26 : Chain :=
  ⟨⟨73630773010, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73630773010 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 8427 (mod 8388608): B = 79529013010 (mod 79164837199872), clock 43, endpoint 94576259 + 94143178827 z. -/
def route27 : Chain :=
  ⟨⟨79529013010, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79529013010 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 9070 (mod 8388608): B = 85597122322 (mod 79164837199872), clock 43, endpoint 916132331 + 847288609443 z. -/
def route28 : Chain :=
  ⟨⟨85597122322, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85597122322 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 9679 (mod 8388608): B = 91344367378 (mod 79164837199872), clock 43, endpoint 36209045 + 31381059609 z. -/
def route29 : Chain :=
  ⟨⟨91344367378, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91344367378 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 10079 (mod 8388608): B = 95119240978 (mod 79164837199872), clock 43, endpoint 339348683 + 282429536481 z. -/
def route30 : Chain :=
  ⟨⟨95119240978, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95119240978 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 10391 (mod 8388608): B = 98063642386 (mod 79164837199872), clock 43, endpoint 3148678514 + 2541865828329 z. -/
def route31 : Chain :=
  ⟨⟨98063642386, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98063642386 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 10392 (mod 8388608): B = 98073079570 (mod 79164837199872), clock 43, endpoint 349886837 + 282429536481 z. -/
def route32 : Chain :=
  ⟨⟨98073079570, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98073079570 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 11007 (mod 8388608): B = 103876947730 (mod 79164837199872), clock 43, endpoint 123530933 + 94143178827 z. -/
def route33 : Chain :=
  ⟨⟨103876947730, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103876947730 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 11282 (mod 8388608): B = 106472173330 (mod 79164837199872), clock 43, endpoint 126617186 + 94143178827 z. -/
def route34 : Chain :=
  ⟨⟨106472173330, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106472173330 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 12306 (mod 8388608): B = 116135849746 (mod 79164837199872), clock 43, endpoint 3728950364 + 2541865828329 z. -/
def route35 : Chain :=
  ⟨⟨116135849746, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116135849746 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 12385 (mod 8388608): B = 116881387282 (mod 79164837199872), clock 43, endpoint 46331957 + 31381059609 z. -/
def route36 : Chain :=
  ⟨⟨116881387282, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116881387282 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 13267 (mod 8388608): B = 125204983570 (mod 79164837199872), clock 43, endpoint 148894328 + 94143178827 z. -/
def route37 : Chain :=
  ⟨⟨125204983570, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125204983570 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 13282 (mod 8388608): B = 125346541330 (mod 79164837199872), clock 43, endpoint 447188006 + 282429536481 z. -/
def route38 : Chain :=
  ⟨⟨125346541330, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125346541330 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 13370 (mod 8388608): B = 126177013522 (mod 79164837199872), clock 43, endpoint 150050270 + 94143178827 z. -/
def route39 : Chain :=
  ⟨⟨126177013522, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126177013522 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 13575 (mod 8388608): B = 128111636242 (mod 79164837199872), clock 43, endpoint 50783645 + 31381059609 z. -/
def route40 : Chain :=
  ⟨⟨128111636242, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128111636242 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 13700 (mod 8388608): B = 129291284242 (mod 79164837199872), clock 43, endpoint 461261324 + 282429536481 z. -/
def route41 : Chain :=
  ⟨⟨129291284242, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129291284242 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 13751 (mod 8388608): B = 129772580626 (mod 79164837199872), clock 43, endpoint 1388935208 + 847288609443 z. -/
def route42 : Chain :=
  ⟨⟨129772580626, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129772580626 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 14291 (mod 8388608): B = 134868659986 (mod 79164837199872), clock 43, endpoint 481159244 + 282429536481 z. -/
def route43 : Chain :=
  ⟨⟨134868659986, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134868659986 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 14349 (mod 8388608): B = 135416016658 (mod 79164837199872), clock 43, endpoint 161037335 + 94143178827 z. -/
def route44 : Chain :=
  ⟨⟨135416016658, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135416016658 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 14847 (mod 8388608): B = 140115734290 (mod 79164837199872), clock 43, endpoint 4498908986 + 2541865828329 z. -/
def route45 : Chain :=
  ⟨⟨140115734290, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140115734290 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 14848 (mod 8388608): B = 140125171474 (mod 79164837199872), clock 43, endpoint 499912445 + 282429536481 z. -/
def route46 : Chain :=
  ⟨⟨140125171474, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140125171474 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 15764 (mod 8388608): B = 148769632018 (mod 79164837199872), clock 43, endpoint 530752538 + 282429536481 z. -/
def route47 : Chain :=
  ⟨⟨148769632018, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148769632018 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 16484 (mod 8388608): B = 155564404498 (mod 79164837199872), clock 43, endpoint 554993660 + 282429536481 z. -/
def route48 : Chain :=
  ⟨⟨155564404498, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155564404498 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 16714 (mod 8388608): B = 157734956818 (mod 79164837199872), clock 43, endpoint 187579118 + 94143178827 z. -/
def route49 : Chain :=
  ⟨⟨157734956818, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157734956818 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 17633 (mod 8388608): B = 166407728914 (mod 79164837199872), clock 43, endpoint 593678450 + 282429536481 z. -/
def route50 : Chain :=
  ⟨⟨166407728914, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166407728914 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 18280 (mod 8388608): B = 172513586962 (mod 79164837199872), clock 43, endpoint 205153931 + 94143178827 z. -/
def route51 : Chain :=
  ⟨⟨172513586962, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172513586962 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 18313 (mod 8388608): B = 172825014034 (mod 79164837199872), clock 43, endpoint 205524281 + 94143178827 z. -/
def route52 : Chain :=
  ⟨⟨172825014034, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172825014034 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 18859 (mod 8388608): B = 177977716498 (mod 79164837199872), clock 43, endpoint 70550633 + 31381059609 z. -/
def route53 : Chain :=
  ⟨⟨177977716498, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177977716498 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 19044 (mod 8388608): B = 179723595538 (mod 79164837199872), clock 43, endpoint 213728105 + 94143178827 z. -/
def route54 : Chain :=
  ⟨⟨179723595538, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179723595538 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 19088 (mod 8388608): B = 180138831634 (mod 79164837199872), clock 43, endpoint 1927997147 + 847288609443 z. -/
def route55 : Chain :=
  ⟨⟨180138831634, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180138831634 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 19316 (mod 8388608): B = 182290509586 (mod 79164837199872), clock 43, endpoint 1951026212 + 847288609443 z. -/
def route56 : Chain :=
  ⟨⟨182290509586, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182290509586 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 19396 (mod 8388608): B = 183045484306 (mod 79164837199872), clock 43, endpoint 653035529 + 282429536481 z. -/
def route57 : Chain :=
  ⟨⟨183045484306, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183045484306 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 20144 (mod 8388608): B = 190104497938 (mod 79164837199872), clock 43, endpoint 2034658082 + 847288609443 z. -/
def route58 : Chain :=
  ⟨⟨190104497938, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190104497938 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 20196 (mod 8388608): B = 190595231506 (mod 79164837199872), clock 43, endpoint 6119730974 + 2541865828329 z. -/
def route59 : Chain :=
  ⟨⟨190595231506, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190595231506 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 20438 (mod 8388608): B = 192879030034 (mod 79164837199872), clock 43, endpoint 229372607 + 94143178827 z. -/
def route60 : Chain :=
  ⟨⟨192879030034, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192879030034 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 20607 (mod 8388608): B = 194473914130 (mod 79164837199872), clock 43, endpoint 693807749 + 282429536481 z. -/
def route61 : Chain :=
  ⟨⟨194473914130, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194473914130 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 21194 (mod 8388608): B = 200013541138 (mod 79164837199872), clock 43, endpoint 26428556 + 10460353203 z. -/
def route62 : Chain :=
  ⟨⟨200013541138, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200013541138 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 21252 (mod 8388608): B = 200560897810 (mod 79164837199872), clock 43, endpoint 6439713779 + 2541865828329 z. -/
def route63 : Chain :=
  ⟨⟨200560897810, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200560897810 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 21308 (mod 8388608): B = 201089380114 (mod 79164837199872), clock 43, endpoint 2152227521 + 847288609443 z. -/
def route64 : Chain :=
  ⟨⟨201089380114, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201089380114 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 21427 (mod 8388608): B = 202212405010 (mod 79164837199872), clock 43, endpoint 721415693 + 282429536481 z. -/
def route65 : Chain :=
  ⟨⟨202212405010, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202212405010 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 21437 (mod 8388608): B = 202306776850 (mod 79164837199872), clock 43, endpoint 80194709 + 31381059609 z. -/
def route66 : Chain :=
  ⟨⟨202306776850, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202306776850 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 21673 (mod 8388608): B = 204533952274 (mod 79164837199872), clock 43, endpoint 729698078 + 282429536481 z. -/
def route67 : Chain :=
  ⟨⟨204533952274, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204533952274 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 21883 (mod 8388608): B = 206515760914 (mod 79164837199872), clock 43, endpoint 736768406 + 282429536481 z. -/
def route68 : Chain :=
  ⟨⟨206515760914, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206515760914 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 21943 (mod 8388608): B = 207081991954 (mod 79164837199872), clock 43, endpoint 2216365490 + 847288609443 z. -/
def route69 : Chain :=
  ⟨⟨207081991954, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207081991954 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 22020 (mod 8388608): B = 207808655122 (mod 79164837199872), clock 43, endpoint 741380951 + 282429536481 z. -/
def route70 : Chain :=
  ⟨⟨207808655122, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207808655122 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 22306 (mod 8388608): B = 210507689746 (mod 79164837199872), clock 43, endpoint 83445563 + 31381059609 z. -/
def route71 : Chain :=
  ⟨⟨210507689746, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210507689746 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 23586 (mod 8388608): B = 222587285266 (mod 79164837199872), clock 43, endpoint 794105390 + 282429536481 z. -/
def route72 : Chain :=
  ⟨⟨222587285266, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222587285266 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 23726 (mod 8388608): B = 223908491026 (mod 79164837199872), clock 43, endpoint 798818942 + 282429536481 z. -/
def route73 : Chain :=
  ⟨⟨223908491026, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223908491026 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 24545 (mod 8388608): B = 231637544722 (mod 79164837199872), clock 43, endpoint 275464406 + 94143178827 z. -/
def route74 : Chain :=
  ⟨⟨231637544722, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231637544722 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 24606 (mod 8388608): B = 232213212946 (mod 79164837199872), clock 43, endpoint 828446978 + 282429536481 z. -/
def route75 : Chain :=
  ⟨⟨232213212946, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232213212946 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 24642 (mod 8388608): B = 232552951570 (mod 79164837199872), clock 43, endpoint 92184338 + 31381059609 z. -/
def route76 : Chain :=
  ⟨⟨232552951570, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232552951570 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 24650 (mod 8388608): B = 232628449042 (mod 79164837199872), clock 43, endpoint 30738089 + 10460353203 z. -/
def route77 : Chain :=
  ⟨⟨232628449042, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232628449042 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 24769 (mod 8388608): B = 233751473938 (mod 79164837199872), clock 43, endpoint 833934899 + 282429536481 z. -/
def route78 : Chain :=
  ⟨⟨233751473938, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233751473938 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 24780 (mod 8388608): B = 233855282962 (mod 79164837199872), clock 43, endpoint 834305249 + 282429536481 z. -/
def route79 : Chain :=
  ⟨⟨233855282962, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233855282962 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 24860 (mod 8388608): B = 234610257682 (mod 79164837199872), clock 43, endpoint 2510996120 + 847288609443 z. -/
def route80 : Chain :=
  ⟨⟨234610257682, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234610257682 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 25451 (mod 8388608): B = 240187633426 (mod 79164837199872), clock 43, endpoint 2570689883 + 847288609443 z. -/
def route81 : Chain :=
  ⟨⟨240187633426, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240187633426 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 25549 (mod 8388608): B = 241112477458 (mod 79164837199872), clock 43, endpoint 95577347 + 31381059609 z. -/
def route82 : Chain :=
  ⟨⟨241112477458, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241112477458 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 25625 (mod 8388608): B = 241829703442 (mod 79164837199872), clock 43, endpoint 95861657 + 31381059609 z. -/
def route83 : Chain :=
  ⟨⟨241829703442, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241829703442 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 26098 (mod 8388608): B = 246293491474 (mod 79164837199872), clock 43, endpoint 2636039906 + 847288609443 z. -/
def route84 : Chain :=
  ⟨⟨246293491474, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246293491474 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 26274 (mod 8388608): B = 247954435858 (mod 79164837199872), clock 43, endpoint 32763170 + 10460353203 z. -/
def route85 : Chain :=
  ⟨⟨247954435858, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247954435858 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 27587 (mod 8388608): B = 260345458450 (mod 79164837199872), clock 43, endpoint 2786435864 + 847288609443 z. -/
def route86 : Chain :=
  ⟨⟨260345458450, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260345458450 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 27817 (mod 8388608): B = 262516010770 (mod 79164837199872), clock 43, endpoint 312185216 + 94143178827 z. -/
def route87 : Chain :=
  ⟨⟨262516010770, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262516010770 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 27911 (mod 8388608): B = 263403106066 (mod 79164837199872), clock 43, endpoint 104413385 + 31381059609 z. -/
def route88 : Chain :=
  ⟨⟨263403106066, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263403106066 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 27983 (mod 8388608): B = 264082583314 (mod 79164837199872), clock 43, endpoint 34894244 + 10460353203 z. -/
def route89 : Chain :=
  ⟨⟨264082583314, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264082583314 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 28050 (mod 8388608): B = 264714874642 (mod 79164837199872), clock 43, endpoint 34977791 + 10460353203 z. -/
def route90 : Chain :=
  ⟨⟨264714874642, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264714874642 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 28146 (mod 8388608): B = 265620844306 (mod 79164837199872), clock 43, endpoint 947632493 + 282429536481 z. -/
def route91 : Chain :=
  ⟨⟨265620844306, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265620844306 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 28233 (mod 8388608): B = 266441879314 (mod 79164837199872), clock 43, endpoint 2851684886 + 847288609443 z. -/
def route92 : Chain :=
  ⟨⟨266441879314, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266441879314 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 28490 (mod 8388608): B = 268867235602 (mod 79164837199872), clock 43, endpoint 319738124 + 94143178827 z. -/
def route93 : Chain :=
  ⟨⟨268867235602, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268867235602 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 29129 (mod 8388608): B = 274897596178 (mod 79164837199872), clock 43, endpoint 36323273 + 10460353203 z. -/
def route94 : Chain :=
  ⟨⟨274897596178, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274897596178 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 29167 (mod 8388608): B = 275256209170 (mod 79164837199872), clock 43, endpoint 36370658 + 10460353203 z. -/
def route95 : Chain :=
  ⟨⟨275256209170, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275256209170 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 29230 (mod 8388608): B = 275850751762 (mod 79164837199872), clock 43, endpoint 2952386543 + 847288609443 z. -/
def route96 : Chain :=
  ⟨⟨275850751762, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275850751762 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 29488 (mod 8388608): B = 278285545234 (mod 79164837199872), clock 43, endpoint 330938417 + 94143178827 z. -/
def route97 : Chain :=
  ⟨⟨278285545234, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278285545234 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 29522 (mod 8388608): B = 278606409490 (mod 79164837199872), clock 43, endpoint 2981879912 + 847288609443 z. -/
def route98 : Chain :=
  ⟨⟨278606409490, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278606409490 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 29592 (mod 8388608): B = 279267012370 (mod 79164837199872), clock 43, endpoint 332105582 + 94143178827 z. -/
def route99 : Chain :=
  ⟨⟨279267012370, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279267012370 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 29729 (mod 8388608): B = 280559906578 (mod 79164837199872), clock 43, endpoint 3002787875 + 847288609443 z. -/
def route100 : Chain :=
  ⟨⟨280559906578, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280559906578 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 30332 (mod 8388608): B = 286250528530 (mod 79164837199872), clock 43, endpoint 3063693692 + 847288609443 z. -/
def route101 : Chain :=
  ⟨⟨286250528530, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286250528530 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 30695 (mod 8388608): B = 289676226322 (mod 79164837199872), clock 43, endpoint 38276030 + 10460353203 z. -/
def route102 : Chain :=
  ⟨⟨289676226322, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289676226322 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 31089 (mod 8388608): B = 293394476818 (mod 79164837199872), clock 43, endpoint 348906026 + 94143178827 z. -/
def route103 : Chain :=
  ⟨⟨293394476818, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293394476818 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 31374 (mod 8388608): B = 296084074258 (mod 79164837199872), clock 43, endpoint 352104509 + 94143178827 z. -/
def route104 : Chain :=
  ⟨⟨296084074258, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296084074258 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 32135 (mod 8388608): B = 303265771282 (mod 79164837199872), clock 43, endpoint 360645014 + 94143178827 z. -/
def route105 : Chain :=
  ⟨⟨303265771282, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303265771282 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 32195 (mod 8388608): B = 303832002322 (mod 79164837199872), clock 43, endpoint 1083955133 + 282429536481 z. -/
def route106 : Chain :=
  ⟨⟨303832002322, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303832002322 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 32681 (mod 8388608): B = 308418473746 (mod 79164837199872), clock 43, endpoint 40752515 + 10460353203 z. -/
def route107 : Chain :=
  ⟨⟨308418473746, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308418473746 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 32862 (mod 8388608): B = 310126604050 (mod 79164837199872), clock 43, endpoint 3319235516 + 847288609443 z. -/
def route108 : Chain :=
  ⟨⟨310126604050, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310126604050 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 33375 (mod 8388608): B = 314967879442 (mod 79164837199872), clock 43, endpoint 13872638 + 3486784401 z. -/
def route109 : Chain :=
  ⟨⟨314967879442, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314967879442 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 33411 (mod 8388608): B = 315307618066 (mod 79164837199872), clock 43, endpoint 3374687081 + 847288609443 z. -/
def route110 : Chain :=
  ⟨⟨315307618066, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315307618066 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 33682 (mod 8388608): B = 317865094930 (mod 79164837199872), clock 43, endpoint 1134019784 + 282429536481 z. -/
def route111 : Chain :=
  ⟨⟨317865094930, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317865094930 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 34134 (mod 8388608): B = 322130702098 (mod 79164837199872), clock 43, endpoint 1149237821 + 282429536481 z. -/
def route112 : Chain :=
  ⟨⟨322130702098, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322130702098 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 34191 (mod 8388608): B = 322668621586 (mod 79164837199872), clock 43, endpoint 383718971 + 94143178827 z. -/
def route113 : Chain :=
  ⟨⟨322668621586, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322668621586 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 34399 (mod 8388608): B = 324631555858 (mod 79164837199872), clock 43, endpoint 42894812 + 10460353203 z. -/
def route114 : Chain :=
  ⟨⟨324631555858, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324631555858 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 34667 (mod 8388608): B = 327160721170 (mod 79164837199872), clock 43, endpoint 1167182984 + 282429536481 z. -/
def route115 : Chain :=
  ⟨⟨327160721170, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327160721170 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 35375 (mod 8388608): B = 333842247442 (mod 79164837199872), clock 43, endpoint 397006697 + 94143178827 z. -/
def route116 : Chain :=
  ⟨⟨333842247442, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333842247442 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 35431 (mod 8388608): B = 334370729746 (mod 79164837199872), clock 43, endpoint 44181686 + 10460353203 z. -/
def route117 : Chain :=
  ⟨⟨334370729746, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334370729746 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 35569 (mod 8388608): B = 335673061138 (mod 79164837199872), clock 43, endpoint 133061303 + 31381059609 z. -/
def route118 : Chain :=
  ⟨⟨335673061138, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335673061138 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 35612 (mod 8388608): B = 336078860050 (mod 79164837199872), clock 43, endpoint 3596998367 + 847288609443 z. -/
def route119 : Chain :=
  ⟨⟨336078860050, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336078860050 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 35874 (mod 8388608): B = 338551402258 (mod 79164837199872), clock 43, endpoint 1207820531 + 282429536481 z. -/
def route120 : Chain :=
  ⟨⟨338551402258, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338551402258 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 35995 (mod 8388608): B = 339693301522 (mod 79164837199872), clock 43, endpoint 3635683157 + 847288609443 z. -/
def route121 : Chain :=
  ⟨⟨339693301522, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339693301522 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 36067 (mod 8388608): B = 340372778770 (mod 79164837199872), clock 43, endpoint 404772833 + 94143178827 z. -/
def route122 : Chain :=
  ⟨⟨340372778770, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340372778770 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 36463 (mod 8388608): B = 344109903634 (mod 79164837199872), clock 43, endpoint 409217042 + 94143178827 z. -/
def route123 : Chain :=
  ⟨⟨344109903634, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344109903634 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 36883 (mod 8388608): B = 348073520914 (mod 79164837199872), clock 43, endpoint 1241791769 + 282429536481 z. -/
def route124 : Chain :=
  ⟨⟨348073520914, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348073520914 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 37115 (mod 8388608): B = 350262947602 (mod 79164837199872), clock 43, endpoint 1249602797 + 282429536481 z. -/
def route125 : Chain :=
  ⟨⟨350262947602, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350262947602 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 37347 (mod 8388608): B = 352452374290 (mod 79164837199872), clock 43, endpoint 1257413825 + 282429536481 z. -/
def route126 : Chain :=
  ⟨⟨352452374290, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352452374290 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 37355 (mod 8388608): B = 352527871762 (mod 79164837199872), clock 43, endpoint 419227724 + 94143178827 z. -/
def route127 : Chain :=
  ⟨⟨352527871762, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352527871762 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 37546 (mod 8388608): B = 354330373906 (mod 79164837199872), clock 43, endpoint 1264113803 + 282429536481 z. -/
def route128 : Chain :=
  ⟨⟨354330373906, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354330373906 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 37661 (mod 8388608): B = 355415650066 (mod 79164837199872), clock 43, endpoint 1267985648 + 282429536481 z. -/
def route129 : Chain :=
  ⟨⟨355415650066, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355415650066 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 37799 (mod 8388608): B = 356717981458 (mod 79164837199872), clock 43, endpoint 47134514 + 10460353203 z. -/
def route130 : Chain :=
  ⟨⟨356717981458, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356717981458 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 38531 (mod 8388608): B = 363626000146 (mod 79164837199872), clock 43, endpoint 1297277003 + 282429536481 z. -/
def route131 : Chain :=
  ⟨⟨363626000146, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363626000146 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 38588 (mod 8388608): B = 364163919634 (mod 79164837199872), clock 43, endpoint 11692764821 + 2541865828329 z. -/
def route132 : Chain :=
  ⟨⟨364163919634, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364163919634 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 38625 (mod 8388608): B = 364513095442 (mod 79164837199872), clock 43, endpoint 1300441817 + 282429536481 z. -/
def route133 : Chain :=
  ⟨⟨364513095442, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364513095442 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 38670 (mod 8388608): B = 364937768722 (mod 79164837199872), clock 43, endpoint 1301956886 + 282429536481 z. -/
def route134 : Chain :=
  ⟨⟨364937768722, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364937768722 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 38840 (mod 8388608): B = 366542090002 (mod 79164837199872), clock 43, endpoint 48432611 + 10460353203 z. -/
def route135 : Chain :=
  ⟨⟨366542090002, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366542090002 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 38856 (mod 8388608): B = 366693084946 (mod 79164837199872), clock 43, endpoint 1308219176 + 282429536481 z. -/
def route136 : Chain :=
  ⟨⟨366693084946, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366693084946 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 39112 (mod 8388608): B = 369109004050 (mod 79164837199872), clock 43, endpoint 1316838242 + 282429536481 z. -/
def route137 : Chain :=
  ⟨⟨369109004050, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369109004050 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 39357 (mod 8388608): B = 371421114130 (mod 79164837199872), clock 43, endpoint 1325086958 + 282429536481 z. -/
def route138 : Chain :=
  ⟨⟨371421114130, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371421114130 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 39700 (mod 8388608): B = 374658068242 (mod 79164837199872), clock 43, endpoint 4009905470 + 847288609443 z. -/
def route139 : Chain :=
  ⟨⟨374658068242, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374658068242 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 39785 (mod 8388608): B = 375460228882 (mod 79164837199872), clock 43, endpoint 49610999 + 10460353203 z. -/
def route140 : Chain :=
  ⟨⟨375460228882, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375460228882 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 39898 (mod 8388608): B = 376526630674 (mod 79164837199872), clock 43, endpoint 447767156 + 94143178827 z. -/
def route141 : Chain :=
  ⟨⟨376526630674, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376526630674 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 39969 (mod 8388608): B = 377196670738 (mod 79164837199872), clock 43, endpoint 12111227183 + 2541865828329 z. -/
def route142 : Chain :=
  ⟨⟨377196670738, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377196670738 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 40570 (mod 8388608): B = 382868418322 (mod 79164837199872), clock 43, endpoint 455308838 + 94143178827 z. -/
def route143 : Chain :=
  ⟨⟨382868418322, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382868418322 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 40713 (mod 8388608): B = 384217935634 (mod 79164837199872), clock 43, endpoint 12336669623 + 2541865828329 z. -/
def route144 : Chain :=
  ⟨⟨384217935634, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384217935634 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 40942 (mod 8388608): B = 386379050770 (mod 79164837199872), clock 43, endpoint 459483698 + 94143178827 z. -/
def route145 : Chain :=
  ⟨⟨386379050770, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386379050770 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 41426 (mod 8388608): B = 390946647826 (mod 79164837199872), clock 43, endpoint 4184239538 + 847288609443 z. -/
def route146 : Chain :=
  ⟨⟨390946647826, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390946647826 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 41464 (mod 8388608): B = 391305260818 (mod 79164837199872), clock 43, endpoint 465341969 + 94143178827 z. -/
def route147 : Chain :=
  ⟨⟨391305260818, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391305260818 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 41561 (mod 8388608): B = 392220667666 (mod 79164837199872), clock 43, endpoint 51825620 + 10460353203 z. -/
def route148 : Chain :=
  ⟨⟨392220667666, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392220667666 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 41569 (mod 8388608): B = 392296165138 (mod 79164837199872), clock 43, endpoint 466520357 + 94143178827 z. -/
def route149 : Chain :=
  ⟨⟨392296165138, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392296165138 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 42043 (mod 8388608): B = 396769390354 (mod 79164837199872), clock 43, endpoint 157279979 + 31381059609 z. -/
def route150 : Chain :=
  ⟨⟨396769390354, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396769390354 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 42056 (mod 8388608): B = 396892073746 (mod 79164837199872), clock 43, endpoint 471985832 + 94143178827 z. -/
def route151 : Chain :=
  ⟨⟨396892073746, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396892073746 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 42298 (mod 8388608): B = 399175872274 (mod 79164837199872), clock 43, endpoint 474701735 + 94143178827 z. -/
def route152 : Chain :=
  ⟨⟨399175872274, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399175872274 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 43135 (mod 8388608): B = 407074795282 (mod 79164837199872), clock 43, endpoint 484095170 + 94143178827 z. -/
def route153 : Chain :=
  ⟨⟨407074795282, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407074795282 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 43241 (mod 8388608): B = 408075136786 (mod 79164837199872), clock 43, endpoint 53920532 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨408075136786, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408075136786 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 43279 (mod 8388608): B = 408433749778 (mod 79164837199872), clock 43, endpoint 53967917 + 10460353203 z. -/
def route155 : Chain :=
  ⟨⟨408433749778, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408433749778 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 43378 (mod 8388608): B = 409368030994 (mod 79164837199872), clock 43, endpoint 486822296 + 94143178827 z. -/
def route156 : Chain :=
  ⟨⟨409368030994, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409368030994 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 43434 (mod 8388608): B = 409896513298 (mod 79164837199872), clock 43, endpoint 1462352312 + 282429536481 z. -/
def route157 : Chain :=
  ⟨⟨409896513298, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409896513298 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 43447 (mod 8388608): B = 410019196690 (mod 79164837199872), clock 43, endpoint 487596665 + 94143178827 z. -/
def route158 : Chain :=
  ⟨⟨410019196690, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410019196690 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 43474 (mod 8388608): B = 410274000658 (mod 79164837199872), clock 43, endpoint 1463699036 + 282429536481 z. -/
def route159 : Chain :=
  ⟨⟨410274000658, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410274000658 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 43830 (mod 8388608): B = 413633638162 (mod 79164837199872), clock 43, endpoint 491894975 + 94143178827 z. -/
def route160 : Chain :=
  ⟨⟨413633638162, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413633638162 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 43924 (mod 8388608): B = 414520733458 (mod 79164837199872), clock 43, endpoint 4436549210 + 847288609443 z. -/
def route161 : Chain :=
  ⟨⟨414520733458, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414520733458 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 44962 (mod 8388608): B = 424316530450 (mod 79164837199872), clock 43, endpoint 1513797356 + 282429536481 z. -/
def route162 : Chain :=
  ⟨⟨424316530450, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424316530450 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 45017 (mod 8388608): B = 424835575570 (mod 79164837199872), clock 43, endpoint 56135153 + 10460353203 z. -/
def route163 : Chain :=
  ⟨⟨424835575570, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424835575570 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 45134 (mod 8388608): B = 425939726098 (mod 79164837199872), clock 43, endpoint 13676294603 + 2541865828329 z. -/
def route164 : Chain :=
  ⟨⟨425939726098, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425939726098 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 45213 (mod 8388608): B = 426685263634 (mod 79164837199872), clock 43, endpoint 169138676 + 31381059609 z. -/
def route165 : Chain :=
  ⟨⟨426685263634, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426685263634 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 45391 (mod 8388608): B = 428365082386 (mod 79164837199872), clock 43, endpoint 169804559 + 31381059609 z. -/
def route166 : Chain :=
  ⟨⟨428365082386, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428365082386 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 45501 (mod 8388608): B = 429403172626 (mod 79164837199872), clock 43, endpoint 510648176 + 94143178827 z. -/
def route167 : Chain :=
  ⟨⟨429403172626, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429403172626 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 46267 (mod 8388608): B = 436632055570 (mod 79164837199872), clock 43, endpoint 519244796 + 94143178827 z. -/
def route168 : Chain :=
  ⟨⟨436632055570, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436632055570 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 46558 (mod 8388608): B = 439378276114 (mod 79164837199872), clock 43, endpoint 4702595519 + 847288609443 z. -/
def route169 : Chain :=
  ⟨⟨439378276114, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439378276114 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 46953 (mod 8388608): B = 443105963794 (mod 79164837199872), clock 43, endpoint 19516430 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨443105963794, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443105963794 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 47005 (mod 8388608): B = 443596697362 (mod 79164837199872), clock 43, endpoint 527527181 + 94143178827 z. -/
def route171 : Chain :=
  ⟨⟨443596697362, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443596697362 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 47034 (mod 8388608): B = 443870375698 (mod 79164837199872), clock 43, endpoint 527852639 + 94143178827 z. -/
def route172 : Chain :=
  ⟨⟨443870375698, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443870375698 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 47346 (mod 8388608): B = 446814777106 (mod 79164837199872), clock 43, endpoint 531354134 + 94143178827 z. -/
def route173 : Chain :=
  ⟨⟨446814777106, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446814777106 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 47547 (mod 8388608): B = 448711651090 (mod 79164837199872), clock 43, endpoint 1600829714 + 282429536481 z. -/
def route174 : Chain :=
  ⟨⟨448711651090, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448711651090 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 47604 (mod 8388608): B = 449249570578 (mod 79164837199872), clock 43, endpoint 129822652982 + 22876792454961 z. -/
def route175 : Chain :=
  ⟨⟨449249570578, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449249570578 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 47607 (mod 8388608): B = 449277882130 (mod 79164837199872), clock 43, endpoint 1602849809 + 282429536481 z. -/
def route176 : Chain :=
  ⟨⟨449277882130, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449277882130 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 47855 (mod 8388608): B = 451618303762 (mod 79164837199872), clock 43, endpoint 1611199532 + 282429536481 z. -/
def route177 : Chain :=
  ⟨⟨451618303762, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451618303762 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 48251 (mod 8388608): B = 455355428626 (mod 79164837199872), clock 43, endpoint 541510715 + 94143178827 z. -/
def route178 : Chain :=
  ⟨⟨455355428626, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455355428626 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 49227 (mod 8388608): B = 464566120210 (mod 79164837199872), clock 43, endpoint 552464111 + 94143178827 z. -/
def route179 : Chain :=
  ⟨⟨464566120210, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464566120210 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 49230 (mod 8388608): B = 464594431762 (mod 79164837199872), clock 43, endpoint 552497780 + 94143178827 z. -/
def route180 : Chain :=
  ⟨⟨464594431762, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464594431762 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 49383 (mod 8388608): B = 466038320914 (mod 79164837199872), clock 43, endpoint 1662644576 + 282429536481 z. -/
def route181 : Chain :=
  ⟨⟨466038320914, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466038320914 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 50016 (mod 8388608): B = 472012058386 (mod 79164837199872), clock 43, endpoint 187106285 + 31381059609 z. -/
def route182 : Chain :=
  ⟨⟨472012058386, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472012058386 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 50066 (mod 8388608): B = 472483917586 (mod 79164837199872), clock 43, endpoint 1685639972 + 282429536481 z. -/
def route183 : Chain :=
  ⟨⟨472483917586, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472483917586 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 50338 (mod 8388608): B = 475050831634 (mod 79164837199872), clock 43, endpoint 5084393186 + 847288609443 z. -/
def route184 : Chain :=
  ⟨⟨475050831634, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475050831634 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 50878 (mod 8388608): B = 480146910994 (mod 79164837199872), clock 43, endpoint 1712978570 + 282429536481 z. -/
def route185 : Chain :=
  ⟨⟨480146910994, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480146910994 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 51004 (mod 8388608): B = 481335996178 (mod 79164837199872), clock 43, endpoint 15454986887 + 2541865828329 z. -/
def route186 : Chain :=
  ⟨⟨481335996178, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481335996178 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 51211 (mod 8388608): B = 483289493266 (mod 79164837199872), clock 43, endpoint 574730030 + 94143178827 z. -/
def route187 : Chain :=
  ⟨⟨483289493266, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483289493266 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 51219 (mod 8388608): B = 483364990738 (mod 79164837199872), clock 43, endpoint 5173378301 + 847288609443 z. -/
def route188 : Chain :=
  ⟨⟨483364990738, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483364990738 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 51307 (mod 8388608): B = 484195462930 (mod 79164837199872), clock 43, endpoint 1727422238 + 282429536481 z. -/
def route189 : Chain :=
  ⟨⟨484195462930, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484195462930 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 51311 (mod 8388608): B = 484233211666 (mod 79164837199872), clock 43, endpoint 191950769 + 31381059609 z. -/
def route190 : Chain :=
  ⟨⟨484233211666, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484233211666 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 51455 (mod 8388608): B = 485592166162 (mod 79164837199872), clock 43, endpoint 577468379 + 94143178827 z. -/
def route191 : Chain :=
  ⟨⟨485592166162, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485592166162 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 51527 (mod 8388608): B = 486271643410 (mod 79164837199872), clock 43, endpoint 1734829247 + 282429536481 z. -/
def route192 : Chain :=
  ⟨⟨486271643410, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486271643410 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 51627 (mod 8388608): B = 487215361810 (mod 79164837199872), clock 43, endpoint 5214588212 + 847288609443 z. -/
def route193 : Chain :=
  ⟨⟨487215361810, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487215361810 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 51712 (mod 8388608): B = 488017522450 (mod 79164837199872), clock 43, endpoint 15669520814 + 2541865828329 z. -/
def route194 : Chain :=
  ⟨⟨488017522450, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488017522450 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 52047 (mod 8388608): B = 491178979090 (mod 79164837199872), clock 43, endpoint 584112242 + 94143178827 z. -/
def route195 : Chain :=
  ⟨⟨491178979090, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491178979090 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 52386 (mod 8388608): B = 494378184466 (mod 79164837199872), clock 43, endpoint 1763750252 + 282429536481 z. -/
def route196 : Chain :=
  ⟨⟨494378184466, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494378184466 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 52719 (mod 8388608): B = 497520766738 (mod 79164837199872), clock 43, endpoint 591653924 + 94143178827 z. -/
def route197 : Chain :=
  ⟨⟨497520766738, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497520766738 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 52862 (mod 8388608): B = 498870284050 (mod 79164837199872), clock 43, endpoint 1779776327 + 282429536481 z. -/
def route198 : Chain :=
  ⟨⟨498870284050, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498870284050 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 52897 (mod 8388608): B = 499200585490 (mod 79164837199872), clock 43, endpoint 1780954715 + 282429536481 z. -/
def route199 : Chain :=
  ⟨⟨499200585490, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499200585490 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 53232 (mod 8388608): B = 502362042130 (mod 79164837199872), clock 43, endpoint 16130102123 + 2541865828329 z. -/
def route200 : Chain :=
  ⟨⟨502362042130, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502362042130 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 53243 (mod 8388608): B = 502465851154 (mod 79164837199872), clock 43, endpoint 5377811759 + 847288609443 z. -/
def route201 : Chain :=
  ⟨⟨502465851154, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502465851154 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 53737 (mod 8388608): B = 507127820050 (mod 79164837199872), clock 43, endpoint 1809236027 + 282429536481 z. -/
def route202 : Chain :=
  ⟨⟨507127820050, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507127820050 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 54227 (mod 8388608): B = 511752040210 (mod 79164837199872), clock 43, endpoint 202859273 + 31381059609 z. -/
def route203 : Chain :=
  ⟨⟨511752040210, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511752040210 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 54358 (mod 8388608): B = 512988311314 (mod 79164837199872), clock 43, endpoint 16471295912 + 2541865828329 z. -/
def route204 : Chain :=
  ⟨⟨512988311314, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512988311314 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 54509 (mod 8388608): B = 514413326098 (mod 79164837199872), clock 43, endpoint 67971404 + 10460353203 z. -/
def route205 : Chain :=
  ⟨⟨514413326098, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514413326098 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 55265 (mod 8388608): B = 521547837202 (mod 79164837199872), clock 43, endpoint 1860681071 + 282429536481 z. -/
def route206 : Chain :=
  ⟨⟨521547837202, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521547837202 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 55582 (mod 8388608): B = 524539424530 (mod 79164837199872), clock 43, endpoint 5614061690 + 847288609443 z. -/
def route207 : Chain :=
  ⟨⟨524539424530, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524539424530 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 56016 (mod 8388608): B = 528635162386 (mod 79164837199872), clock 43, endpoint 628655303 + 94143178827 z. -/
def route208 : Chain :=
  ⟨⟨528635162386, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528635162386 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 56772 (mod 8388608): B = 535769673490 (mod 79164837199872), clock 43, endpoint 1911419084 + 282429536481 z. -/
def route209 : Chain :=
  ⟨⟨535769673490, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535769673490 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 57468 (mod 8388608): B = 542337953554 (mod 79164837199872), clock 43, endpoint 1934852168 + 282429536481 z. -/
def route210 : Chain :=
  ⟨⟨542337953554, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542337953554 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 57582 (mod 8388608): B = 543413792530 (mod 79164837199872), clock 43, endpoint 646230116 + 94143178827 z. -/
def route211 : Chain :=
  ⟨⟨543413792530, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543413792530 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 57747 (mod 8388608): B = 544970927890 (mod 79164837199872), clock 43, endpoint 1944245603 + 282429536481 z. -/
def route212 : Chain :=
  ⟨⟨544970927890, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544970927890 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 57851 (mod 8388608): B = 545952395026 (mod 79164837199872), clock 43, endpoint 1947747098 + 282429536481 z. -/
def route213 : Chain :=
  ⟨⟨545952395026, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545952395026 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 58199 (mod 8388608): B = 549236535058 (mod 79164837199872), clock 43, endpoint 1959463640 + 282429536481 z. -/
def route214 : Chain :=
  ⟨⟨549236535058, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549236535058 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 58582 (mod 8388608): B = 552850976530 (mod 79164837199872), clock 43, endpoint 1972358570 + 282429536481 z. -/
def route215 : Chain :=
  ⟨⟨552850976530, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552850976530 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 58800 (mod 8388608): B = 554908282642 (mod 79164837199872), clock 43, endpoint 5939094728 + 847288609443 z. -/
def route216 : Chain :=
  ⟨⟨554908282642, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554908282642 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 58834 (mod 8388608): B = 555229146898 (mod 79164837199872), clock 43, endpoint 660280988 + 94143178827 z. -/
def route217 : Chain :=
  ⟨⟨555229146898, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555229146898 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 59209 (mod 8388608): B = 558768090898 (mod 79164837199872), clock 43, endpoint 1993468547 + 282429536481 z. -/
def route218 : Chain :=
  ⟨⟨558768090898, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558768090898 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 59732 (mod 8388608): B = 563703738130 (mod 79164837199872), clock 43, endpoint 6033231083 + 847288609443 z. -/
def route219 : Chain :=
  ⟨⟨563703738130, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563703738130 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 59762 (mod 8388608): B = 563986853650 (mod 79164837199872), clock 43, endpoint 223565231 + 31381059609 z. -/
def route220 : Chain :=
  ⟨⟨563986853650, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563986853650 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 59901 (mod 8388608): B = 565298622226 (mod 79164837199872), clock 43, endpoint 24898358 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨565298622226, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565298622226 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 59950 (mod 8388608): B = 565761044242 (mod 79164837199872), clock 43, endpoint 672805568 + 94143178827 z. -/
def route222 : Chain :=
  ⟨⟨565761044242, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565761044242 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 60018 (mod 8388608): B = 566402772754 (mod 79164837199872), clock 43, endpoint 673568714 + 94143178827 z. -/
def route223 : Chain :=
  ⟨⟨566402772754, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566402772754 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 60030 (mod 8388608): B = 566516018962 (mod 79164837199872), clock 43, endpoint 6063330476 + 847288609443 z. -/
def route224 : Chain :=
  ⟨⟨566516018962, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566516018962 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 60400 (mod 8388608): B = 570007777042 (mod 79164837199872), clock 43, endpoint 677855801 + 94143178827 z. -/
def route225 : Chain :=
  ⟨⟨570007777042, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570007777042 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 60717 (mod 8388608): B = 572999364370 (mod 79164837199872), clock 43, endpoint 681413411 + 94143178827 z. -/
def route226 : Chain :=
  ⟨⟨572999364370, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572999364370 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 61167 (mod 8388608): B = 577246097170 (mod 79164837199872), clock 43, endpoint 686463644 + 94143178827 z. -/
def route227 : Chain :=
  ⟨⟨577246097170, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577246097170 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 61217 (mod 8388608): B = 577717956370 (mod 79164837199872), clock 43, endpoint 2061074342 + 282429536481 z. -/
def route228 : Chain :=
  ⟨⟨577717956370, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577717956370 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 61298 (mod 8388608): B = 578482368274 (mod 79164837199872), clock 43, endpoint 2063801468 + 282429536481 z. -/
def route229 : Chain :=
  ⟨⟨578482368274, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578482368274 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 61843 (mod 8388608): B = 583625633554 (mod 79164837199872), clock 43, endpoint 2082150650 + 282429536481 z. -/
def route230 : Chain :=
  ⟨⟨583625633554, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583625633554 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 61860 (mod 8388608): B = 583786065682 (mod 79164837199872), clock 43, endpoint 6248169029 + 847288609443 z. -/
def route231 : Chain :=
  ⟨⟨583786065682, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583786065682 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 62040 (mod 8388608): B = 585484758802 (mod 79164837199872), clock 43, endpoint 2088783290 + 282429536481 z. -/
def route232 : Chain :=
  ⟨⟨585484758802, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585484758802 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 62168 (mod 8388608): B = 586692718354 (mod 79164837199872), clock 43, endpoint 232565870 + 31381059609 z. -/
def route233 : Chain :=
  ⟨⟨586692718354, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586692718354 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 62826 (mod 8388608): B = 592902385426 (mod 79164837199872), clock 43, endpoint 78342464 + 10460353203 z. -/
def route234 : Chain :=
  ⟨⟨592902385426, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592902385426 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 63034 (mod 8388608): B = 594865319698 (mod 79164837199872), clock 43, endpoint 235805501 + 31381059609 z. -/
def route235 : Chain :=
  ⟨⟨594865319698, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594865319698 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 63255 (mod 8388608): B = 596950937362 (mod 79164837199872), clock 43, endpoint 709896728 + 94143178827 z. -/
def route236 : Chain :=
  ⟨⟨596950937362, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596950937362 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 63448 (mod 8388608): B = 598772313874 (mod 79164837199872), clock 43, endpoint 2136188153 + 282429536481 z. -/
def route237 : Chain :=
  ⟨⟨598772313874, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598772313874 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 63501 (mod 8388608): B = 599272484626 (mod 79164837199872), clock 43, endpoint 712657523 + 94143178827 z. -/
def route238 : Chain :=
  ⟨⟨599272484626, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599272484626 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 63689 (mod 8388608): B = 601046675218 (mod 79164837199872), clock 43, endpoint 2144302193 + 282429536481 z. -/
def route239 : Chain :=
  ⟨⟨601046675218, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601046675218 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 63707 (mod 8388608): B = 601216544530 (mod 79164837199872), clock 43, endpoint 714969407 + 94143178827 z. -/
def route240 : Chain :=
  ⟨⟨601216544530, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601216544530 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 63777 (mod 8388608): B = 601877147410 (mod 79164837199872), clock 43, endpoint 715754999 + 94143178827 z. -/
def route241 : Chain :=
  ⟨⟨601877147410, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601877147410 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 64059 (mod 8388608): B = 604538433298 (mod 79164837199872), clock 43, endpoint 718919813 + 94143178827 z. -/
def route242 : Chain :=
  ⟨⟨604538433298, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604538433298 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 64258 (mod 8388608): B = 606416432914 (mod 79164837199872), clock 43, endpoint 80128127 + 10460353203 z. -/
def route243 : Chain :=
  ⟨⟨606416432914, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606416432914 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 64439 (mod 8388608): B = 608124563218 (mod 79164837199872), clock 43, endpoint 723184454 + 94143178827 z. -/
def route244 : Chain :=
  ⟨⟨608124563218, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608124563218 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 64785 (mod 8388608): B = 611389828882 (mod 79164837199872), clock 43, endpoint 6543607700 + 847288609443 z. -/
def route245 : Chain :=
  ⟨⟨611389828882, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611389828882 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 64957 (mod 8388608): B = 613013024530 (mod 79164837199872), clock 43, endpoint 2186993501 + 282429536481 z. -/
def route246 : Chain :=
  ⟨⟨613013024530, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613013024530 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 65127 (mod 8388608): B = 614617345810 (mod 79164837199872), clock 43, endpoint 81211745 + 10460353203 z. -/
def route247 : Chain :=
  ⟨⟨614617345810, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614617345810 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 65185 (mod 8388608): B = 615164702482 (mod 79164837199872), clock 43, endpoint 2194669856 + 282429536481 z. -/
def route248 : Chain :=
  ⟨⟨615164702482, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615164702482 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 65277 (mod 8388608): B = 616032923410 (mod 79164837199872), clock 43, endpoint 732589112 + 94143178827 z. -/
def route249 : Chain :=
  ⟨⟨616032923410, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616032923410 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 65377 (mod 8388608): B = 616976641810 (mod 79164837199872), clock 43, endpoint 6603402467 + 847288609443 z. -/
def route250 : Chain :=
  ⟨⟨616976641810, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616976641810 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 65518 (mod 8388608): B = 618307284754 (mod 79164837199872), clock 43, endpoint 735293792 + 94143178827 z. -/
def route251 : Chain :=
  ⟨⟨618307284754, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618307284754 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 65569 (mod 8388608): B = 618788581138 (mod 79164837199872), clock 43, endpoint 6622795361 + 847288609443 z. -/
def route252 : Chain :=
  ⟨⟨618788581138, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618788581138 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 65622 (mod 8388608): B = 619288751890 (mod 79164837199872), clock 43, endpoint 736460957 + 94143178827 z. -/
def route253 : Chain :=
  ⟨⟨619288751890, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 619288751890 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 65828 (mod 8388608): B = 621232811794 (mod 79164837199872), clock 43, endpoint 6648955571 + 847288609443 z. -/
def route254 : Chain :=
  ⟨⟨621232811794, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621232811794 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 65974 (mod 8388608): B = 622610640658 (mod 79164837199872), clock 43, endpoint 2221234085 + 282429536481 z. -/
def route255 : Chain :=
  ⟨⟨622610640658, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622610640658 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 66322 (mod 8388608): B = 625894780690 (mod 79164837199872), clock 43, endpoint 744316877 + 94143178827 z. -/
def route256 : Chain :=
  ⟨⟨625894780690, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625894780690 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 66621 (mod 8388608): B = 628716498706 (mod 79164837199872), clock 43, endpoint 249224159 + 31381059609 z. -/
def route257 : Chain :=
  ⟨⟨628716498706, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 628716498706 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 67713 (mod 8388608): B = 639021903634 (mod 79164837199872), clock 43, endpoint 759927710 + 94143178827 z. -/
def route258 : Chain :=
  ⟨⟨639021903634, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639021903634 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 67805 (mod 8388608): B = 639890124562 (mod 79164837199872), clock 43, endpoint 253653401 + 31381059609 z. -/
def route259 : Chain :=
  ⟨⟨639890124562, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639890124562 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 67985 (mod 8388608): B = 641588817682 (mod 79164837199872), clock 43, endpoint 2288940884 + 282429536481 z. -/
def route260 : Chain :=
  ⟨⟨641588817682, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641588817682 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 68327 (mod 8388608): B = 644816334610 (mod 79164837199872), clock 43, endpoint 255606158 + 31381059609 z. -/
def route261 : Chain :=
  ⟨⟨644816334610, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644816334610 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 68957 (mod 8388608): B = 650761760530 (mod 79164837199872), clock 43, endpoint 257962934 + 31381059609 z. -/
def route262 : Chain :=
  ⟨⟨650761760530, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 650761760530 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 69034 (mod 8388608): B = 651488423698 (mod 79164837199872), clock 43, endpoint 6972776561 + 847288609443 z. -/
def route263 : Chain :=
  ⟨⟨651488423698, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651488423698 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 69119 (mod 8388608): B = 652290584338 (mod 79164837199872), clock 43, endpoint 2327120651 + 282429536481 z. -/
def route264 : Chain :=
  ⟨⟨652290584338, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652290584338 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 69748 (mod 8388608): B = 658226573074 (mod 79164837199872), clock 43, endpoint 21134681669 + 2541865828329 z. -/
def route265 : Chain :=
  ⟨⟨658226573074, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658226573074 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 70244 (mod 8388608): B = 662907416338 (mod 79164837199872), clock 43, endpoint 2364997403 + 282429536481 z. -/
def route266 : Chain :=
  ⟨⟨662907416338, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662907416338 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 70528 (mod 8388608): B = 665587576594 (mod 79164837199872), clock 43, endpoint 7123677536 + 847288609443 z. -/
def route267 : Chain :=
  ⟨⟨665587576594, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 665587576594 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 71610 (mod 8388608): B = 675798609682 (mod 79164837199872), clock 43, endpoint 803662733 + 94143178827 z. -/
def route268 : Chain :=
  ⟨⟨675798609682, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675798609682 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 72704 (mod 8388608): B = 686122888978 (mod 79164837199872), clock 43, endpoint 2447821235 + 282429536481 z. -/
def route269 : Chain :=
  ⟨⟨686122888978, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 686122888978 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 73130 (mod 8388608): B = 690143129362 (mod 79164837199872), clock 43, endpoint 273573767 + 31381059609 z. -/
def route270 : Chain :=
  ⟨⟨690143129362, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690143129362 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 73305 (mod 8388608): B = 691794636562 (mod 79164837199872), clock 43, endpoint 274228427 + 31381059609 z. -/
def route271 : Chain :=
  ⟨⟨691794636562, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691794636562 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 73377 (mod 8388608): B = 692474113810 (mod 79164837199872), clock 43, endpoint 2470479950 + 282429536481 z. -/
def route272 : Chain :=
  ⟨⟨692474113810, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692474113810 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 73897 (mod 8388608): B = 697381449490 (mod 79164837199872), clock 43, endpoint 276443048 + 31381059609 z. -/
def route273 : Chain :=
  ⟨⟨697381449490, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697381449490 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 74209 (mod 8388608): B = 700325850898 (mod 79164837199872), clock 43, endpoint 277610213 + 31381059609 z. -/
def route274 : Chain :=
  ⟨⟨700325850898, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700325850898 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 74219 (mod 8388608): B = 700420222738 (mod 79164837199872), clock 43, endpoint 7496485787 + 847288609443 z. -/
def route275 : Chain :=
  ⟨⟨700420222738, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700420222738 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 74343 (mod 8388608): B = 701590433554 (mod 79164837199872), clock 43, endpoint 22527031115 + 2541865828329 z. -/
def route276 : Chain :=
  ⟨⟨701590433554, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 701590433554 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 74384 (mod 8388608): B = 701977358098 (mod 79164837199872), clock 43, endpoint 7513151555 + 847288609443 z. -/
def route277 : Chain :=
  ⟨⟨701977358098, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 701977358098 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 74766 (mod 8388608): B = 705582362386 (mod 79164837199872), clock 43, endpoint 279693902 + 31381059609 z. -/
def route278 : Chain :=
  ⟨⟨705582362386, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 705582362386 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 75049 (mod 8388608): B = 708253085458 (mod 79164837199872), clock 43, endpoint 280752581 + 31381059609 z. -/
def route279 : Chain :=
  ⟨⟨708253085458, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708253085458 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 75057 (mod 8388608): B = 708328582930 (mod 79164837199872), clock 43, endpoint 93594170 + 10460353203 z. -/
def route280 : Chain :=
  ⟨⟨708328582930, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708328582930 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 75115 (mod 8388608): B = 708875939602 (mod 79164837199872), clock 43, endpoint 93666494 + 10460353203 z. -/
def route281 : Chain :=
  ⟨⟨708875939602, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708875939602 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 75187 (mod 8388608): B = 709555416850 (mod 79164837199872), clock 43, endpoint 2531419436 + 282429536481 z. -/
def route282 : Chain :=
  ⟨⟨709555416850, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709555416850 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 75222 (mod 8388608): B = 709885718290 (mod 79164837199872), clock 43, endpoint 2532597824 + 282429536481 z. -/
def route283 : Chain :=
  ⟨⟨709885718290, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709885718290 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 75474 (mod 8388608): B = 712263888658 (mod 79164837199872), clock 43, endpoint 847027406 + 94143178827 z. -/
def route284 : Chain :=
  ⟨⟨712263888658, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 712263888658 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 76028 (mod 8388608): B = 717492088594 (mod 79164837199872), clock 43, endpoint 7679203238 + 847288609443 z. -/
def route285 : Chain :=
  ⟨⟨717492088594, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 717492088594 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 76089 (mod 8388608): B = 718067756818 (mod 79164837199872), clock 43, endpoint 94881044 + 10460353203 z. -/
def route286 : Chain :=
  ⟨⟨718067756818, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718067756818 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 76256 (mod 8388608): B = 719643766546 (mod 79164837199872), clock 43, endpoint 2567410769 + 282429536481 z. -/
def route287 : Chain :=
  ⟨⟨719643766546, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 719643766546 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 76396 (mod 8388608): B = 720964972306 (mod 79164837199872), clock 43, endpoint 2572124321 + 282429536481 z. -/
def route288 : Chain :=
  ⟨⟨720964972306, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720964972306 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 76448 (mod 8388608): B = 721455705874 (mod 79164837199872), clock 43, endpoint 857958356 + 94143178827 z. -/
def route289 : Chain :=
  ⟨⟨721455705874, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 721455705874 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 76510 (mod 8388608): B = 722040811282 (mod 79164837199872), clock 43, endpoint 2575962497 + 282429536481 z. -/
def route290 : Chain :=
  ⟨⟨722040811282, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 722040811282 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 76604 (mod 8388608): B = 722927906578 (mod 79164837199872), clock 43, endpoint 7737381929 + 847288609443 z. -/
def route291 : Chain :=
  ⟨⟨722927906578, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 722927906578 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 76623 (mod 8388608): B = 723107213074 (mod 79164837199872), clock 43, endpoint 859922336 + 94143178827 z. -/
def route292 : Chain :=
  ⟨⟨723107213074, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 723107213074 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 77551 (mod 8388608): B = 731864919826 (mod 79164837199872), clock 43, endpoint 290112347 + 31381059609 z. -/
def route293 : Chain :=
  ⟨⟨731864919826, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731864919826 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 77597 (mod 8388608): B = 732299030290 (mod 79164837199872), clock 43, endpoint 870853286 + 94143178827 z. -/
def route294 : Chain :=
  ⟨⟨732299030290, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732299030290 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 77634 (mod 8388608): B = 732648206098 (mod 79164837199872), clock 43, endpoint 871268528 + 94143178827 z. -/
def route295 : Chain :=
  ⟨⟨732648206098, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732648206098 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 77770 (mod 8388608): B = 733931663122 (mod 79164837199872), clock 43, endpoint 290931608 + 31381059609 z. -/
def route296 : Chain :=
  ⟨⟨733931663122, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733931663122 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 78088 (mod 8388608): B = 736932687634 (mod 79164837199872), clock 43, endpoint 2629090955 + 282429536481 z. -/
def route297 : Chain :=
  ⟨⟨736932687634, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736932687634 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 78130 (mod 8388608): B = 737329049362 (mod 79164837199872), clock 43, endpoint 23674545182 + 2541865828329 z. -/
def route298 : Chain :=
  ⟨⟨737329049362, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737329049362 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 78275 (mod 8388608): B = 738697441042 (mod 79164837199872), clock 43, endpoint 7906160738 + 847288609443 z. -/
def route299 : Chain :=
  ⟨⟨738697441042, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738697441042 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 78640 (mod 8388608): B = 742142013202 (mod 79164837199872), clock 43, endpoint 7943027447 + 847288609443 z. -/
def route300 : Chain :=
  ⟨⟨742142013202, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742142013202 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 78657 (mod 8388608): B = 742302445330 (mod 79164837199872), clock 43, endpoint 2648248175 + 282429536481 z. -/
def route301 : Chain :=
  ⟨⟨742302445330, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742302445330 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 79099 (mod 8388608): B = 746473680658 (mod 79164837199872), clock 43, endpoint 7989388589 + 847288609443 z. -/
def route302 : Chain :=
  ⟨⟨746473680658, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 746473680658 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 79585 (mod 8388608): B = 751060152082 (mod 79164837199872), clock 43, endpoint 893164097 + 94143178827 z. -/
def route303 : Chain :=
  ⟨⟨751060152082, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751060152082 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 79643 (mod 8388608): B = 751607508754 (mod 79164837199872), clock 43, endpoint 2681445044 + 282429536481 z. -/
def route304 : Chain :=
  ⟨⟨751607508754, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751607508754 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 80124 (mod 8388608): B = 756146794258 (mod 79164837199872), clock 43, endpoint 8092918379 + 847288609443 z. -/
def route305 : Chain :=
  ⟨⟨756146794258, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756146794258 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 80507 (mod 8388608): B = 759761235730 (mod 79164837199872), clock 43, endpoint 8131603169 + 847288609443 z. -/
def route306 : Chain :=
  ⟨⟨759761235730, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 759761235730 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 80931 (mod 8388608): B = 763762601746 (mod 79164837199872), clock 43, endpoint 2724809717 + 282429536481 z. -/
def route307 : Chain :=
  ⟨⟨763762601746, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763762601746 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 81450 (mod 8388608): B = 768660500242 (mod 79164837199872), clock 43, endpoint 304698170 + 31381059609 z. -/
def route308 : Chain :=
  ⟨⟨768660500242, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768660500242 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 81680 (mod 8388608): B = 770831052562 (mod 79164837199872), clock 43, endpoint 8250081650 + 847288609443 z. -/
def route309 : Chain :=
  ⟨⟨770831052562, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770831052562 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 81983 (mod 8388608): B = 773690519314 (mod 79164837199872), clock 43, endpoint 920076230 + 94143178827 z. -/
def route310 : Chain :=
  ⟨⟨773690519314, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773690519314 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 82055 (mod 8388608): B = 774369996562 (mod 79164837199872), clock 43, endpoint 920884268 + 94143178827 z. -/
def route311 : Chain :=
  ⟨⟨774369996562, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774369996562 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 82558 (mod 8388608): B = 779116900114 (mod 79164837199872), clock 43, endpoint 8338763753 + 847288609443 z. -/
def route312 : Chain :=
  ⟨⟨779116900114, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779116900114 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 82634 (mod 8388608): B = 779834126098 (mod 79164837199872), clock 43, endpoint 309127412 + 31381059609 z. -/
def route313 : Chain :=
  ⟨⟨779834126098, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779834126098 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 82776 (mod 8388608): B = 781174206226 (mod 79164837199872), clock 43, endpoint 2786927591 + 282429536481 z. -/
def route314 : Chain :=
  ⟨⟨781174206226, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781174206226 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 83016 (mod 8388608): B = 783439130386 (mod 79164837199872), clock 43, endpoint 310556441 + 31381059609 z. -/
def route315 : Chain :=
  ⟨⟨783439130386, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 783439130386 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 83643 (mod 8388608): B = 789356244754 (mod 79164837199872), clock 43, endpoint 312901994 + 31381059609 z. -/
def route316 : Chain :=
  ⟨⟨789356244754, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789356244754 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 83691 (mod 8388608): B = 789809229586 (mod 79164837199872), clock 43, endpoint 939244673 + 94143178827 z. -/
def route317 : Chain :=
  ⟨⟨789809229586, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789809229586 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 83794 (mod 8388608): B = 790781259538 (mod 79164837199872), clock 43, endpoint 940400615 + 94143178827 z. -/
def route318 : Chain :=
  ⟨⟨790781259538, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790781259538 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 84108 (mod 8388608): B = 793744535314 (mod 79164837199872), clock 43, endpoint 943924556 + 94143178827 z. -/
def route319 : Chain :=
  ⟨⟨793744535314, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 793744535314 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 85343 (mod 8388608): B = 805399457554 (mod 79164837199872), clock 43, endpoint 2873353925 + 282429536481 z. -/
def route320 : Chain :=
  ⟨⟨805399457554, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805399457554 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 85700 (mod 8388608): B = 808768532242 (mod 79164837199872), clock 43, endpoint 2885373479 + 282429536481 z. -/
def route321 : Chain :=
  ⟨⟨808768532242, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808768532242 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 85919 (mod 8388608): B = 810835275538 (mod 79164837199872), clock 43, endpoint 964248941 + 94143178827 z. -/
def route322 : Chain :=
  ⟨⟨810835275538, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 810835275538 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 85976 (mod 8388608): B = 811373195026 (mod 79164837199872), clock 43, endpoint 321629546 + 31381059609 z. -/
def route323 : Chain :=
  ⟨⟨811373195026, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 811373195026 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 86718 (mod 8388608): B = 818375585554 (mod 79164837199872), clock 43, endpoint 8758943201 + 847288609443 z. -/
def route324 : Chain :=
  ⟨⟨818375585554, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818375585554 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 86849 (mod 8388608): B = 819611856658 (mod 79164837199872), clock 43, endpoint 2924058269 + 282429536481 z. -/
def route325 : Chain :=
  ⟨⟨819611856658, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 819611856658 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 87031 (mod 8388608): B = 821329424146 (mod 79164837199872), clock 43, endpoint 976728629 + 94143178827 z. -/
def route326 : Chain :=
  ⟨⟨821329424146, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821329424146 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 87119 (mod 8388608): B = 822159896338 (mod 79164837199872), clock 43, endpoint 2933148692 + 282429536481 z. -/
def route327 : Chain :=
  ⟨⟨822159896338, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 822159896338 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 87256 (mod 8388608): B = 823452790546 (mod 79164837199872), clock 43, endpoint 2937761237 + 282429536481 z. -/
def route328 : Chain :=
  ⟨⟨823452790546, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823452790546 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 87360 (mod 8388608): B = 824434257682 (mod 79164837199872), clock 43, endpoint 2941262732 + 282429536481 z. -/
def route329 : Chain :=
  ⟨⟨824434257682, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824434257682 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 87517 (mod 8388608): B = 825915895570 (mod 79164837199872), clock 43, endpoint 8839645931 + 847288609443 z. -/
def route330 : Chain :=
  ⟨⟨825915895570, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825915895570 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 88276 (mod 8388608): B = 833078718226 (mod 79164837199872), clock 43, endpoint 2972102825 + 282429536481 z. -/
def route331 : Chain :=
  ⟨⟨833078718226, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833078718226 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 88737 (mod 8388608): B = 837429260050 (mod 79164837199872), clock 43, endpoint 995874626 + 94143178827 z. -/
def route332 : Chain :=
  ⟨⟨837429260050, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837429260050 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 89204 (mod 8388608): B = 841836424978 (mod 79164837199872), clock 43, endpoint 27030122435 + 2541865828329 z. -/
def route333 : Chain :=
  ⟨⟨841836424978, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841836424978 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 89247 (mod 8388608): B = 842242223890 (mod 79164837199872), clock 43, endpoint 111288692 + 10460353203 z. -/
def route334 : Chain :=
  ⟨⟨842242223890, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842242223890 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 89398 (mod 8388608): B = 843667238674 (mod 79164837199872), clock 43, endpoint 1003292858 + 94143178827 z. -/
def route335 : Chain :=
  ⟨⟨843667238674, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843667238674 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 89601 (mod 8388608): B = 845582987026 (mod 79164837199872), clock 43, endpoint 335190359 + 31381059609 z. -/
def route336 : Chain :=
  ⟨⟨845582987026, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845582987026 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 89634 (mod 8388608): B = 845894414098 (mod 79164837199872), clock 43, endpoint 3017824274 + 282429536481 z. -/
def route337 : Chain :=
  ⟨⟨845894414098, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845894414098 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 89839 (mod 8388608): B = 847829036818 (mod 79164837199872), clock 43, endpoint 112026899 + 10460353203 z. -/
def route338 : Chain :=
  ⟨⟨847829036818, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847829036818 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 90034 (mod 8388608): B = 849669287698 (mod 79164837199872), clock 43, endpoint 9093874691 + 847288609443 z. -/
def route339 : Chain :=
  ⟨⟨849669287698, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 849669287698 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 90272 (mod 8388608): B = 851915337490 (mod 79164837199872), clock 43, endpoint 3039304601 + 282429536481 z. -/
def route340 : Chain :=
  ⟨⟨851915337490, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851915337490 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 90504 (mod 8388608): B = 854104764178 (mod 79164837199872), clock 43, endpoint 3047115629 + 282429536481 z. -/
def route341 : Chain :=
  ⟨⟨854104764178, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854104764178 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 90526 (mod 8388608): B = 854312382226 (mod 79164837199872), clock 43, endpoint 9143568989 + 847288609443 z. -/
def route342 : Chain :=
  ⟨⟨854312382226, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854312382226 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 90814 (mod 8388608): B = 857030291218 (mod 79164837199872), clock 43, endpoint 339728087 + 31381059609 z. -/
def route343 : Chain :=
  ⟨⟨857030291218, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857030291218 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 90856 (mod 8388608): B = 857426652946 (mod 79164837199872), clock 43, endpoint 3058966844 + 282429536481 z. -/
def route344 : Chain :=
  ⟨⟨857426652946, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857426652946 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 91487 (mod 8388608): B = 863381516050 (mod 79164837199872), clock 43, endpoint 1026737165 + 94143178827 z. -/
def route345 : Chain :=
  ⟨⟨863381516050, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863381516050 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 91581 (mod 8388608): B = 864268611346 (mod 79164837199872), clock 43, endpoint 342597368 + 31381059609 z. -/
def route346 : Chain :=
  ⟨⟨864268611346, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864268611346 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 91903 (mod 8388608): B = 867307384594 (mod 79164837199872), clock 43, endpoint 9282652427 + 847288609443 z. -/
def route347 : Chain :=
  ⟨⟨867307384594, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867307384594 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 92686 (mod 8388608): B = 874696699666 (mod 79164837199872), clock 43, endpoint 3120579695 + 282429536481 z. -/
def route348 : Chain :=
  ⟨⟨874696699666, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874696699666 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 93042 (mod 8388608): B = 878056337170 (mod 79164837199872), clock 43, endpoint 348062843 + 31381059609 z. -/
def route349 : Chain :=
  ⟨⟨878056337170, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878056337170 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 93262 (mod 8388608): B = 880132517650 (mod 79164837199872), clock 43, endpoint 1046657531 + 94143178827 z. -/
def route350 : Chain :=
  ⟨⟨880132517650, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880132517650 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 93706 (mod 8388608): B = 884322627346 (mod 79164837199872), clock 43, endpoint 116848937 + 10460353203 z. -/
def route351 : Chain :=
  ⟨⟨884322627346, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884322627346 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 93739 (mod 8388608): B = 884634054418 (mod 79164837199872), clock 43, endpoint 350670260 + 31381059609 z. -/
def route352 : Chain :=
  ⟨⟨884634054418, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884634054418 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 93785 (mod 8388608): B = 885068164882 (mod 79164837199872), clock 43, endpoint 1052527025 + 94143178827 z. -/
def route353 : Chain :=
  ⟨⟨885068164882, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 885068164882 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 94332 (mod 8388608): B = 890230304530 (mod 79164837199872), clock 43, endpoint 9527992775 + 847288609443 z. -/
def route354 : Chain :=
  ⟨⟨890230304530, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890230304530 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 94365 (mod 8388608): B = 890541731602 (mod 79164837199872), clock 43, endpoint 117670691 + 10460353203 z. -/
def route355 : Chain :=
  ⟨⟨890541731602, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890541731602 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 94575 (mod 8388608): B = 892523540242 (mod 79164837199872), clock 43, endpoint 117932555 + 10460353203 z. -/
def route356 : Chain :=
  ⟨⟨892523540242, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892523540242 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 94623 (mod 8388608): B = 892976525074 (mod 79164837199872), clock 43, endpoint 353977229 + 31381059609 z. -/
def route357 : Chain :=
  ⟨⟨892976525074, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892976525074 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 94724 (mod 8388608): B = 893929680658 (mod 79164837199872), clock 43, endpoint 1063065179 + 94143178827 z. -/
def route358 : Chain :=
  ⟨⟨893929680658, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893929680658 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 94891 (mod 8388608): B = 895505690386 (mod 79164837199872), clock 43, endpoint 3194818130 + 282429536481 z. -/
def route359 : Chain :=
  ⟨⟨895505690386, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895505690386 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 94942 (mod 8388608): B = 895986986770 (mod 79164837199872), clock 43, endpoint 9589605626 + 847288609443 z. -/
def route360 : Chain :=
  ⟨⟨895986986770, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895986986770 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 95123 (mod 8388608): B = 897695117074 (mod 79164837199872), clock 43, endpoint 3202629158 + 282429536481 z. -/
def route361 : Chain :=
  ⟨⟨897695117074, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897695117074 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 95281 (mod 8388608): B = 899186192146 (mod 79164837199872), clock 43, endpoint 1069316246 + 94143178827 z. -/
def route362 : Chain :=
  ⟨⟨899186192146, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 899186192146 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 95337 (mod 8388608): B = 899714674450 (mod 79164837199872), clock 43, endpoint 118882748 + 10460353203 z. -/
def route363 : Chain :=
  ⟨⟨899714674450, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 899714674450 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 95482 (mod 8388608): B = 901083066130 (mod 79164837199872), clock 43, endpoint 119063558 + 10460353203 z. -/
def route364 : Chain :=
  ⟨⟨901083066130, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901083066130 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 96033 (mod 8388608): B = 906282954514 (mod 79164837199872), clock 43, endpoint 9699801725 + 847288609443 z. -/
def route365 : Chain :=
  ⟨⟨906282954514, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906282954514 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 96074 (mod 8388608): B = 906669879058 (mod 79164837199872), clock 43, endpoint 119801765 + 10460353203 z. -/
def route366 : Chain :=
  ⟨⟨906669879058, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906669879058 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 96087 (mod 8388608): B = 906792562450 (mod 79164837199872), clock 43, endpoint 9705255977 + 847288609443 z. -/
def route367 : Chain :=
  ⟨⟨906792562450, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906792562450 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 96217 (mod 8388608): B = 908019396370 (mod 79164837199872), clock 43, endpoint 119980082 + 10460353203 z. -/
def route368 : Chain :=
  ⟨⟨908019396370, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908019396370 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 96351 (mod 8388608): B = 909283979026 (mod 79164837199872), clock 43, endpoint 120147176 + 10460353203 z. -/
def route369 : Chain :=
  ⟨⟨909283979026, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909283979026 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 96674 (mod 8388608): B = 912332189458 (mod 79164837199872), clock 43, endpoint 1084949525 + 94143178827 z. -/
def route370 : Chain :=
  ⟨⟨912332189458, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912332189458 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 97053 (mod 8388608): B = 915908882194 (mod 79164837199872), clock 43, endpoint 3267608831 + 282429536481 z. -/
def route371 : Chain :=
  ⟨⟨915908882194, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915908882194 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 97259 (mod 8388608): B = 917852942098 (mod 79164837199872), clock 43, endpoint 363838277 + 31381059609 z. -/
def route372 : Chain :=
  ⟨⟨917852942098, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917852942098 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 97298 (mod 8388608): B = 918220992274 (mod 79164837199872), clock 43, endpoint 88448153735 + 7625597484987 z. -/
def route373 : Chain :=
  ⟨⟨918220992274, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918220992274 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 97544 (mod 8388608): B = 920542539538 (mod 79164837199872), clock 43, endpoint 1094713310 + 94143178827 z. -/
def route374 : Chain :=
  ⟨⟨920542539538, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920542539538 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 97646 (mod 8388608): B = 921505132306 (mod 79164837199872), clock 43, endpoint 9862722263 + 847288609443 z. -/
def route375 : Chain :=
  ⟨⟨921505132306, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921505132306 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 97683 (mod 8388608): B = 921854308114 (mod 79164837199872), clock 43, endpoint 1096273271 + 94143178827 z. -/
def route376 : Chain :=
  ⟨⟨921854308114, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921854308114 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 98090 (mod 8388608): B = 925695242002 (mod 79164837199872), clock 43, endpoint 366946976 + 31381059609 z. -/
def route377 : Chain :=
  ⟨⟨925695242002, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925695242002 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 98203 (mod 8388608): B = 926761643794 (mod 79164837199872), clock 43, endpoint 9918981866 + 847288609443 z. -/
def route378 : Chain :=
  ⟨⟨926761643794, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926761643794 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 98370 (mod 8388608): B = 928337653522 (mod 79164837199872), clock 43, endpoint 367994432 + 31381059609 z. -/
def route379 : Chain :=
  ⟨⟨928337653522, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928337653522 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 98606 (mod 8388608): B = 930564828946 (mod 79164837199872), clock 43, endpoint 3319895585 + 282429536481 z. -/
def route380 : Chain :=
  ⟨⟨930564828946, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 930564828946 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 98930 (mod 8388608): B = 933622476562 (mod 79164837199872), clock 43, endpoint 370089344 + 31381059609 z. -/
def route381 : Chain :=
  ⟨⟨933622476562, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933622476562 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 98973 (mod 8388608): B = 934028275474 (mod 79164837199872), clock 43, endpoint 1110750608 + 94143178827 z. -/
def route382 : Chain :=
  ⟨⟨934028275474, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934028275474 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 98987 (mod 8388608): B = 934160396050 (mod 79164837199872), clock 43, endpoint 3332723177 + 282429536481 z. -/
def route383 : Chain :=
  ⟨⟨934160396050, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934160396050 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 99004 (mod 8388608): B = 934320828178 (mod 79164837199872), clock 43, endpoint 9999886610 + 847288609443 z. -/
def route384 : Chain :=
  ⟨⟨934320828178, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934320828178 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 99544 (mod 8388608): B = 939416907538 (mod 79164837199872), clock 43, endpoint 3351476378 + 282429536481 z. -/
def route385 : Chain :=
  ⟨⟨939416907538, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939416907538 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 99737 (mod 8388608): B = 941238284050 (mod 79164837199872), clock 43, endpoint 1119324782 + 94143178827 z. -/
def route386 : Chain :=
  ⟨⟨941238284050, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941238284050 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 100391 (mod 8388608): B = 947410202386 (mod 79164837199872), clock 43, endpoint 375554819 + 31381059609 z. -/
def route387 : Chain :=
  ⟨⟨947410202386, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 947410202386 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 100878 (mod 8388608): B = 952006110994 (mod 79164837199872), clock 43, endpoint 3396389789 + 282429536481 z. -/
def route388 : Chain :=
  ⟨⟨952006110994, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952006110994 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 100886 (mod 8388608): B = 952081608466 (mod 79164837199872), clock 43, endpoint 1132219712 + 94143178827 z. -/
def route389 : Chain :=
  ⟨⟨952081608466, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952081608466 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 100923 (mod 8388608): B = 952430784274 (mod 79164837199872), clock 43, endpoint 1132634954 + 94143178827 z. -/
def route390 : Chain :=
  ⟨⟨952430784274, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952430784274 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 101248 (mod 8388608): B = 955497869074 (mod 79164837199872), clock 43, endpoint 10226541095 + 847288609443 z. -/
def route391 : Chain :=
  ⟨⟨955497869074, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955497869074 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 101641 (mod 8388608): B = 959206682386 (mod 79164837199872), clock 43, endpoint 126743654 + 10460353203 z. -/
def route392 : Chain :=
  ⟨⟨959206682386, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959206682386 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 101679 (mod 8388608): B = 959565295378 (mod 79164837199872), clock 43, endpoint 126791039 + 10460353203 z. -/
def route393 : Chain :=
  ⟨⟨959565295378, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959565295378 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 102826 (mod 8388608): B = 970389745426 (mod 79164837199872), clock 43, endpoint 384663944 + 31381059609 z. -/
def route394 : Chain :=
  ⟨⟨970389745426, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970389745426 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 102900 (mod 8388608): B = 971088097042 (mod 79164837199872), clock 43, endpoint 31180202444 + 2541865828329 z. -/
def route395 : Chain :=
  ⟨⟨971088097042, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 971088097042 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 103741 (mod 8388608): B = 979024768786 (mod 79164837199872), clock 43, endpoint 1164260639 + 94143178827 z. -/
def route396 : Chain :=
  ⟨⟨979024768786, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979024768786 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 104413 (mod 8388608): B = 985366556434 (mod 79164837199872), clock 43, endpoint 31638662660 + 2541865828329 z. -/
def route397 : Chain :=
  ⟨⟨985366556434, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 985366556434 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 104750 (mod 8388608): B = 988546887442 (mod 79164837199872), clock 43, endpoint 1175584385 + 94143178827 z. -/
def route398 : Chain :=
  ⟨⟨988546887442, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988546887442 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 105239 (mod 8388608): B = 993161670418 (mod 79164837199872), clock 43, endpoint 1181072306 + 94143178827 z. -/
def route399 : Chain :=
  ⟨⟨993161670418, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993161670418 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 105385 (mod 8388608): B = 994539499282 (mod 79164837199872), clock 43, endpoint 1182710828 + 94143178827 z. -/
def route400 : Chain :=
  ⟨⟨994539499282, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 994539499282 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 105780 (mod 8388608): B = 998267186962 (mod 79164837199872), clock 43, endpoint 10684294274 + 847288609443 z. -/
def route401 : Chain :=
  ⟨⟨998267186962, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 998267186962 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 105895 (mod 8388608): B = 999352463122 (mod 79164837199872), clock 43, endpoint 3565303271 + 282429536481 z. -/
def route402 : Chain :=
  ⟨⟨999352463122, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999352463122 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 105966 (mod 8388608): B = 1000022503186 (mod 79164837199872), clock 43, endpoint 10703081144 + 847288609443 z. -/
def route403 : Chain :=
  ⟨⟨1000022503186, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000022503186 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 106062 (mod 8388608): B = 1000928472850 (mod 79164837199872), clock 43, endpoint 132256514 + 10460353203 z. -/
def route404 : Chain :=
  ⟨⟨1000928472850, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000928472850 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 106204 (mod 8388608): B = 1002268552978 (mod 79164837199872), clock 43, endpoint 3575706752 + 282429536481 z. -/
def route405 : Chain :=
  ⟨⟨1002268552978, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1002268552978 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 106366 (mod 8388608): B = 1003797376786 (mod 79164837199872), clock 43, endpoint 32230449038 + 2541865828329 z. -/
def route406 : Chain :=
  ⟨⟨1003797376786, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003797376786 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 106410 (mod 8388608): B = 1004212612882 (mod 79164837199872), clock 43, endpoint 398071379 + 31381059609 z. -/
def route407 : Chain :=
  ⟨⟨1004212612882, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1004212612882 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 106423 (mod 8388608): B = 1004335296274 (mod 79164837199872), clock 43, endpoint 1194360032 + 94143178827 z. -/
def route408 : Chain :=
  ⟨⟨1004335296274, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1004335296274 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 106515 (mod 8388608): B = 1005203517202 (mod 79164837199872), clock 43, endpoint 10758532709 + 847288609443 z. -/
def route409 : Chain :=
  ⟨⟨1005203517202, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005203517202 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 106703 (mod 8388608): B = 1006977707794 (mod 79164837199872), clock 43, endpoint 1197502400 + 94143178827 z. -/
def route410 : Chain :=
  ⟨⟨1006977707794, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1006977707794 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 106911 (mod 8388608): B = 1008940642066 (mod 79164837199872), clock 43, endpoint 133315193 + 10460353203 z. -/
def route411 : Chain :=
  ⟨⟨1008940642066, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008940642066 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 106969 (mod 8388608): B = 1009487998738 (mod 79164837199872), clock 43, endpoint 133387517 + 10460353203 z. -/
def route412 : Chain :=
  ⟨⟨1009487998738, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009487998738 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 107068 (mod 8388608): B = 1010422279954 (mod 79164837199872), clock 43, endpoint 10814388293 + 847288609443 z. -/
def route413 : Chain :=
  ⟨⟨1010422279954, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010422279954 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 107376 (mod 8388608): B = 1013328932626 (mod 79164837199872), clock 43, endpoint 3615165911 + 282429536481 z. -/
def route414 : Chain :=
  ⟨⟨1013328932626, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013328932626 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 107503 (mod 8388608): B = 1014527454994 (mod 79164837199872), clock 43, endpoint 134053400 + 10460353203 z. -/
def route415 : Chain :=
  ⟨⟨1014527454994, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1014527454994 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 108153 (mod 8388608): B = 1020661624594 (mod 79164837199872), clock 43, endpoint 134863931 + 10460353203 z. -/
def route416 : Chain :=
  ⟨⟨1020661624594, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020661624594 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 108432 (mod 8388608): B = 1023294598930 (mod 79164837199872), clock 43, endpoint 3650719556 + 282429536481 z. -/
def route417 : Chain :=
  ⟨⟨1023294598930, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023294598930 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 108739 (mod 8388608): B = 1026191814418 (mod 79164837199872), clock 43, endpoint 10983167102 + 847288609443 z. -/
def route418 : Chain :=
  ⟨⟨1026191814418, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026191814418 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 108786 (mod 8388608): B = 1026635362066 (mod 79164837199872), clock 43, endpoint 10987914323 + 847288609443 z. -/
def route419 : Chain :=
  ⟨⟨1026635362066, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026635362066 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 109337 (mod 8388608): B = 1031835250450 (mod 79164837199872), clock 43, endpoint 136340345 + 10460353203 z. -/
def route420 : Chain :=
  ⟨⟨1031835250450, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031835250450 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 109728 (mod 8388608): B = 1035525189394 (mod 79164837199872), clock 43, endpoint 1231451192 + 94143178827 z. -/
def route421 : Chain :=
  ⟨⟨1035525189394, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1035525189394 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 109755 (mod 8388608): B = 1035779993362 (mod 79164837199872), clock 43, endpoint 3695262617 + 282429536481 z. -/
def route422 : Chain :=
  ⟨⟨1035779993362, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1035779993362 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 109934 (mod 8388608): B = 1037469249298 (mod 79164837199872), clock 43, endpoint 99934809176 + 7625597484987 z. -/
def route423 : Chain :=
  ⟨⟨1037469249298, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037469249298 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 110134 (mod 8388608): B = 1039356686098 (mod 79164837199872), clock 43, endpoint 412002542 + 31381059609 z. -/
def route424 : Chain :=
  ⟨⟨1039356686098, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1039356686098 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 110424 (mod 8388608): B = 1042093469458 (mod 79164837199872), clock 43, endpoint 1239262220 + 94143178827 z. -/
def route425 : Chain :=
  ⟨⟨1042093469458, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042093469458 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 110462 (mod 8388608): B = 1042452082450 (mod 79164837199872), clock 43, endpoint 33471594461 + 2541865828329 z. -/
def route426 : Chain :=
  ⟨⟨1042452082450, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042452082450 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 110522 (mod 8388608): B = 1043018313490 (mod 79164837199872), clock 43, endpoint 413454017 + 31381059609 z. -/
def route427 : Chain :=
  ⟨⟨1043018313490, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043018313490 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 110580 (mod 8388608): B = 1043565670162 (mod 79164837199872), clock 43, endpoint 3723038903 + 282429536481 z. -/
def route428 : Chain :=
  ⟨⟨1043565670162, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043565670162 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 110772 (mod 8388608): B = 1045377609490 (mod 79164837199872), clock 43, endpoint 1243167734 + 94143178827 z. -/
def route429 : Chain :=
  ⟨⟨1045377609490, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045377609490 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 111137 (mod 8388608): B = 1048822181650 (mod 79164837199872), clock 43, endpoint 3741792104 + 282429536481 z. -/
def route430 : Chain :=
  ⟨⟨1048822181650, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048822181650 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 111311 (mod 8388608): B = 1050464251666 (mod 79164837199872), clock 43, endpoint 3747650375 + 282429536481 z. -/
def route431 : Chain :=
  ⟨⟨1050464251666, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1050464251666 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 111600 (mod 8388608): B = 1053191597842 (mod 79164837199872), clock 43, endpoint 3757380491 + 282429536481 z. -/
def route432 : Chain :=
  ⟨⟨1053191597842, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053191597842 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 111756 (mod 8388608): B = 1054663798546 (mod 79164837199872), clock 43, endpoint 11287898201 + 847288609443 z. -/
def route433 : Chain :=
  ⟨⟨1054663798546, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054663798546 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 111886 (mod 8388608): B = 1055890632466 (mod 79164837199872), clock 43, endpoint 1255669868 + 94143178827 z. -/
def route434 : Chain :=
  ⟨⟨1055890632466, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055890632466 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 113001 (mod 8388608): B = 1066413092626 (mod 79164837199872), clock 43, endpoint 1268183225 + 94143178827 z. -/
def route435 : Chain :=
  ⟨⟨1066413092626, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066413092626 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 113212 (mod 8388608): B = 1068404338450 (mod 79164837199872), clock 43, endpoint 34304883014 + 2541865828329 z. -/
def route436 : Chain :=
  ⟨⟨1068404338450, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1068404338450 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 113489 (mod 8388608): B = 1071018438418 (mod 79164837199872), clock 43, endpoint 1273659923 + 94143178827 z. -/
def route437 : Chain :=
  ⟨⟨1071018438418, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1071018438418 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 113662 (mod 8388608): B = 1072651071250 (mod 79164837199872), clock 43, endpoint 1275601457 + 94143178827 z. -/
def route438 : Chain :=
  ⟨⟨1072651071250, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072651071250 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 113694 (mod 8388608): B = 1072953061138 (mod 79164837199872), clock 43, endpoint 11483645258 + 847288609443 z. -/
def route439 : Chain :=
  ⟨⟨1072953061138, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072953061138 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 113886 (mod 8388608): B = 1074765000466 (mod 79164837199872), clock 43, endpoint 3834346052 + 282429536481 z. -/
def route440 : Chain :=
  ⟨⟨1074765000466, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074765000466 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 113963 (mod 8388608): B = 1075491663634 (mod 79164837199872), clock 43, endpoint 426326501 + 31381059609 z. -/
def route441 : Chain :=
  ⟨⟨1075491663634, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075491663634 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 113972 (mod 8388608): B = 1075576598290 (mod 79164837199872), clock 43, endpoint 103605521006 + 7625597484987 z. -/
def route442 : Chain :=
  ⟨⟨1075576598290, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075576598290 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 114008 (mod 8388608): B = 1075916336914 (mod 79164837199872), clock 43, endpoint 11515360727 + 847288609443 z. -/
def route443 : Chain :=
  ⟨⟨1075916336914, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075916336914 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 114219 (mod 8388608): B = 1077907582738 (mod 79164837199872), clock 43, endpoint 1281852524 + 94143178827 z. -/
def route444 : Chain :=
  ⟨⟨1077907582738, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1077907582738 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 114466 (mod 8388608): B = 1080238567186 (mod 79164837199872), clock 43, endpoint 1284624542 + 94143178827 z. -/
def route445 : Chain :=
  ⟨⟨1080238567186, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1080238567186 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 114838 (mod 8388608): B = 1083749199634 (mod 79164837199872), clock 43, endpoint 429599801 + 31381059609 z. -/
def route446 : Chain :=
  ⟨⟨1083749199634, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083749199634 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 114977 (mod 8388608): B = 1085060968210 (mod 79164837199872), clock 43, endpoint 3871078085 + 282429536481 z. -/
def route447 : Chain :=
  ⟨⟨1085060968210, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085060968210 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 115265 (mod 8388608): B = 1087778877202 (mod 79164837199872), clock 43, endpoint 1293591512 + 94143178827 z. -/
def route448 : Chain :=
  ⟨⟨1087778877202, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1087778877202 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 116056 (mod 8388608): B = 1095243689746 (mod 79164837199872), clock 43, endpoint 3907406099 + 282429536481 z. -/
def route449 : Chain :=
  ⟨⟨1095243689746, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1095243689746 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 116401 (mod 8388608): B = 1098499518226 (mod 79164837199872), clock 43, endpoint 435446849 + 31381059609 z. -/
def route450 : Chain :=
  ⟨⟨1098499518226, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098499518226 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 116688 (mod 8388608): B = 1101207990034 (mod 79164837199872), clock 43, endpoint 11786053250 + 847288609443 z. -/
def route451 : Chain :=
  ⟨⟨1101207990034, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101207990034 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 116934 (mod 8388608): B = 1103529537298 (mod 79164837199872), clock 43, endpoint 1312322267 + 94143178827 z. -/
def route452 : Chain :=
  ⟨⟨1103529537298, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103529537298 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 117474 (mod 8388608): B = 1108625616658 (mod 79164837199872), clock 43, endpoint 3955147643 + 282429536481 z. -/
def route453 : Chain :=
  ⟨⟨1108625616658, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108625616658 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 117491 (mod 8388608): B = 1108786048786 (mod 79164837199872), clock 43, endpoint 1318573334 + 94143178827 z. -/
def route454 : Chain :=
  ⟨⟨1108786048786, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108786048786 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 117820 (mod 8388608): B = 1111890882322 (mod 79164837199872), clock 43, endpoint 3966796847 + 282429536481 z. -/
def route455 : Chain :=
  ⟨⟨1111890882322, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111890882322 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 117903 (mod 8388608): B = 1112674168594 (mod 79164837199872), clock 43, endpoint 441065702 + 31381059609 z. -/
def route456 : Chain :=
  ⟨⟨1112674168594, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1112674168594 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 118196 (mod 8388608): B = 1115439263506 (mod 79164837199872), clock 43, endpoint 11938368296 + 847288609443 z. -/
def route457 : Chain :=
  ⟨⟨1115439263506, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115439263506 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 118214 (mod 8388608): B = 1115609132818 (mod 79164837199872), clock 43, endpoint 3980062127 + 282429536481 z. -/
def route458 : Chain :=
  ⟨⟨1115609132818, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115609132818 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 118388 (mod 8388608): B = 1117251202834 (mod 79164837199872), clock 43, endpoint 3985920398 + 282429536481 z. -/
def route459 : Chain :=
  ⟨⟨1117251202834, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1117251202834 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 118419 (mod 8388608): B = 1117543755538 (mod 79164837199872), clock 43, endpoint 442996013 + 31381059609 z. -/
def route460 : Chain :=
  ⟨⟨1117543755538, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1117543755538 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 118423 (mod 8388608): B = 1117581504274 (mod 79164837199872), clock 43, endpoint 3987098786 + 282429536481 z. -/
def route461 : Chain :=
  ⟨⟨1117581504274, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1117581504274 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 118505 (mod 8388608): B = 1118355353362 (mod 79164837199872), clock 43, endpoint 1329953195 + 94143178827 z. -/
def route462 : Chain :=
  ⟨⟨1118355353362, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118355353362 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 118687 (mod 8388608): B = 1120072920850 (mod 79164837199872), clock 43, endpoint 1331995733 + 94143178827 z. -/
def route463 : Chain :=
  ⟨⟨1120072920850, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120072920850 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 119094 (mod 8388608): B = 1123913854738 (mod 79164837199872), clock 43, endpoint 1336563389 + 94143178827 z. -/
def route464 : Chain :=
  ⟨⟨1123913854738, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123913854738 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 119664 (mod 8388608): B = 1129293049618 (mod 79164837199872), clock 43, endpoint 36259929470 + 2541865828329 z. -/
def route465 : Chain :=
  ⟨⟨1129293049618, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129293049618 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 119684 (mod 8388608): B = 1129481793298 (mod 79164837199872), clock 43, endpoint 1343184806 + 94143178827 z. -/
def route466 : Chain :=
  ⟨⟨1129481793298, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129481793298 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 119979 (mod 8388608): B = 1132265762578 (mod 79164837199872), clock 43, endpoint 4039486544 + 282429536481 z. -/
def route467 : Chain :=
  ⟨⟨1132265762578, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132265762578 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 120083 (mod 8388608): B = 1133247229714 (mod 79164837199872), clock 43, endpoint 4042988039 + 282429536481 z. -/
def route468 : Chain :=
  ⟨⟨1133247229714, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1133247229714 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 120763 (mod 8388608): B = 1139664514834 (mod 79164837199872), clock 43, endpoint 1355294144 + 94143178827 z. -/
def route469 : Chain :=
  ⟨⟨1139664514834, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139664514834 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 120857 (mod 8388608): B = 1140551610130 (mod 79164837199872), clock 43, endpoint 452116361 + 31381059609 z. -/
def route470 : Chain :=
  ⟨⟨1140551610130, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140551610130 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 121092 (mod 8388608): B = 1142769348370 (mod 79164837199872), clock 43, endpoint 4076959277 + 282429536481 z. -/
def route471 : Chain :=
  ⟨⟨1142769348370, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1142769348370 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 121455 (mod 8388608): B = 1146195046162 (mod 79164837199872), clock 43, endpoint 454353428 + 31381059609 z. -/
def route472 : Chain :=
  ⟨⟨1146195046162, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146195046162 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 121719 (mod 8388608): B = 1148686462738 (mod 79164837199872), clock 43, endpoint 4098069254 + 282429536481 z. -/
def route473 : Chain :=
  ⟨⟨1148686462738, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148686462738 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 122078 (mod 8388608): B = 1152074411794 (mod 79164837199872), clock 43, endpoint 4110156146 + 282429536481 z. -/
def route474 : Chain :=
  ⟨⟨1152074411794, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152074411794 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 122353 (mod 8388608): B = 1154669637394 (mod 79164837199872), clock 43, endpoint 457712768 + 31381059609 z. -/
def route475 : Chain :=
  ⟨⟨1154669637394, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154669637394 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 122539 (mod 8388608): B = 1156424953618 (mod 79164837199872), clock 43, endpoint 1375225733 + 94143178827 z. -/
def route476 : Chain :=
  ⟨⟨1156424953618, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156424953618 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 122633 (mod 8388608): B = 1157312048914 (mod 79164837199872), clock 43, endpoint 458760224 + 31381059609 z. -/
def route477 : Chain :=
  ⟨⟨1157312048914, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157312048914 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 122683 (mod 8388608): B = 1157783908114 (mod 79164837199872), clock 43, endpoint 12391576265 + 847288609443 z. -/
def route478 : Chain :=
  ⟨⟨1157783908114, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157783908114 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 122877 (mod 8388608): B = 1159614721810 (mod 79164837199872), clock 43, endpoint 153224336 + 10460353203 z. -/
def route479 : Chain :=
  ⟨⟨1159614721810, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1159614721810 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 122879 (mod 8388608): B = 1159633596178 (mod 79164837199872), clock 43, endpoint 4137124394 + 282429536481 z. -/
def route480 : Chain :=
  ⟨⟨1159633596178, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1159633596178 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 123041 (mod 8388608): B = 1161162419986 (mod 79164837199872), clock 43, endpoint 37283207816 + 2541865828329 z. -/
def route481 : Chain :=
  ⟨⟨1161162419986, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161162419986 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 123540 (mod 8388608): B = 1165871574802 (mod 79164837199872), clock 43, endpoint 4159379090 + 282429536481 z. -/
def route482 : Chain :=
  ⟨⟨1165871574802, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165871574802 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 124091 (mod 8388608): B = 1171071463186 (mod 79164837199872), clock 43, endpoint 12533790845 + 847288609443 z. -/
def route483 : Chain :=
  ⟨⟨1171071463186, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171071463186 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 124400 (mod 8388608): B = 1173987553042 (mod 79164837199872), clock 43, endpoint 4188333764 + 282429536481 z. -/
def route484 : Chain :=
  ⟨⟨1173987553042, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1173987553042 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 124828 (mod 8388608): B = 1178026667794 (mod 79164837199872), clock 43, endpoint 4202743763 + 282429536481 z. -/
def route485 : Chain :=
  ⟨⟨1178026667794, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178026667794 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 124992 (mod 8388608): B = 1179574365970 (mod 79164837199872), clock 43, endpoint 4208265353 + 282429536481 z. -/
def route486 : Chain :=
  ⟨⟨1179574365970, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1179574365970 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 125776 (mod 8388608): B = 1186973118226 (mod 79164837199872), clock 43, endpoint 1411553747 + 94143178827 z. -/
def route487 : Chain :=
  ⟨⟨1186973118226, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1186973118226 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 125964 (mod 8388608): B = 1188747308818 (mod 79164837199872), clock 43, endpoint 12722972597 + 847288609443 z. -/
def route488 : Chain :=
  ⟨⟨1188747308818, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188747308818 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 126163 (mod 8388608): B = 1190625308434 (mod 79164837199872), clock 43, endpoint 1415896949 + 94143178827 z. -/
def route489 : Chain :=
  ⟨⟨1190625308434, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190625308434 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 126662 (mod 8388608): B = 1195334463250 (mod 79164837199872), clock 43, endpoint 4264491287 + 282429536481 z. -/
def route490 : Chain :=
  ⟨⟨1195334463250, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195334463250 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 126663 (mod 8388608): B = 1195343900434 (mod 79164837199872), clock 43, endpoint 4264524956 + 282429536481 z. -/
def route491 : Chain :=
  ⟨⟨1195343900434, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195343900434 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 127011 (mod 8388608): B = 1198628040466 (mod 79164837199872), clock 43, endpoint 12828724490 + 847288609443 z. -/
def route492 : Chain :=
  ⟨⟨1198628040466, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1198628040466 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 127054 (mod 8388608): B = 1199033839378 (mod 79164837199872), clock 43, endpoint 475298804 + 31381059609 z. -/
def route493 : Chain :=
  ⟨⟨1199033839378, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1199033839378 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 127219 (mod 8388608): B = 1200590974738 (mod 79164837199872), clock 43, endpoint 4283244488 + 282429536481 z. -/
def route494 : Chain :=
  ⟨⟨1200590974738, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200590974738 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 127337 (mod 8388608): B = 1201704562450 (mod 79164837199872), clock 43, endpoint 476357483 + 31381059609 z. -/
def route495 : Chain :=
  ⟨⟨1201704562450, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201704562450 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 128041 (mod 8388608): B = 1208348339986 (mod 79164837199872), clock 43, endpoint 1436973257 + 94143178827 z. -/
def route496 : Chain :=
  ⟨⟨1208348339986, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208348339986 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 129889 (mod 8388608): B = 1225788256018 (mod 79164837199872), clock 43, endpoint 13119415940 + 847288609443 z. -/
def route497 : Chain :=
  ⟨⟨1225788256018, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225788256018 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 130590 (mod 8388608): B = 1232403722002 (mod 79164837199872), clock 43, endpoint 13190220215 + 847288609443 z. -/
def route498 : Chain :=
  ⟨⟨1232403722002, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1232403722002 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 130985 (mod 8388608): B = 1236131409682 (mod 79164837199872), clock 43, endpoint 4410039026 + 282429536481 z. -/
def route499 : Chain :=
  ⟨⟨1236131409682, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1236131409682 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 131224 (mod 8388608): B = 1238386896658 (mod 79164837199872), clock 43, endpoint 4418085728 + 282429536481 z. -/
def route500 : Chain :=
  ⟨⟨1238386896658, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1238386896658 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 132232 (mod 8388608): B = 1247899578130 (mod 79164837199872), clock 43, endpoint 4452023297 + 282429536481 z. -/
def route501 : Chain :=
  ⟨⟨1247899578130, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247899578130 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 132253 (mod 8388608): B = 1248097758994 (mod 79164837199872), clock 43, endpoint 164915939 + 10460353203 z. -/
def route502 : Chain :=
  ⟨⟨1248097758994, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248097758994 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 132406 (mod 8388608): B = 1249541648146 (mod 79164837199872), clock 43, endpoint 4457881568 + 282429536481 z. -/
def route503 : Chain :=
  ⟨⟨1249541648146, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249541648146 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 132530 (mod 8388608): B = 1250711858962 (mod 79164837199872), clock 43, endpoint 1487352143 + 94143178827 z. -/
def route504 : Chain :=
  ⟨⟨1250711858962, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1250711858962 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 132914 (mod 8388608): B = 1254335737618 (mod 79164837199872), clock 43, endpoint 1491661676 + 94143178827 z. -/
def route505 : Chain :=
  ⟨⟨1254335737618, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254335737618 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 134050 (mod 8388608): B = 1265056378642 (mod 79164837199872), clock 43, endpoint 501470237 + 31381059609 z. -/
def route506 : Chain :=
  ⟨⟨1265056378642, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265056378642 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 134098 (mod 8388608): B = 1265509363474 (mod 79164837199872), clock 43, endpoint 1504949402 + 94143178827 z. -/
def route507 : Chain :=
  ⟨⟨1265509363474, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265509363474 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 134436 (mod 8388608): B = 1268699131666 (mod 79164837199872), clock 43, endpoint 4526228063 + 282429536481 z. -/
def route508 : Chain :=
  ⟨⟨1268699131666, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1268699131666 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 134471 (mod 8388608): B = 1269029433106 (mod 79164837199872), clock 43, endpoint 4527406451 + 282429536481 z. -/
def route509 : Chain :=
  ⟨⟨1269029433106, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1269029433106 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 134596 (mod 8388608): B = 1270209081106 (mod 79164837199872), clock 43, endpoint 13594844936 + 847288609443 z. -/
def route510 : Chain :=
  ⟨⟨1270209081106, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1270209081106 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 134827 (mod 8388608): B = 1272389070610 (mod 79164837199872), clock 43, endpoint 1513130780 + 94143178827 z. -/
def route511 : Chain :=
  ⟨⟨1272389070610, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1272389070610 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 134941 (mod 8388608): B = 1273464909586 (mod 79164837199872), clock 43, endpoint 13629691550 + 847288609443 z. -/
def route512 : Chain :=
  ⟨⟨1273464909586, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1273464909586 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 134982 (mod 8388608): B = 1273851834130 (mod 79164837199872), clock 43, endpoint 4544610914 + 282429536481 z. -/
def route513 : Chain :=
  ⟨⟨1273851834130, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1273851834130 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 135901 (mod 8388608): B = 1282524606226 (mod 79164837199872), clock 43, endpoint 169464890 + 10460353203 z. -/
def route514 : Chain :=
  ⟨⟨1282524606226, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282524606226 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 136189 (mod 8388608): B = 1285242515218 (mod 79164837199872), clock 43, endpoint 1528416155 + 94143178827 z. -/
def route515 : Chain :=
  ⟨⟨1285242515218, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1285242515218 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 136304 (mod 8388608): B = 1286327791378 (mod 79164837199872), clock 43, endpoint 41302082756 + 2541865828329 z. -/
def route516 : Chain :=
  ⟨⟨1286327791378, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1286327791378 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 136571 (mod 8388608): B = 1288847519506 (mod 79164837199872), clock 43, endpoint 1532703242 + 94143178827 z. -/
def route517 : Chain :=
  ⟨⟨1288847519506, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288847519506 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 136723 (mod 8388608): B = 1290281971474 (mod 79164837199872), clock 43, endpoint 4603227293 + 282429536481 z. -/
def route518 : Chain :=
  ⟨⟨1290281971474, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1290281971474 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 137053 (mod 8388608): B = 1293396242194 (mod 79164837199872), clock 43, endpoint 13843013420 + 847288609443 z. -/
def route519 : Chain :=
  ⟨⟨1293396242194, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293396242194 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 137175 (mod 8388608): B = 1294547578642 (mod 79164837199872), clock 43, endpoint 4618445330 + 282429536481 z. -/
def route520 : Chain :=
  ⟨⟨1294547578642, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294547578642 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 137192 (mod 8388608): B = 1294708010770 (mod 79164837199872), clock 43, endpoint 13857053069 + 847288609443 z. -/
def route521 : Chain :=
  ⟨⟨1294708010770, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294708010770 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 137263 (mod 8388608): B = 1295378050834 (mod 79164837199872), clock 43, endpoint 57054422 + 3486784401 z. -/
def route522 : Chain :=
  ⟨⟨1295378050834, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1295378050834 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 137558 (mod 8388608): B = 1298162020114 (mod 79164837199872), clock 43, endpoint 4631340260 + 282429536481 z. -/
def route523 : Chain :=
  ⟨⟨1298162020114, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1298162020114 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 137567 (mod 8388608): B = 1298246954770 (mod 79164837199872), clock 43, endpoint 514627031 + 31381059609 z. -/
def route524 : Chain :=
  ⟨⟨1298246954770, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1298246954770 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 137706 (mod 8388608): B = 1299558723346 (mod 79164837199872), clock 43, endpoint 171715673 + 10460353203 z. -/
def route525 : Chain :=
  ⟨⟨1299558723346, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1299558723346 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 138167 (mod 8388608): B = 1303909265170 (mod 79164837199872), clock 43, endpoint 13955532626 + 847288609443 z. -/
def route526 : Chain :=
  ⟨⟨1303909265170, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303909265170 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 138231 (mod 8388608): B = 1304513244946 (mod 79164837199872), clock 43, endpoint 4653998975 + 282429536481 z. -/
def route527 : Chain :=
  ⟨⟨1304513244946, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1304513244946 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 138541 (mod 8388608): B = 1307438771986 (mod 79164837199872), clock 43, endpoint 518270681 + 31381059609 z. -/
def route528 : Chain :=
  ⟨⟨1307438771986, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1307438771986 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 138656 (mod 8388608): B = 1308524048146 (mod 79164837199872), clock 43, endpoint 1556102657 + 94143178827 z. -/
def route529 : Chain :=
  ⟨⟨1308524048146, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1308524048146 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 138719 (mod 8388608): B = 1309118590738 (mod 79164837199872), clock 43, endpoint 518936564 + 31381059609 z. -/
def route530 : Chain :=
  ⟨⟨1309118590738, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309118590738 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 138727 (mod 8388608): B = 1309194088210 (mod 79164837199872), clock 43, endpoint 172988831 + 10460353203 z. -/
def route531 : Chain :=
  ⟨⟨1309194088210, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309194088210 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 138892 (mod 8388608): B = 1310751223570 (mod 79164837199872), clock 43, endpoint 4676253671 + 282429536481 z. -/
def route532 : Chain :=
  ⟨⟨1310751223570, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1310751223570 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 139178 (mod 8388608): B = 1313450258194 (mod 79164837199872), clock 43, endpoint 14057648354 + 847288609443 z. -/
def route533 : Chain :=
  ⟨⟨1313450258194, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1313450258194 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 139426 (mod 8388608): B = 1315790679826 (mod 79164837199872), clock 43, endpoint 1564744169 + 94143178827 z. -/
def route534 : Chain :=
  ⟨⟨1315790679826, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1315790679826 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 139631 (mod 8388608): B = 1317725302546 (mod 79164837199872), clock 43, endpoint 58038698 + 3486784401 z. -/
def route535 : Chain :=
  ⟨⟨1317725302546, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1317725302546 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 139693 (mod 8388608): B = 1318310407954 (mod 79164837199872), clock 43, endpoint 522580214 + 31381059609 z. -/
def route536 : Chain :=
  ⟨⟨1318310407954, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318310407954 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 139995 (mod 8388608): B = 1321160437522 (mod 79164837199872), clock 43, endpoint 4713389723 + 282429536481 z. -/
def route537 : Chain :=
  ⟨⟨1321160437522, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321160437522 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 140122 (mod 8388608): B = 1322358959890 (mod 79164837199872), clock 43, endpoint 4717665587 + 282429536481 z. -/
def route538 : Chain :=
  ⟨⟨1322358959890, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322358959890 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 140180 (mod 8388608): B = 1322906316562 (mod 79164837199872), clock 43, endpoint 4719618344 + 282429536481 z. -/
def route539 : Chain :=
  ⟨⟨1322906316562, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322906316562 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 140610 (mod 8388608): B = 1326964305682 (mod 79164837199872), clock 43, endpoint 1578031895 + 94143178827 z. -/
def route540 : Chain :=
  ⟨⟨1326964305682, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326964305682 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 141062 (mod 8388608): B = 1331229912850 (mod 79164837199872), clock 43, endpoint 4749313718 + 282429536481 z. -/
def route541 : Chain :=
  ⟨⟨1331229912850, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1331229912850 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 141474 (mod 8388608): B = 1335118032658 (mod 79164837199872), clock 43, endpoint 14289555080 + 847288609443 z. -/
def route542 : Chain :=
  ⟨⟨1335118032658, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1335118032658 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 141501 (mod 8388608): B = 1335372836626 (mod 79164837199872), clock 43, endpoint 529343786 + 31381059609 z. -/
def route543 : Chain :=
  ⟨⟨1335372836626, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1335372836626 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 141648 (mod 8388608): B = 1336760102674 (mod 79164837199872), clock 43, endpoint 14307129893 + 847288609443 z. -/
def route544 : Chain :=
  ⟨⟨1336760102674, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1336760102674 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 141689 (mod 8388608): B = 1337147027218 (mod 79164837199872), clock 43, endpoint 1590141233 + 94143178827 z. -/
def route545 : Chain :=
  ⟨⟨1337147027218, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1337147027218 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 141905 (mod 8388608): B = 1339185458962 (mod 79164837199872), clock 43, endpoint 1592565344 + 94143178827 z. -/
def route546 : Chain :=
  ⟨⟨1339185458962, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339185458962 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 142173 (mod 8388608): B = 1341714624274 (mod 79164837199872), clock 43, endpoint 1595573039 + 94143178827 z. -/
def route547 : Chain :=
  ⟨⟨1341714624274, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341714624274 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 142243 (mod 8388608): B = 1342375227154 (mod 79164837199872), clock 43, endpoint 1596358631 + 94143178827 z. -/
def route548 : Chain :=
  ⟨⟨1342375227154, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1342375227154 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 142396 (mod 8388608): B = 1343819116306 (mod 79164837199872), clock 43, endpoint 43148044163 + 2541865828329 z. -/
def route549 : Chain :=
  ⟨⟨1343819116306, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343819116306 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 142756 (mod 8388608): B = 1347216502546 (mod 79164837199872), clock 43, endpoint 4806347690 + 282429536481 z. -/
def route550 : Chain :=
  ⟨⟨1347216502546, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347216502546 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 142780 (mod 8388608): B = 1347442994962 (mod 79164837199872), clock 43, endpoint 4807155728 + 282429536481 z. -/
def route551 : Chain :=
  ⟨⟨1347442994962, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347442994962 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 142781 (mod 8388608): B = 1347452432146 (mod 79164837199872), clock 43, endpoint 4807189397 + 282429536481 z. -/
def route552 : Chain :=
  ⟨⟨1347452432146, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347452432146 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 142814 (mod 8388608): B = 1347763859218 (mod 79164837199872), clock 43, endpoint 4808300447 + 282429536481 z. -/
def route553 : Chain :=
  ⟨⟨1347763859218, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347763859218 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 142907 (mod 8388608): B = 1348641517330 (mod 79164837199872), clock 43, endpoint 4811431592 + 282429536481 z. -/
def route554 : Chain :=
  ⟨⟨1348641517330, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348641517330 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 143152 (mod 8388608): B = 1350953627410 (mod 79164837199872), clock 43, endpoint 14459040920 + 847288609443 z. -/
def route555 : Chain :=
  ⟨⟨1350953627410, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1350953627410 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 143465 (mod 8388608): B = 1353907466002 (mod 79164837199872), clock 43, endpoint 1610072822 + 94143178827 z. -/
def route556 : Chain :=
  ⟨⟨1353907466002, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1353907466002 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 143554 (mod 8388608): B = 1354747375378 (mod 79164837199872), clock 43, endpoint 537023882 + 31381059609 z. -/
def route557 : Chain :=
  ⟨⟨1354747375378, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1354747375378 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 143683 (mod 8388608): B = 1355964772114 (mod 79164837199872), clock 43, endpoint 14512674401 + 847288609443 z. -/
def route558 : Chain :=
  ⟨⟨1355964772114, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1355964772114 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 143704 (mod 8388608): B = 1356162952978 (mod 79164837199872), clock 43, endpoint 1612755056 + 94143178827 z. -/
def route559 : Chain :=
  ⟨⟨1356162952978, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356162952978 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 143894 (mod 8388608): B = 1357956017938 (mod 79164837199872), clock 43, endpoint 4844662130 + 282429536481 z. -/
def route560 : Chain :=
  ⟨⟨1357956017938, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357956017938 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 144003 (mod 8388608): B = 1358984670994 (mod 79164837199872), clock 43, endpoint 14544995897 + 847288609443 z. -/
def route561 : Chain :=
  ⟨⟨1358984670994, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358984670994 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 144146 (mod 8388608): B = 1360334188306 (mod 79164837199872), clock 43, endpoint 539238503 + 31381059609 z. -/
def route562 : Chain :=
  ⟨⟨1360334188306, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360334188306 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 144398 (mod 8388608): B = 1362712358674 (mod 79164837199872), clock 43, endpoint 14584892744 + 847288609443 z. -/
def route563 : Chain :=
  ⟨⟨1362712358674, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362712358674 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 144423 (mod 8388608): B = 1362948288274 (mod 79164837199872), clock 43, endpoint 540274736 + 31381059609 z. -/
def route564 : Chain :=
  ⟨⟨1362948288274, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362948288274 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 144462 (mod 8388608): B = 1363316338450 (mod 79164837199872), clock 43, endpoint 4863785681 + 282429536481 z. -/
def route565 : Chain :=
  ⟨⟨1363316338450, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1363316338450 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 144671 (mod 8388608): B = 1365288709906 (mod 79164837199872), clock 43, endpoint 60133610 + 3486784401 z. -/
def route566 : Chain :=
  ⟨⟨1365288709906, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1365288709906 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 144788 (mod 8388608): B = 1366392860434 (mod 79164837199872), clock 43, endpoint 14624284565 + 847288609443 z. -/
def route567 : Chain :=
  ⟨⟨1366392860434, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366392860434 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 145451 (mod 8388608): B = 1372649713426 (mod 79164837199872), clock 43, endpoint 1632361187 + 94143178827 z. -/
def route568 : Chain :=
  ⟨⟨1372649713426, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1372649713426 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 145725 (mod 8388608): B = 1375235501842 (mod 79164837199872), clock 43, endpoint 1635436217 + 94143178827 z. -/
def route569 : Chain :=
  ⟨⟨1375235501842, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375235501842 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 145750 (mod 8388608): B = 1375471431442 (mod 79164837199872), clock 43, endpoint 4907150354 + 282429536481 z. -/
def route570 : Chain :=
  ⟨⟨1375471431442, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375471431442 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 145843 (mod 8388608): B = 1376349089554 (mod 79164837199872), clock 43, endpoint 4910281499 + 282429536481 z. -/
def route571 : Chain :=
  ⟨⟨1376349089554, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1376349089554 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 145875 (mod 8388608): B = 1376651079442 (mod 79164837199872), clock 43, endpoint 14734076645 + 847288609443 z. -/
def route572 : Chain :=
  ⟨⟨1376651079442, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1376651079442 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 145890 (mod 8388608): B = 1376792637202 (mod 79164837199872), clock 43, endpoint 545762657 + 31381059609 z. -/
def route573 : Chain :=
  ⟨⟨1376792637202, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1376792637202 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 146179 (mod 8388608): B = 1379519983378 (mod 79164837199872), clock 43, endpoint 4921594022 + 282429536481 z. -/
def route574 : Chain :=
  ⟨⟨1379519983378, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1379519983378 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 146199 (mod 8388608): B = 1379708727058 (mod 79164837199872), clock 43, endpoint 546918599 + 31381059609 z. -/
def route575 : Chain :=
  ⟨⟨1379708727058, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1379708727058 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 146454 (mod 8388608): B = 1382115208978 (mod 79164837199872), clock 43, endpoint 1643617595 + 94143178827 z. -/
def route576 : Chain :=
  ⟨⟨1382115208978, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382115208978 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 146578 (mod 8388608): B = 1383285419794 (mod 79164837199872), clock 43, endpoint 4935027647 + 282429536481 z. -/
def route577 : Chain :=
  ⟨⟨1383285419794, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1383285419794 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 146749 (mod 8388608): B = 1384899178258 (mod 79164837199872), clock 43, endpoint 4940784911 + 282429536481 z. -/
def route578 : Chain :=
  ⟨⟨1384899178258, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384899178258 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 146864 (mod 8388608): B = 1385984454418 (mod 79164837199872), clock 43, endpoint 4944656756 + 282429536481 z. -/
def route579 : Chain :=
  ⟨⟨1385984454418, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385984454418 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 146909 (mod 8388608): B = 1386409127698 (mod 79164837199872), clock 43, endpoint 1648723943 + 94143178827 z. -/
def route580 : Chain :=
  ⟨⟨1386409127698, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1386409127698 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 147148 (mod 8388608): B = 1388664614674 (mod 79164837199872), clock 43, endpoint 14862655595 + 847288609443 z. -/
def route581 : Chain :=
  ⟨⟨1388664614674, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1388664614674 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 147287 (mod 8388608): B = 1389976383250 (mod 79164837199872), clock 43, endpoint 14876695244 + 847288609443 z. -/
def route582 : Chain :=
  ⟨⟨1389976383250, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1389976383250 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 147328 (mod 8388608): B = 1390363307794 (mod 79164837199872), clock 43, endpoint 4960278812 + 282429536481 z. -/
def route583 : Chain :=
  ⟨⟨1390363307794, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1390363307794 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 147584 (mod 8388608): B = 1392779226898 (mod 79164837199872), clock 43, endpoint 4968897878 + 282429536481 z. -/
def route584 : Chain :=
  ⟨⟨1392779226898, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392779226898 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 147778 (mod 8388608): B = 1394610040594 (mod 79164837199872), clock 43, endpoint 1658476505 + 94143178827 z. -/
def route585 : Chain :=
  ⟨⟨1394610040594, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394610040594 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 147908 (mod 8388608): B = 1395836874514 (mod 79164837199872), clock 43, endpoint 4979806382 + 282429536481 z. -/
def route586 : Chain :=
  ⟨⟨1395836874514, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1395836874514 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 147981 (mod 8388608): B = 1396525788946 (mod 79164837199872), clock 43, endpoint 553584908 + 31381059609 z. -/
def route587 : Chain :=
  ⟨⟨1396525788946, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1396525788946 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 148211 (mod 8388608): B = 1398696341266 (mod 79164837199872), clock 43, endpoint 4990007855 + 282429536481 z. -/
def route588 : Chain :=
  ⟨⟨1398696341266, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1398696341266 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 148573 (mod 8388608): B = 1402112601874 (mod 79164837199872), clock 43, endpoint 555799529 + 31381059609 z. -/
def route589 : Chain :=
  ⟨⟨1402112601874, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1402112601874 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 148777 (mod 8388608): B = 1404037787410 (mod 79164837199872), clock 43, endpoint 556562675 + 31381059609 z. -/
def route590 : Chain :=
  ⟨⟨1404037787410, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404037787410 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 148883 (mod 8388608): B = 1405038128914 (mod 79164837199872), clock 43, endpoint 5012632901 + 282429536481 z. -/
def route591 : Chain :=
  ⟨⟨1405038128914, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1405038128914 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 149469 (mod 8388608): B = 1410568318738 (mod 79164837199872), clock 43, endpoint 15097087442 + 847288609443 z. -/
def route592 : Chain :=
  ⟨⟨1410568318738, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410568318738 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 150318 (mod 8388608): B = 1418580487954 (mod 79164837199872), clock 43, endpoint 1686982268 + 94143178827 z. -/
def route593 : Chain :=
  ⟨⟨1418580487954, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418580487954 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 150519 (mod 8388608): B = 1420477361938 (mod 79164837199872), clock 43, endpoint 5067714116 + 282429536481 z. -/
def route594 : Chain :=
  ⟨⟨1420477361938, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1420477361938 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 150803 (mod 8388608): B = 1423157522194 (mod 79164837199872), clock 43, endpoint 15231827675 + 847288609443 z. -/
def route595 : Chain :=
  ⟨⟨1423157522194, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1423157522194 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 151218 (mod 8388608): B = 1427073953554 (mod 79164837199872), clock 43, endpoint 565694246 + 31381059609 z. -/
def route596 : Chain :=
  ⟨⟨1427073953554, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1427073953554 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 151330 (mod 8388608): B = 1428130918162 (mod 79164837199872), clock 43, endpoint 1698339683 + 94143178827 z. -/
def route597 : Chain :=
  ⟨⟨1428130918162, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428130918162 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 151934 (mod 8388608): B = 1433830977298 (mod 79164837199872), clock 43, endpoint 46038191879 + 2541865828329 z. -/
def route598 : Chain :=
  ⟨⟨1433830977298, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1433830977298 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 152153 (mod 8388608): B = 1435897720594 (mod 79164837199872), clock 43, endpoint 189730667 + 10460353203 z. -/
def route599 : Chain :=
  ⟨⟨1435897720594, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435897720594 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 152195 (mod 8388608): B = 1436294082322 (mod 79164837199872), clock 43, endpoint 138351835613 + 7625597484987 z. -/
def route600 : Chain :=
  ⟨⟨1436294082322, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1436294082322 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 152996 (mod 8388608): B = 1443853266706 (mod 79164837199872), clock 43, endpoint 15453330923 + 847288609443 z. -/
def route601 : Chain :=
  ⟨⟨1443853266706, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1443853266706 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 153304 (mod 8388608): B = 1446759919378 (mod 79164837199872), clock 43, endpoint 5161480121 + 282429536481 z. -/
def route602 : Chain :=
  ⟨⟨1446759919378, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1446759919378 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 153386 (mod 8388608): B = 1447533768466 (mod 79164837199872), clock 43, endpoint 1721413640 + 94143178827 z. -/
def route603 : Chain :=
  ⟨⟨1447533768466, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447533768466 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 154078 (mod 8388608): B = 1454064299794 (mod 79164837199872), clock 43, endpoint 1729179776 + 94143178827 z. -/
def route604 : Chain :=
  ⟨⟨1454064299794, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1454064299794 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 154145 (mod 8388608): B = 1454696591122 (mod 79164837199872), clock 43, endpoint 15569385293 + 847288609443 z. -/
def route605 : Chain :=
  ⟨⟨1454696591122, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1454696591122 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 154372 (mod 8388608): B = 1456838831890 (mod 79164837199872), clock 43, endpoint 5197437785 + 282429536481 z. -/
def route606 : Chain :=
  ⟨⟨1456838831890, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1456838831890 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 154407 (mod 8388608): B = 1457169133330 (mod 79164837199872), clock 43, endpoint 5198616173 + 282429536481 z. -/
def route607 : Chain :=
  ⟨⟨1457169133330, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1457169133330 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 154516 (mod 8388608): B = 1458197786386 (mod 79164837199872), clock 43, endpoint 15606858026 + 847288609443 z. -/
def route608 : Chain :=
  ⟨⟨1458197786386, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458197786386 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 155268 (mod 8388608): B = 1465294548754 (mod 79164837199872), clock 43, endpoint 47048440619 + 2541865828329 z. -/
def route609 : Chain :=
  ⟨⟨1465294548754, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465294548754 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 155358 (mod 8388608): B = 1466143895314 (mod 79164837199872), clock 43, endpoint 5230634654 + 282429536481 z. -/
def route610 : Chain :=
  ⟨⟨1466143895314, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466143895314 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 155435 (mod 8388608): B = 1466870558482 (mod 79164837199872), clock 43, endpoint 1744409036 + 94143178827 z. -/
def route611 : Chain :=
  ⟨⟨1466870558482, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466870558482 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 155646 (mod 8388608): B = 1468861804306 (mod 79164837199872), clock 43, endpoint 1746777035 + 94143178827 z. -/
def route612 : Chain :=
  ⟨⟨1468861804306, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468861804306 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 156263 (mod 8388608): B = 1474684546834 (mod 79164837199872), clock 43, endpoint 584567156 + 31381059609 z. -/
def route613 : Chain :=
  ⟨⟨1474684546834, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474684546834 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 157263 (mod 8388608): B = 1484121730834 (mod 79164837199872), clock 43, endpoint 5294772623 + 282429536481 z. -/
def route614 : Chain :=
  ⟨⟨1484121730834, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484121730834 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 157409 (mod 8388608): B = 1485499559698 (mod 79164837199872), clock 43, endpoint 588854243 + 31381059609 z. -/
def route615 : Chain :=
  ⟨⟨1485499559698, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1485499559698 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 157490 (mod 8388608): B = 1486263971602 (mod 79164837199872), clock 43, endpoint 1767471770 + 94143178827 z. -/
def route616 : Chain :=
  ⟨⟨1486263971602, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1486263971602 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 157907 (mod 8388608): B = 1490199277330 (mod 79164837199872), clock 43, endpoint 1772151653 + 94143178827 z. -/
def route617 : Chain :=
  ⟨⟨1490199277330, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490199277330 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 157934 (mod 8388608): B = 1490454081298 (mod 79164837199872), clock 43, endpoint 5317364000 + 282429536481 z. -/
def route618 : Chain :=
  ⟨⟨1490454081298, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490454081298 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 158318 (mod 8388608): B = 1494077959954 (mod 79164837199872), clock 43, endpoint 15990877793 + 847288609443 z. -/
def route619 : Chain :=
  ⟨⟨1494077959954, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494077959954 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 159056 (mod 8388608): B = 1501042601746 (mod 79164837199872), clock 43, endpoint 1785046583 + 94143178827 z. -/
def route620 : Chain :=
  ⟨⟨1501042601746, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501042601746 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 159088 (mod 8388608): B = 1501344591634 (mod 79164837199872), clock 43, endpoint 16068651392 + 847288609443 z. -/
def route621 : Chain :=
  ⟨⟨1501344591634, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501344591634 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 159123 (mod 8388608): B = 1501674893074 (mod 79164837199872), clock 43, endpoint 16072186556 + 847288609443 z. -/
def route622 : Chain :=
  ⟨⟨1501674893074, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501674893074 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 159211 (mod 8388608): B = 1502505365266 (mod 79164837199872), clock 43, endpoint 48243224909 + 2541865828329 z. -/
def route623 : Chain :=
  ⟨⟨1502505365266, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1502505365266 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 159440 (mod 8388608): B = 1504666480402 (mod 79164837199872), clock 43, endpoint 1789356116 + 94143178827 z. -/
def route624 : Chain :=
  ⟨⟨1504666480402, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504666480402 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 159475 (mod 8388608): B = 1504996781842 (mod 79164837199872), clock 43, endpoint 1789748912 + 94143178827 z. -/
def route625 : Chain :=
  ⟨⟨1504996781842, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504996781842 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 159703 (mod 8388608): B = 1507148459794 (mod 79164837199872), clock 43, endpoint 16130769266 + 847288609443 z. -/
def route626 : Chain :=
  ⟨⟨1507148459794, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1507148459794 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 159841 (mod 8388608): B = 1508450791186 (mod 79164837199872), clock 43, endpoint 5381569307 + 282429536481 z. -/
def route627 : Chain :=
  ⟨⟨1508450791186, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1508450791186 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 160054 (mod 8388608): B = 1510460911378 (mod 79164837199872), clock 43, endpoint 598748960 + 31381059609 z. -/
def route628 : Chain :=
  ⟨⟨1510460911378, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1510460911378 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 160162 (mod 8388608): B = 1511480127250 (mod 79164837199872), clock 43, endpoint 5392376804 + 282429536481 z. -/
def route629 : Chain :=
  ⟨⟨1511480127250, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1511480127250 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 160274 (mod 8388608): B = 1512537091858 (mod 79164837199872), clock 43, endpoint 1798715882 + 94143178827 z. -/
def route630 : Chain :=
  ⟨⟨1512537091858, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1512537091858 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 160499 (mod 8388608): B = 1514660458258 (mod 79164837199872), clock 43, endpoint 5403722996 + 282429536481 z. -/
def route631 : Chain :=
  ⟨⟨1514660458258, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514660458258 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 160622 (mod 8388608): B = 1515821231890 (mod 79164837199872), clock 43, endpoint 1802621396 + 94143178827 z. -/
def route632 : Chain :=
  ⟨⟨1515821231890, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515821231890 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 160956 (mod 8388608): B = 1518973251346 (mod 79164837199872), clock 43, endpoint 16257328121 + 847288609443 z. -/
def route633 : Chain :=
  ⟨⟨1518973251346, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518973251346 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 161595 (mod 8388608): B = 1525003611922 (mod 79164837199872), clock 43, endpoint 16321870109 + 847288609443 z. -/
def route634 : Chain :=
  ⟨⟨1525003611922, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525003611922 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 161632 (mod 8388608): B = 1525352787730 (mod 79164837199872), clock 43, endpoint 1813956365 + 94143178827 z. -/
def route635 : Chain :=
  ⟨⟨1525352787730, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525352787730 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 162465 (mod 8388608): B = 1533213962002 (mod 79164837199872), clock 43, endpoint 16409744174 + 847288609443 z. -/
def route636 : Chain :=
  ⟨⟨1533213962002, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1533213962002 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 163307 (mod 8388608): B = 1541160070930 (mod 79164837199872), clock 43, endpoint 1832754458 + 94143178827 z. -/
def route637 : Chain :=
  ⟨⟨1541160070930, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541160070930 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 163355 (mod 8388608): B = 1541613055762 (mod 79164837199872), clock 43, endpoint 5499879446 + 282429536481 z. -/
def route638 : Chain :=
  ⟨⟨1541613055762, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541613055762 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 163918 (mod 8388608): B = 1546926190354 (mod 79164837199872), clock 43, endpoint 613203851 + 31381059609 z. -/
def route639 : Chain :=
  ⟨⟨1546926190354, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1546926190354 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 163950 (mod 8388608): B = 1547228180242 (mod 79164837199872), clock 43, endpoint 16559736113 + 847288609443 z. -/
def route640 : Chain :=
  ⟨⟨1547228180242, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1547228180242 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 164370 (mod 8388608): B = 1551191797522 (mod 79164837199872), clock 43, endpoint 614894744 + 31381059609 z. -/
def route641 : Chain :=
  ⟨⟨1551191797522, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551191797522 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 164374 (mod 8388608): B = 1551229546258 (mod 79164837199872), clock 43, endpoint 5534187365 + 282429536481 z. -/
def route642 : Chain :=
  ⟨⟨1551229546258, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551229546258 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 165001 (mod 8388608): B = 1557146660626 (mod 79164837199872), clock 43, endpoint 5555297342 + 282429536481 z. -/
def route643 : Chain :=
  ⟨⟨1557146660626, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1557146660626 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 165194 (mod 8388608): B = 1558968037138 (mod 79164837199872), clock 43, endpoint 1853931770 + 94143178827 z. -/
def route644 : Chain :=
  ⟨⟨1558968037138, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1558968037138 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 165245 (mod 8388608): B = 1559449333522 (mod 79164837199872), clock 43, endpoint 618168044 + 31381059609 z. -/
def route645 : Chain :=
  ⟨⟨1559449333522, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1559449333522 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 166486 (mod 8388608): B = 1571160878866 (mod 79164837199872), clock 43, endpoint 5605294655 + 282429536481 z. -/
def route646 : Chain :=
  ⟨⟨1571160878866, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1571160878866 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 167238 (mod 8388608): B = 1578257641234 (mod 79164837199872), clock 43, endpoint 1876871054 + 94143178827 z. -/
def route647 : Chain :=
  ⟨⟨1578257641234, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1578257641234 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 167408 (mod 8388608): B = 1579861962514 (mod 79164837199872), clock 43, endpoint 16909010273 + 847288609443 z. -/
def route648 : Chain :=
  ⟨⟨1579861962514, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1579861962514 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 167645 (mod 8388608): B = 1582098575122 (mod 79164837199872), clock 43, endpoint 627146237 + 31381059609 z. -/
def route649 : Chain :=
  ⟨⟨1582098575122, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1582098575122 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 167988 (mod 8388608): B = 1585335529234 (mod 79164837199872), clock 43, endpoint 16967592983 + 847288609443 z. -/
def route650 : Chain :=
  ⟨⟨1585335529234, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585335529234 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 168252 (mod 8388608): B = 1587826945810 (mod 79164837199872), clock 43, endpoint 16994258216 + 847288609443 z. -/
def route651 : Chain :=
  ⟨⟨1587826945810, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1587826945810 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 168425 (mod 8388608): B = 1589459578642 (mod 79164837199872), clock 43, endpoint 1890192449 + 94143178827 z. -/
def route652 : Chain :=
  ⟨⟨1589459578642, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1589459578642 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 168653 (mod 8388608): B = 1591611256594 (mod 79164837199872), clock 43, endpoint 210305693 + 10460353203 z. -/
def route653 : Chain :=
  ⟨⟨1591611256594, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1591611256594 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 169055 (mod 8388608): B = 1595405004562 (mod 79164837199872), clock 43, endpoint 1897262777 + 94143178827 z. -/
def route654 : Chain :=
  ⟨⟨1595405004562, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1595405004562 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 169352 (mod 8388608): B = 1598207848210 (mod 79164837199872), clock 43, endpoint 5701787786 + 282429536481 z. -/
def route655 : Chain :=
  ⟨⟨1598207848210, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1598207848210 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 169501 (mod 8388608): B = 1599613988626 (mod 79164837199872), clock 43, endpoint 1902268118 + 94143178827 z. -/
def route656 : Chain :=
  ⟨⟨1599613988626, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1599613988626 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 170258 (mod 8388608): B = 1606757936914 (mod 79164837199872), clock 43, endpoint 636921245 + 31381059609 z. -/
def route657 : Chain :=
  ⟨⟨1606757936914, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1606757936914 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 170685 (mod 8388608): B = 1610787614482 (mod 79164837199872), clock 43, endpoint 1915555844 + 94143178827 z. -/
def route658 : Chain :=
  ⟨⟨1610787614482, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1610787614482 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 170750 (mod 8388608): B = 1611401031442 (mod 79164837199872), clock 43, endpoint 17246567891 + 847288609443 z. -/
def route659 : Chain :=
  ⟨⟨1611401031442, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611401031442 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 170768 (mod 8388608): B = 1611570900754 (mod 79164837199872), clock 43, endpoint 5749461992 + 282429536481 z. -/
def route660 : Chain :=
  ⟨⟨1611570900754, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611570900754 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 170814 (mod 8388608): B = 1612005011218 (mod 79164837199872), clock 43, endpoint 5751010730 + 282429536481 z. -/
def route661 : Chain :=
  ⟨⟨1612005011218, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612005011218 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 171298 (mod 8388608): B = 1616572608274 (mod 79164837199872), clock 43, endpoint 213603932 + 10460353203 z. -/
def route662 : Chain :=
  ⟨⟨1616572608274, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1616572608274 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 171440 (mod 8388608): B = 1617912688402 (mod 79164837199872), clock 43, endpoint 51948783344 + 2541865828329 z. -/
def route663 : Chain :=
  ⟨⟨1617912688402, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1617912688402 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 171570 (mod 8388608): B = 1619139522322 (mod 79164837199872), clock 43, endpoint 5776463909 + 282429536481 z. -/
def route664 : Chain :=
  ⟨⟨1619139522322, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619139522322 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 171823 (mod 8388608): B = 1621527129874 (mod 79164837199872), clock 43, endpoint 214258592 + 10460353203 z. -/
def route665 : Chain :=
  ⟨⟨1621527129874, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1621527129874 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 172015 (mod 8388608): B = 1623339069202 (mod 79164837199872), clock 43, endpoint 1930482092 + 94143178827 z. -/
def route666 : Chain :=
  ⟨⟨1623339069202, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623339069202 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 172062 (mod 8388608): B = 1623782616850 (mod 79164837199872), clock 43, endpoint 17379086021 + 847288609443 z. -/
def route667 : Chain :=
  ⟨⟨1623782616850, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623782616850 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 172343 (mod 8388608): B = 1626434465554 (mod 79164837199872), clock 43, endpoint 644721050 + 31381059609 z. -/
def route668 : Chain :=
  ⟨⟨1626434465554, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1626434465554 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 172354 (mod 8388608): B = 1626538274578 (mod 79164837199872), clock 43, endpoint 1934286599 + 94143178827 z. -/
def route669 : Chain :=
  ⟨⟨1626538274578, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1626538274578 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 172459 (mod 8388608): B = 1627529178898 (mod 79164837199872), clock 43, endpoint 1935464987 + 94143178827 z. -/
def route670 : Chain :=
  ⟨⟨1627529178898, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1627529178898 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 172528 (mod 8388608): B = 1628180344594 (mod 79164837199872), clock 43, endpoint 1936239356 + 94143178827 z. -/
def route671 : Chain :=
  ⟨⟨1628180344594, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1628180344594 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 172658 (mod 8388608): B = 1629407178514 (mod 79164837199872), clock 43, endpoint 645899438 + 31381059609 z. -/
def route672 : Chain :=
  ⟨⟨1629407178514, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1629407178514 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 173090 (mod 8388608): B = 1633484042002 (mod 79164837199872), clock 43, endpoint 17482918826 + 847288609443 z. -/
def route673 : Chain :=
  ⟨⟨1633484042002, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1633484042002 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 173136 (mod 8388608): B = 1633918152466 (mod 79164837199872), clock 43, endpoint 5829188348 + 282429536481 z. -/
def route674 : Chain :=
  ⟨⟨1633918152466, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1633918152466 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 173187 (mod 8388608): B = 1634399448850 (mod 79164837199872), clock 43, endpoint 17492716280 + 847288609443 z. -/
def route675 : Chain :=
  ⟨⟨1634399448850, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1634399448850 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 173372 (mod 8388608): B = 1636145327890 (mod 79164837199872), clock 43, endpoint 17511402143 + 847288609443 z. -/
def route676 : Chain :=
  ⟨⟨1636145327890, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1636145327890 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 173554 (mod 8388608): B = 1637862895378 (mod 79164837199872), clock 43, endpoint 17529784994 + 847288609443 z. -/
def route677 : Chain :=
  ⟨⟨1637862895378, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1637862895378 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 173635 (mod 8388608): B = 1638627307282 (mod 79164837199872), clock 43, endpoint 17537966372 + 847288609443 z. -/
def route678 : Chain :=
  ⟨⟨1638627307282, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1638627307282 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 173922 (mod 8388608): B = 1641335779090 (mod 79164837199872), clock 43, endpoint 1951883858 + 94143178827 z. -/
def route679 : Chain :=
  ⟨⟨1641335779090, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1641335779090 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 174080 (mod 8388608): B = 1642826854162 (mod 79164837199872), clock 43, endpoint 17582913452 + 847288609443 z. -/
def route680 : Chain :=
  ⟨⟨1642826854162, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1642826854162 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 174094 (mod 8388608): B = 1642958974738 (mod 79164837199872), clock 43, endpoint 1953814169 + 94143178827 z. -/
def route681 : Chain :=
  ⟨⟨1642958974738, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1642958974738 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 174191 (mod 8388608): B = 1643874381586 (mod 79164837199872), clock 43, endpoint 217211420 + 10460353203 z. -/
def route682 : Chain :=
  ⟨⟨1643874381586, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643874381586 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 174345 (mod 8388608): B = 1645327707922 (mod 79164837199872), clock 43, endpoint 1956631079 + 94143178827 z. -/
def route683 : Chain :=
  ⟨⟨1645327707922, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1645327707922 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 174498 (mod 8388608): B = 1646771597074 (mod 79164837199872), clock 43, endpoint 17625133406 + 847288609443 z. -/
def route684 : Chain :=
  ⟨⟨1646771597074, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1646771597074 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 174512 (mod 8388608): B = 1646903717650 (mod 79164837199872), clock 43, endpoint 1958505275 + 94143178827 z. -/
def route685 : Chain :=
  ⟨⟨1646903717650, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1646903717650 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 174514 (mod 8388608): B = 1646922592018 (mod 79164837199872), clock 43, endpoint 1958527721 + 94143178827 z. -/
def route686 : Chain :=
  ⟨⟨1646922592018, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1646922592018 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 175235 (mod 8388608): B = 1653726801682 (mod 79164837199872), clock 43, endpoint 5899857950 + 282429536481 z. -/
def route687 : Chain :=
  ⟨⟨1653726801682, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1653726801682 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 175488 (mod 8388608): B = 1656114409234 (mod 79164837199872), clock 43, endpoint 1969458671 + 94143178827 z. -/
def route688 : Chain :=
  ⟨⟨1656114409234, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1656114409234 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 175886 (mod 8388608): B = 1659870408466 (mod 79164837199872), clock 43, endpoint 5921775965 + 282429536481 z. -/
def route689 : Chain :=
  ⟨⟨1659870408466, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659870408466 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 176080 (mod 8388608): B = 1661701222162 (mod 79164837199872), clock 43, endpoint 1976102534 + 94143178827 z. -/
def route690 : Chain :=
  ⟨⟨1661701222162, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1661701222162 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 176185 (mod 8388608): B = 1662692126482 (mod 79164837199872), clock 43, endpoint 1977280922 + 94143178827 z. -/
def route691 : Chain :=
  ⟨⟨1662692126482, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662692126482 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 177159 (mod 8388608): B = 1671883943698 (mod 79164837199872), clock 43, endpoint 1988211872 + 94143178827 z. -/
def route692 : Chain :=
  ⟨⟨1671883943698, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1671883943698 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 177181 (mod 8388608): B = 1672091561746 (mod 79164837199872), clock 43, endpoint 662819591 + 31381059609 z. -/
def route693 : Chain :=
  ⟨⟨1672091561746, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1672091561746 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 177262 (mod 8388608): B = 1672855973650 (mod 79164837199872), clock 43, endpoint 1989367814 + 94143178827 z. -/
def route694 : Chain :=
  ⟨⟨1672855973650, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1672855973650 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 177369 (mod 8388608): B = 1673865752338 (mod 79164837199872), clock 43, endpoint 1990568648 + 94143178827 z. -/
def route695 : Chain :=
  ⟨⟨1673865752338, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1673865752338 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 177668 (mod 8388608): B = 1676687470354 (mod 79164837199872), clock 43, endpoint 664641416 + 31381059609 z. -/
def route696 : Chain :=
  ⟨⟨1676687470354, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676687470354 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 177854 (mod 8388608): B = 1678442786578 (mod 79164837199872), clock 43, endpoint 1996011677 + 94143178827 z. -/
def route697 : Chain :=
  ⟨⟨1678442786578, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1678442786578 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 178136 (mod 8388608): B = 1681104072466 (mod 79164837199872), clock 43, endpoint 1999176491 + 94143178827 z. -/
def route698 : Chain :=
  ⟨⟨1681104072466, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1681104072466 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 178335 (mod 8388608): B = 1682982072082 (mod 79164837199872), clock 43, endpoint 222378869 + 10460353203 z. -/
def route699 : Chain :=
  ⟨⟨1682982072082, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1682982072082 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 178515 (mod 8388608): B = 1684680765202 (mod 79164837199872), clock 43, endpoint 2003429909 + 94143178827 z. -/
def route700 : Chain :=
  ⟨⟨1684680765202, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1684680765202 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 178623 (mod 8388608): B = 1685699981074 (mod 79164837199872), clock 43, endpoint 2004641966 + 94143178827 z. -/
def route701 : Chain :=
  ⟨⟨1685699981074, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685699981074 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 178809 (mod 8388608): B = 1687455297298 (mod 79164837199872), clock 43, endpoint 222969935 + 10460353203 z. -/
def route702 : Chain :=
  ⟨⟨1687455297298, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687455297298 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 178862 (mod 8388608): B = 1687955468050 (mod 79164837199872), clock 43, endpoint 18065917802 + 847288609443 z. -/
def route703 : Chain :=
  ⟨⟨1687955468050, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687955468050 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 178948 (mod 8388608): B = 1688767065874 (mod 79164837199872), clock 43, endpoint 54223812605 + 2541865828329 z. -/
def route704 : Chain :=
  ⟨⟨1688767065874, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688767065874 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 178960 (mod 8388608): B = 1688880312082 (mod 79164837199872), clock 43, endpoint 6025272086 + 282429536481 z. -/
def route705 : Chain :=
  ⟨⟨1688880312082, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688880312082 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 178967 (mod 8388608): B = 1688946372370 (mod 79164837199872), clock 43, endpoint 18076523294 + 847288609443 z. -/
def route706 : Chain :=
  ⟨⟨1688946372370, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688946372370 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 179481 (mod 8388608): B = 1693797084946 (mod 79164837199872), clock 43, endpoint 223807898 + 10460353203 z. -/
def route707 : Chain :=
  ⟨⟨1693797084946, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693797084946 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 179726 (mod 8388608): B = 1696109195026 (mod 79164837199872), clock 43, endpoint 6051061946 + 282429536481 z. -/
def route708 : Chain :=
  ⟨⟨1696109195026, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1696109195026 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 179940 (mod 8388608): B = 1698128752402 (mod 79164837199872), clock 43, endpoint 18174800837 + 847288609443 z. -/
def route709 : Chain :=
  ⟨⟨1698128752402, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1698128752402 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 180001 (mod 8388608): B = 1698704420626 (mod 79164837199872), clock 43, endpoint 673368968 + 31381059609 z. -/
def route710 : Chain :=
  ⟨⟨1698704420626, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1698704420626 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 181104 (mod 8388608): B = 1709113634578 (mod 79164837199872), clock 43, endpoint 18292370276 + 847288609443 z. -/
def route711 : Chain :=
  ⟨⟨1709113634578, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1709113634578 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 181144 (mod 8388608): B = 1709491121938 (mod 79164837199872), clock 43, endpoint 6098803490 + 282429536481 z. -/
def route712 : Chain :=
  ⟨⟨1709491121938, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1709491121938 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 181316 (mod 8388608): B = 1711114317586 (mod 79164837199872), clock 43, endpoint 6104594423 + 282429536481 z. -/
def route713 : Chain :=
  ⟨⟨1711114317586, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1711114317586 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 181567 (mod 8388608): B = 1713483050770 (mod 79164837199872), clock 43, endpoint 679227239 + 31381059609 z. -/
def route714 : Chain :=
  ⟨⟨1713483050770, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1713483050770 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 181820 (mod 8388608): B = 1715870658322 (mod 79164837199872), clock 43, endpoint 55094068865 + 2541865828329 z. -/
def route715 : Chain :=
  ⟨⟨1715870658322, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1715870658322 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 182209 (mod 8388608): B = 1719541722898 (mod 79164837199872), clock 43, endpoint 6134660147 + 282429536481 z. -/
def route716 : Chain :=
  ⟨⟨1719541722898, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1719541722898 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 182442 (mod 8388608): B = 1721740586770 (mod 79164837199872), clock 43, endpoint 6142504844 + 282429536481 z. -/
def route717 : Chain :=
  ⟨⟨1721740586770, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721740586770 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 182681 (mod 8388608): B = 1723996073746 (mod 79164837199872), clock 43, endpoint 683394617 + 31381059609 z. -/
def route718 : Chain :=
  ⟨⟨1723996073746, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1723996073746 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 182767 (mod 8388608): B = 1724807671570 (mod 79164837199872), clock 43, endpoint 2051149007 + 94143178827 z. -/
def route719 : Chain :=
  ⟨⟨1724807671570, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724807671570 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 182998 (mod 8388608): B = 1726987661074 (mod 79164837199872), clock 43, endpoint 6161224376 + 282429536481 z. -/
def route720 : Chain :=
  ⟨⟨1726987661074, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726987661074 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 183283 (mod 8388608): B = 1729677258514 (mod 79164837199872), clock 43, endpoint 18512459462 + 847288609443 z. -/
def route721 : Chain :=
  ⟨⟨1729677258514, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1729677258514 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 183722 (mod 8388608): B = 1733820182290 (mod 79164837199872), clock 43, endpoint 6185600174 + 282429536481 z. -/
def route722 : Chain :=
  ⟨⟨1733820182290, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733820182290 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 184016 (mod 8388608): B = 1736594714386 (mod 79164837199872), clock 43, endpoint 2065166210 + 94143178827 z. -/
def route723 : Chain :=
  ⟨⟨1736594714386, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736594714386 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 184036 (mod 8388608): B = 1736783458066 (mod 79164837199872), clock 43, endpoint 18588515978 + 847288609443 z. -/
def route724 : Chain :=
  ⟨⟨1736783458066, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736783458066 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 184527 (mod 8388608): B = 1741417115410 (mod 79164837199872), clock 43, endpoint 690300344 + 31381059609 z. -/
def route725 : Chain :=
  ⟨⟨1741417115410, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741417115410 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 184561 (mod 8388608): B = 1741737979666 (mod 79164837199872), clock 43, endpoint 230142512 + 10460353203 z. -/
def route726 : Chain :=
  ⟨⟨1741737979666, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741737979666 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 184763 (mod 8388608): B = 1743644290834 (mod 79164837199872), clock 43, endpoint 6220648793 + 282429536481 z. -/
def route727 : Chain :=
  ⟨⟨1743644290834, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743644290834 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 184781 (mod 8388608): B = 1743814160146 (mod 79164837199872), clock 43, endpoint 691250537 + 31381059609 z. -/
def route728 : Chain :=
  ⟨⟨1743814160146, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743814160146 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 184810 (mod 8388608): B = 1744087838482 (mod 79164837199872), clock 43, endpoint 691359023 + 31381059609 z. -/
def route729 : Chain :=
  ⟨⟨1744087838482, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1744087838482 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 184832 (mod 8388608): B = 1744295456530 (mod 79164837199872), clock 43, endpoint 6222971900 + 282429536481 z. -/
def route730 : Chain :=
  ⟨⟨1744295456530, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1744295456530 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 184909 (mod 8388608): B = 1745022119698 (mod 79164837199872), clock 43, endpoint 691729373 + 31381059609 z. -/
def route731 : Chain :=
  ⟨⟨1745022119698, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745022119698 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 184976 (mod 8388608): B = 1745654411026 (mod 79164837199872), clock 43, endpoint 18683460371 + 847288609443 z. -/
def route732 : Chain :=
  ⟨⟨1745654411026, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745654411026 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 185320 (mod 8388608): B = 1748900802322 (mod 79164837199872), clock 43, endpoint 18718205978 + 847288609443 z. -/
def route733 : Chain :=
  ⟨⟨1748900802322, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1748900802322 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 185513 (mod 8388608): B = 1750722178834 (mod 79164837199872), clock 43, endpoint 2081966654 + 94143178827 z. -/
def route734 : Chain :=
  ⟨⟨1750722178834, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750722178834 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 185895 (mod 8388608): B = 1754327183122 (mod 79164837199872), clock 43, endpoint 2086253741 + 94143178827 z. -/
def route735 : Chain :=
  ⟨⟨1754327183122, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1754327183122 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 186023 (mod 8388608): B = 1755535142674 (mod 79164837199872), clock 43, endpoint 695896751 + 31381059609 z. -/
def route736 : Chain :=
  ⟨⟨1755535142674, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1755535142674 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 186209 (mod 8388608): B = 1757290458898 (mod 79164837199872), clock 43, endpoint 2089777682 + 94143178827 z. -/
def route737 : Chain :=
  ⟨⟨1757290458898, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1757290458898 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 186468 (mod 8388608): B = 1759734689554 (mod 79164837199872), clock 43, endpoint 6278053115 + 282429536481 z. -/
def route738 : Chain :=
  ⟨⟨1759734689554, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1759734689554 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 186538 (mod 8388608): B = 1760395292434 (mod 79164837199872), clock 43, endpoint 6280409891 + 282429536481 z. -/
def route739 : Chain :=
  ⟨⟨1760395292434, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1760395292434 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 186816 (mod 8388608): B = 1763018829586 (mod 79164837199872), clock 43, endpoint 6289769657 + 282429536481 z. -/
def route740 : Chain :=
  ⟨⟨1763018829586, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1763018829586 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 187427 (mod 8388608): B = 1768784949010 (mod 79164837199872), clock 43, endpoint 2103446981 + 94143178827 z. -/
def route741 : Chain :=
  ⟨⟨1768784949010, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768784949010 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 187503 (mod 8388608): B = 1769502174994 (mod 79164837199872), clock 43, endpoint 2104299911 + 94143178827 z. -/
def route742 : Chain :=
  ⟨⟨1769502174994, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769502174994 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 187521 (mod 8388608): B = 1769672044306 (mod 79164837199872), clock 43, endpoint 233833547 + 10460353203 z. -/
def route743 : Chain :=
  ⟨⟨1769672044306, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769672044306 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 187904 (mod 8388608): B = 1773286485778 (mod 79164837199872), clock 43, endpoint 18979202054 + 847288609443 z. -/
def route744 : Chain :=
  ⟨⟨1773286485778, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1773286485778 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 188463 (mod 8388608): B = 1778561871634 (mod 79164837199872), clock 43, endpoint 78336065 + 3486784401 z. -/
def route745 : Chain :=
  ⟨⟨1778561871634, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778561871634 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 188484 (mod 8388608): B = 1778760052498 (mod 79164837199872), clock 43, endpoint 19037784764 + 847288609443 z. -/
def route746 : Chain :=
  ⟨⟨1778760052498, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778760052498 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 188974 (mod 8388608): B = 1783384272658 (mod 79164837199872), clock 43, endpoint 57261831167 + 2541865828329 z. -/
def route747 : Chain :=
  ⟨⟨1783384272658, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1783384272658 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 189138 (mod 8388608): B = 1784931970834 (mod 79164837199872), clock 43, endpoint 19103841821 + 847288609443 z. -/
def route748 : Chain :=
  ⟨⟨1784931970834, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1784931970834 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 189424 (mod 8388608): B = 1787631005458 (mod 79164837199872), clock 43, endpoint 19132729157 + 847288609443 z. -/
def route749 : Chain :=
  ⟨⟨1787631005458, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1787631005458 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 189481 (mod 8388608): B = 1788168924946 (mod 79164837199872), clock 43, endpoint 2126498492 + 94143178827 z. -/
def route750 : Chain :=
  ⟨⟨1788168924946, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788168924946 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 189598 (mod 8388608): B = 1789273075474 (mod 79164837199872), clock 43, endpoint 19150303970 + 847288609443 z. -/
def route751 : Chain :=
  ⟨⟨1789273075474, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789273075474 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 190377 (mod 8388608): B = 1796624641810 (mod 79164837199872), clock 43, endpoint 712184690 + 31381059609 z. -/
def route752 : Chain :=
  ⟨⟨1796624641810, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1796624641810 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 190595 (mod 8388608): B = 1798681947922 (mod 79164837199872), clock 43, endpoint 2139000626 + 94143178827 z. -/
def route753 : Chain :=
  ⟨⟨1798681947922, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1798681947922 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 190841 (mod 8388608): B = 1801003495186 (mod 79164837199872), clock 43, endpoint 2141761421 + 94143178827 z. -/
def route754 : Chain :=
  ⟨⟨1801003495186, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801003495186 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 191399 (mod 8388608): B = 1806269443858 (mod 79164837199872), clock 43, endpoint 2148023711 + 94143178827 z. -/
def route755 : Chain :=
  ⟨⟨1806269443858, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1806269443858 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 191606 (mod 8388608): B = 1808222940946 (mod 79164837199872), clock 43, endpoint 2150346818 + 94143178827 z. -/
def route756 : Chain :=
  ⟨⟨1808222940946, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808222940946 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 191711 (mod 8388608): B = 1809213845266 (mod 79164837199872), clock 43, endpoint 2151525206 + 94143178827 z. -/
def route757 : Chain :=
  ⟨⟨1809213845266, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1809213845266 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 191762 (mod 8388608): B = 1809695141650 (mod 79164837199872), clock 43, endpoint 6456292697 + 282429536481 z. -/
def route758 : Chain :=
  ⟨⟨1809695141650, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1809695141650 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 192036 (mod 8388608): B = 1812280930066 (mod 79164837199872), clock 43, endpoint 19396553363 + 847288609443 z. -/
def route759 : Chain :=
  ⟨⟨1812280930066, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1812280930066 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 192297 (mod 8388608): B = 1814744035090 (mod 79164837199872), clock 43, endpoint 6474305195 + 282429536481 z. -/
def route760 : Chain :=
  ⟨⟨1814744035090, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1814744035090 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 192395 (mod 8388608): B = 1815668879122 (mod 79164837199872), clock 43, endpoint 719733854 + 31381059609 z. -/
def route761 : Chain :=
  ⟨⟨1815668879122, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815668879122 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 192467 (mod 8388608): B = 1816348356370 (mod 79164837199872), clock 43, endpoint 6480028793 + 282429536481 z. -/
def route762 : Chain :=
  ⟨⟨1816348356370, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816348356370 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 192617 (mod 8388608): B = 1817763933970 (mod 79164837199872), clock 43, endpoint 2161693010 + 94143178827 z. -/
def route763 : Chain :=
  ⟨⟨1817763933970, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817763933970 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 192822 (mod 8388608): B = 1819698556690 (mod 79164837199872), clock 43, endpoint 19475943041 + 847288609443 z. -/
def route764 : Chain :=
  ⟨⟨1819698556690, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1819698556690 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 192892 (mod 8388608): B = 1820359159570 (mod 79164837199872), clock 43, endpoint 2164779263 + 94143178827 z. -/
def route765 : Chain :=
  ⟨⟨1820359159570, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820359159570 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 193083 (mod 8388608): B = 1822161661714 (mod 79164837199872), clock 43, endpoint 6500768420 + 282429536481 z. -/
def route766 : Chain :=
  ⟨⟨1822161661714, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822161661714 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 193168 (mod 8388608): B = 1822963822354 (mod 79164837199872), clock 43, endpoint 175598015879 + 7625597484987 z. -/
def route767 : Chain :=
  ⟨⟨1822963822354, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822963822354 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 193309 (mod 8388608): B = 1824294465298 (mod 79164837199872), clock 43, endpoint 19525132316 + 847288609443 z. -/
def route768 : Chain :=
  ⟨⟨1824294465298, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824294465298 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 193314 (mod 8388608): B = 1824341651218 (mod 79164837199872), clock 43, endpoint 6508545779 + 282429536481 z. -/
def route769 : Chain :=
  ⟨⟨1824341651218, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824341651218 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 193547 (mod 8388608): B = 1826540515090 (mod 79164837199872), clock 43, endpoint 724043387 + 31381059609 z. -/
def route770 : Chain :=
  ⟨⟨1826540515090, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826540515090 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 193863 (mod 8388608): B = 1829522665234 (mod 79164837199872), clock 43, endpoint 6527029634 + 282429536481 z. -/
def route771 : Chain :=
  ⟨⟨1829522665234, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1829522665234 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 193890 (mod 8388608): B = 1829777469202 (mod 79164837199872), clock 43, endpoint 241775507 + 10460353203 z. -/
def route772 : Chain :=
  ⟨⟨1829777469202, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1829777469202 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 193961 (mod 8388608): B = 1830447509266 (mod 79164837199872), clock 43, endpoint 725592125 + 31381059609 z. -/
def route773 : Chain :=
  ⟨⟨1830447509266, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1830447509266 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 194205 (mod 8388608): B = 1832750182162 (mod 79164837199872), clock 43, endpoint 242168303 + 10460353203 z. -/
def route774 : Chain :=
  ⟨⟨1832750182162, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832750182162 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 194633 (mod 8388608): B = 1836789296914 (mod 79164837199872), clock 43, endpoint 2184318056 + 94143178827 z. -/
def route775 : Chain :=
  ⟨⟨1836789296914, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1836789296914 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 194655 (mod 8388608): B = 1836996914962 (mod 79164837199872), clock 43, endpoint 6553694873 + 282429536481 z. -/
def route776 : Chain :=
  ⟨⟨1836996914962, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1836996914962 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 194788 (mod 8388608): B = 1838252060434 (mod 79164837199872), clock 43, endpoint 6558172742 + 282429536481 z. -/
def route777 : Chain :=
  ⟨⟨1838252060434, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1838252060434 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 194999 (mod 8388608): B = 1840243306258 (mod 79164837199872), clock 43, endpoint 6565276739 + 282429536481 z. -/
def route778 : Chain :=
  ⟨⟨1840243306258, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1840243306258 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 195008 (mod 8388608): B = 1840328240914 (mod 79164837199872), clock 43, endpoint 6565579751 + 282429536481 z. -/
def route779 : Chain :=
  ⟨⟨1840328240914, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1840328240914 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 195040 (mod 8388608): B = 1840630230802 (mod 79164837199872), clock 43, endpoint 729628571 + 31381059609 z. -/
def route780 : Chain :=
  ⟨⟨1840630230802, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1840630230802 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 195345 (mod 8388608): B = 1843508571922 (mod 79164837199872), clock 43, endpoint 6576925943 + 282429536481 z. -/
def route781 : Chain :=
  ⟨⟨1843508571922, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843508571922 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 195346 (mod 8388608): B = 1843518009106 (mod 79164837199872), clock 43, endpoint 6576959612 + 282429536481 z. -/
def route782 : Chain :=
  ⟨⟨1843518009106, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843518009106 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 195712 (mod 8388608): B = 1846972018450 (mod 79164837199872), clock 43, endpoint 2196427394 + 94143178827 z. -/
def route783 : Chain :=
  ⟨⟨1846972018450, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1846972018450 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 195739 (mod 8388608): B = 1847226822418 (mod 79164837199872), clock 43, endpoint 6590191223 + 282429536481 z. -/
def route784 : Chain :=
  ⟨⟨1847226822418, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1847226822418 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 195900 (mod 8388608): B = 1848746209042 (mod 79164837199872), clock 43, endpoint 19786835420 + 847288609443 z. -/
def route785 : Chain :=
  ⟨⟨1848746209042, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1848746209042 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 196130 (mod 8388608): B = 1850916761362 (mod 79164837199872), clock 43, endpoint 2201118500 + 94143178827 z. -/
def route786 : Chain :=
  ⟨⟨1850916761362, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1850916761362 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 196267 (mod 8388608): B = 1852209655570 (mod 79164837199872), clock 43, endpoint 19823904137 + 847288609443 z. -/
def route787 : Chain :=
  ⟨⟨1852209655570, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852209655570 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 196297 (mod 8388608): B = 1852492771090 (mod 79164837199872), clock 43, endpoint 734330900 + 31381059609 z. -/
def route788 : Chain :=
  ⟨⟨1852492771090, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852492771090 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 196584 (mod 8388608): B = 1855201242898 (mod 79164837199872), clock 43, endpoint 2206213625 + 94143178827 z. -/
def route789 : Chain :=
  ⟨⟨1855201242898, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1855201242898 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 196606 (mod 8388608): B = 1855408860946 (mod 79164837199872), clock 43, endpoint 735486842 + 31381059609 z. -/
def route790 : Chain :=
  ⟨⟨1855408860946, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1855408860946 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 196733 (mod 8388608): B = 1856607383314 (mod 79164837199872), clock 43, endpoint 2207885813 + 94143178827 z. -/
def route791 : Chain :=
  ⟨⟨1856607383314, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1856607383314 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 197504 (mod 8388608): B = 1863883452178 (mod 79164837199872), clock 43, endpoint 6649615640 + 282429536481 z. -/
def route792 : Chain :=
  ⟨⟨1863883452178, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1863883452178 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 198164 (mod 8388608): B = 1870111993618 (mod 79164837199872), clock 43, endpoint 6671836667 + 282429536481 z. -/
def route793 : Chain :=
  ⟨⟨1870111993618, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1870111993618 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 198497 (mod 8388608): B = 1873254575890 (mod 79164837199872), clock 43, endpoint 2227682729 + 94143178827 z. -/
def route794 : Chain :=
  ⟨⟨1873254575890, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1873254575890 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 198583 (mod 8388608): B = 1874066173714 (mod 79164837199872), clock 43, endpoint 6685943654 + 282429536481 z. -/
def route795 : Chain :=
  ⟨⟨1874066173714, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1874066173714 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 198622 (mod 8388608): B = 1874434223890 (mod 79164837199872), clock 43, endpoint 20061770141 + 847288609443 z. -/
def route796 : Chain :=
  ⟨⟨1874434223890, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1874434223890 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 199028 (mod 8388608): B = 1878265720594 (mod 79164837199872), clock 43, endpoint 20102778038 + 847288609443 z. -/
def route797 : Chain :=
  ⟨⟨1878265720594, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1878265720594 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 199316 (mod 8388608): B = 1880983629586 (mod 79164837199872), clock 43, endpoint 60395602151 + 2541865828329 z. -/
def route798 : Chain :=
  ⟨⟨1880983629586, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880983629586 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 199472 (mod 8388608): B = 1882455830290 (mod 79164837199872), clock 43, endpoint 2238624902 + 94143178827 z. -/
def route799 : Chain :=
  ⟨⟨1882455830290, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1882455830290 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 199556 (mod 8388608): B = 1883248553746 (mod 79164837199872), clock 43, endpoint 60468325517 + 2541865828329 z. -/
def route800 : Chain :=
  ⟨⟨1883248553746, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883248553746 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 199696 (mod 8388608): B = 1884569759506 (mod 79164837199872), clock 43, endpoint 6723416387 + 282429536481 z. -/
def route801 : Chain :=
  ⟨⟨1884569759506, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884569759506 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 199856 (mod 8388608): B = 1886079708946 (mod 79164837199872), clock 43, endpoint 2242934435 + 94143178827 z. -/
def route802 : Chain :=
  ⟨⟨1886079708946, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886079708946 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 200009 (mod 8388608): B = 1887523598098 (mod 79164837199872), clock 43, endpoint 60605590871 + 2541865828329 z. -/
def route803 : Chain :=
  ⟨⟨1887523598098, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887523598098 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 200435 (mod 8388608): B = 1891543838482 (mod 79164837199872), clock 43, endpoint 749810801 + 31381059609 z. -/
def route804 : Chain :=
  ⟨⟨1891543838482, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891543838482 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 200508 (mod 8388608): B = 1892232752914 (mod 79164837199872), clock 43, endpoint 6750754985 + 282429536481 z. -/
def route805 : Chain :=
  ⟨⟨1892232752914, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1892232752914 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 200897 (mod 8388608): B = 1895903817490 (mod 79164837199872), clock 43, endpoint 20291555774 + 847288609443 z. -/
def route806 : Chain :=
  ⟨⟨1895903817490, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1895903817490 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 201089 (mod 8388608): B = 1897715756818 (mod 79164837199872), clock 43, endpoint 6770316224 + 282429536481 z. -/
def route807 : Chain :=
  ⟨⟨1897715756818, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897715756818 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 201406 (mod 8388608): B = 1900707344146 (mod 79164837199872), clock 43, endpoint 6780989054 + 282429536481 z. -/
def route808 : Chain :=
  ⟨⟨1900707344146, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1900707344146 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 201576 (mod 8388608): B = 1902311665426 (mod 79164837199872), clock 43, endpoint 6786712649 + 282429536481 z. -/
def route809 : Chain :=
  ⟨⟨1902311665426, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1902311665426 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 201595 (mod 8388608): B = 1902490971922 (mod 79164837199872), clock 43, endpoint 2262450782 + 94143178827 z. -/
def route810 : Chain :=
  ⟨⟨1902490971922, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1902490971922 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 201732 (mod 8388608): B = 1903783866130 (mod 79164837199872), clock 43, endpoint 20375894675 + 847288609443 z. -/
def route811 : Chain :=
  ⟨⟨1903783866130, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1903783866130 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 201902 (mod 8388608): B = 1905388187410 (mod 79164837199872), clock 43, endpoint 755298722 + 31381059609 z. -/
def route812 : Chain :=
  ⟨⟨1905388187410, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1905388187410 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 202151 (mod 8388608): B = 1907738046226 (mod 79164837199872), clock 43, endpoint 20418215636 + 847288609443 z. -/
def route813 : Chain :=
  ⟨⟨1907738046226, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1907738046226 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 202736 (mod 8388608): B = 1913258798866 (mod 79164837199872), clock 43, endpoint 6825767789 + 282429536481 z. -/
def route814 : Chain :=
  ⟨⟨1913258798866, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1913258798866 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 202771 (mod 8388608): B = 1913589100306 (mod 79164837199872), clock 43, endpoint 6826946177 + 282429536481 z. -/
def route815 : Chain :=
  ⟨⟨1913589100306, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1913589100306 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 202846 (mod 8388608): B = 1914296889106 (mod 79164837199872), clock 43, endpoint 20488413881 + 847288609443 z. -/
def route816 : Chain :=
  ⟨⟨1914296889106, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1914296889106 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 203038 (mod 8388608): B = 1916108828434 (mod 79164837199872), clock 43, endpoint 6835935593 + 282429536481 z. -/
def route817 : Chain :=
  ⟨⟨1916108828434, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916108828434 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 203197 (mod 8388608): B = 1917609340690 (mod 79164837199872), clock 43, endpoint 2280429614 + 94143178827 z. -/
def route818 : Chain :=
  ⟨⟨1917609340690, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917609340690 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 203809 (mod 8388608): B = 1923384897298 (mod 79164837199872), clock 43, endpoint 20585681381 + 847288609443 z. -/
def route819 : Chain :=
  ⟨⟨1923384897298, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1923384897298 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 203841 (mod 8388608): B = 1923686887186 (mod 79164837199872), clock 43, endpoint 6862971179 + 282429536481 z. -/
def route820 : Chain :=
  ⟨⟨1923686887186, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1923686887186 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 203965 (mod 8388608): B = 1924857098002 (mod 79164837199872), clock 43, endpoint 2289048680 + 94143178827 z. -/
def route821 : Chain :=
  ⟨⟨1924857098002, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1924857098002 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 204187 (mod 8388608): B = 1926952152850 (mod 79164837199872), clock 43, endpoint 6874620383 + 282429536481 z. -/
def route822 : Chain :=
  ⟨⟨1926952152850, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1926952152850 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 204222 (mod 8388608): B = 1927282454290 (mod 79164837199872), clock 43, endpoint 6875798771 + 282429536481 z. -/
def route823 : Chain :=
  ⟨⟨1927282454290, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1927282454290 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 204376 (mod 8388608): B = 1928735780626 (mod 79164837199872), clock 43, endpoint 6880983677 + 282429536481 z. -/
def route824 : Chain :=
  ⟨⟨1928735780626, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1928735780626 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 204766 (mod 8388608): B = 1932416282386 (mod 79164837199872), clock 43, endpoint 62047028558 + 2541865828329 z. -/
def route825 : Chain :=
  ⟨⟨1932416282386, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1932416282386 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 204937 (mod 8388608): B = 1934030040850 (mod 79164837199872), clock 43, endpoint 2299957184 + 94143178827 z. -/
def route826 : Chain :=
  ⟨⟨1934030040850, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934030040850 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 204974 (mod 8388608): B = 1934379216658 (mod 79164837199872), clock 43, endpoint 2300372426 + 94143178827 z. -/
def route827 : Chain :=
  ⟨⟨1934379216658, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934379216658 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 204987 (mod 8388608): B = 1934501900050 (mod 79164837199872), clock 43, endpoint 62113994660 + 2541865828329 z. -/
def route828 : Chain :=
  ⟨⟨1934501900050, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934501900050 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 205267 (mod 8388608): B = 1937144311570 (mod 79164837199872), clock 43, endpoint 20732946194 + 847288609443 z. -/
def route829 : Chain :=
  ⟨⟨1937144311570, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937144311570 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 205428 (mod 8388608): B = 1938663698194 (mod 79164837199872), clock 43, endpoint 6916402649 + 282429536481 z. -/
def route830 : Chain :=
  ⟨⟨1938663698194, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1938663698194 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 205510 (mod 8388608): B = 1939437547282 (mod 79164837199872), clock 43, endpoint 6919163444 + 282429536481 z. -/
def route831 : Chain :=
  ⟨⟨1939437547282, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939437547282 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 205857 (mod 8388608): B = 1942712250130 (mod 79164837199872), clock 43, endpoint 62377616855 + 2541865828329 z. -/
def route832 : Chain :=
  ⟨⟨1942712250130, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942712250130 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 206206 (mod 8388608): B = 1946005827346 (mod 79164837199872), clock 43, endpoint 6942596528 + 282429536481 z. -/
def route833 : Chain :=
  ⟨⟨1946005827346, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1946005827346 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 206588 (mod 8388608): B = 1949610831634 (mod 79164837199872), clock 43, endpoint 62599120103 + 2541865828329 z. -/
def route834 : Chain :=
  ⟨⟨1949610831634, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1949610831634 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 207339 (mod 8388608): B = 1956698156818 (mod 79164837199872), clock 43, endpoint 2326914209 + 94143178827 z. -/
def route835 : Chain :=
  ⟨⟨1956698156818, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1956698156818 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 207460 (mod 8388608): B = 1957840056082 (mod 79164837199872), clock 43, endpoint 6984816482 + 282429536481 z. -/
def route836 : Chain :=
  ⟨⟨1957840056082, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957840056082 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 207506 (mod 8388608): B = 1958274166546 (mod 79164837199872), clock 43, endpoint 258754268 + 10460353203 z. -/
def route837 : Chain :=
  ⟨⟨1958274166546, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1958274166546 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 207518 (mod 8388608): B = 1958387412754 (mod 79164837199872), clock 43, endpoint 20960307713 + 847288609443 z. -/
def route838 : Chain :=
  ⟨⟨1958387412754, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1958387412754 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 207530 (mod 8388608): B = 1958500658962 (mod 79164837199872), clock 43, endpoint 6987173258 + 282429536481 z. -/
def route839 : Chain :=
  ⟨⟨1958500658962, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1958500658962 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 207702 (mod 8388608): B = 1960123854610 (mod 79164837199872), clock 43, endpoint 62936677721 + 2541865828329 z. -/
def route840 : Chain :=
  ⟨⟨1960123854610, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960123854610 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 207745 (mod 8388608): B = 1960529653522 (mod 79164837199872), clock 43, endpoint 259052294 + 10460353203 z. -/
def route841 : Chain :=
  ⟨⟨1960529653522, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960529653522 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 208367 (mod 8388608): B = 1966399581970 (mod 79164837199872), clock 43, endpoint 7015353563 + 282429536481 z. -/
def route842 : Chain :=
  ⟨⟨1966399581970, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966399581970 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 208434 (mod 8388608): B = 1967031873298 (mod 79164837199872), clock 43, endpoint 63158483990 + 2541865828329 z. -/
def route843 : Chain :=
  ⟨⟨1967031873298, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1967031873298 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 208701 (mod 8388608): B = 1969551601426 (mod 79164837199872), clock 43, endpoint 2342199584 + 94143178827 z. -/
def route844 : Chain :=
  ⟨⟨1969551601426, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1969551601426 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 208801 (mod 8388608): B = 1970495319826 (mod 79164837199872), clock 43, endpoint 2343321857 + 94143178827 z. -/
def route845 : Chain :=
  ⟨⟨1970495319826, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1970495319826 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 209408 (mod 8388608): B = 1976223690514 (mod 79164837199872), clock 43, endpoint 63453619640 + 2541865828329 z. -/
def route846 : Chain :=
  ⟨⟨1976223690514, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1976223690514 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 209518 (mod 8388608): B = 1977261780754 (mod 79164837199872), clock 43, endpoint 21162317060 + 847288609443 z. -/
def route847 : Chain :=
  ⟨⟨1977261780754, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1977261780754 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 209652 (mod 8388608): B = 1978526363410 (mod 79164837199872), clock 43, endpoint 7058617229 + 282429536481 z. -/
def route848 : Chain :=
  ⟨⟨1978526363410, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1978526363410 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 209724 (mod 8388608): B = 1979205840658 (mod 79164837199872), clock 43, endpoint 21183124022 + 847288609443 z. -/
def route849 : Chain :=
  ⟨⟨1979205840658, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979205840658 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 209882 (mod 8388608): B = 1980696915730 (mod 79164837199872), clock 43, endpoint 2355453641 + 94143178827 z. -/
def route850 : Chain :=
  ⟨⟨1980696915730, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980696915730 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 210090 (mod 8388608): B = 1982659850002 (mod 79164837199872), clock 43, endpoint 2357787971 + 94143178827 z. -/
def route851 : Chain :=
  ⟨⟨1982659850002, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1982659850002 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 210684 (mod 8388608): B = 1988265537298 (mod 79164837199872), clock 43, endpoint 63840265526 + 2541865828329 z. -/
def route852 : Chain :=
  ⟨⟨1988265537298, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1988265537298 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 210829 (mod 8388608): B = 1989633928978 (mod 79164837199872), clock 43, endpoint 788693861 + 31381059609 z. -/
def route853 : Chain :=
  ⟨⟨1989633928978, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989633928978 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 210871 (mod 8388608): B = 1990030290706 (mod 79164837199872), clock 43, endpoint 7099658795 + 282429536481 z. -/
def route854 : Chain :=
  ⟨⟨1990030290706, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990030290706 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 210961 (mod 8388608): B = 1990879637266 (mod 79164837199872), clock 43, endpoint 2367562979 + 94143178827 z. -/
def route855 : Chain :=
  ⟨⟨1990879637266, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990879637266 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 211230 (mod 8388608): B = 1993418239762 (mod 79164837199872), clock 43, endpoint 7111745687 + 282429536481 z. -/
def route856 : Chain :=
  ⟨⟨1993418239762, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1993418239762 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 211648 (mod 8388608): B = 1997362982674 (mod 79164837199872), clock 43, endpoint 7125819005 + 282429536481 z. -/
def route857 : Chain :=
  ⟨⟨1997362982674, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997362982674 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 211798 (mod 8388608): B = 1998778560274 (mod 79164837199872), clock 43, endpoint 64177823144 + 2541865828329 z. -/
def route858 : Chain :=
  ⟨⟨1998778560274, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1998778560274 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 212002 (mod 8388608): B = 2000703745810 (mod 79164837199872), clock 43, endpoint 21413212670 + 847288609443 z. -/
def route859 : Chain :=
  ⟨⟨2000703745810, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2000703745810 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 212091 (mod 8388608): B = 2001543655186 (mod 79164837199872), clock 43, endpoint 7140734030 + 282429536481 z. -/
def route860 : Chain :=
  ⟨⟨2001543655186, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001543655186 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 212438 (mod 8388608): B = 2004818358034 (mod 79164837199872), clock 43, endpoint 7152416903 + 282429536481 z. -/
def route861 : Chain :=
  ⟨⟨2004818358034, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2004818358034 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 212447 (mod 8388608): B = 2004903292690 (mod 79164837199872), clock 43, endpoint 794746658 + 31381059609 z. -/
def route862 : Chain :=
  ⟨⟨2004903292690, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2004903292690 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 213853 (mod 8388608): B = 2018171973394 (mod 79164837199872), clock 43, endpoint 7200057440 + 282429536481 z. -/
def route863 : Chain :=
  ⟨⟨2018171973394, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2018171973394 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 213974 (mod 8388608): B = 2019313872658 (mod 79164837199872), clock 43, endpoint 21612393884 + 847288609443 z. -/
def route864 : Chain :=
  ⟨⟨2019313872658, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2019313872658 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 213986 (mod 8388608): B = 2019427118866 (mod 79164837199872), clock 43, endpoint 21613605941 + 847288609443 z. -/
def route865 : Chain :=
  ⟨⟨2019427118866, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2019427118866 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 214144 (mod 8388608): B = 2020918193938 (mod 79164837199872), clock 43, endpoint 7209854894 + 282429536481 z. -/
def route866 : Chain :=
  ⟨⟨2020918193938, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020918193938 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 214844 (mod 8388608): B = 2027524222738 (mod 79164837199872), clock 43, endpoint 21700267949 + 847288609443 z. -/
def route867 : Chain :=
  ⟨⟨2027524222738, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2027524222738 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 214898 (mod 8388608): B = 2028033830674 (mod 79164837199872), clock 43, endpoint 2411746913 + 94143178827 z. -/
def route868 : Chain :=
  ⟨⟨2028033830674, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028033830674 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 215000 (mod 8388608): B = 2028996423442 (mod 79164837199872), clock 43, endpoint 2412891632 + 94143178827 z. -/
def route869 : Chain :=
  ⟨⟨2028996423442, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028996423442 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 215107 (mod 8388608): B = 2030006202130 (mod 79164837199872), clock 43, endpoint 21726832178 + 847288609443 z. -/
def route870 : Chain :=
  ⟨⟨2030006202130, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2030006202130 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 215546 (mod 8388608): B = 2034149125906 (mod 79164837199872), clock 43, endpoint 268779917 + 10460353203 z. -/
def route871 : Chain :=
  ⟨⟨2034149125906, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2034149125906 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 215703 (mod 8388608): B = 2035630763794 (mod 79164837199872), clock 43, endpoint 21787030964 + 847288609443 z. -/
def route872 : Chain :=
  ⟨⟨2035630763794, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035630763794 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 215757 (mod 8388608): B = 2036140371730 (mod 79164837199872), clock 43, endpoint 807129083 + 31381059609 z. -/
def route873 : Chain :=
  ⟨⟨2036140371730, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036140371730 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 215850 (mod 8388608): B = 2037018029842 (mod 79164837199872), clock 43, endpoint 7267292885 + 282429536481 z. -/
def route874 : Chain :=
  ⟨⟨2037018029842, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2037018029842 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 216251 (mod 8388608): B = 2040802340626 (mod 79164837199872), clock 43, endpoint 2426931281 + 94143178827 z. -/
def route875 : Chain :=
  ⟨⟨2040802340626, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040802340626 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 216256 (mod 8388608): B = 2040849526546 (mod 79164837199872), clock 43, endpoint 21842886548 + 847288609443 z. -/
def route876 : Chain :=
  ⟨⟨2040849526546, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040849526546 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 217107 (mod 8388608): B = 2048880570130 (mod 79164837199872), clock 43, endpoint 21928841525 + 847288609443 z. -/
def route877 : Chain :=
  ⟨⟨2048880570130, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048880570130 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 217148 (mod 8388608): B = 2049267494674 (mod 79164837199872), clock 43, endpoint 7310994239 + 282429536481 z. -/
def route878 : Chain :=
  ⟨⟨2049267494674, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2049267494674 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 217780 (mod 8388608): B = 2055231794962 (mod 79164837199872), clock 43, endpoint 21996817670 + 847288609443 z. -/
def route879 : Chain :=
  ⟨⟨2055231794962, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055231794962 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 218235 (mod 8388608): B = 2059525713682 (mod 79164837199872), clock 43, endpoint 2449197200 + 94143178827 z. -/
def route880 : Chain :=
  ⟨⟨2059525713682, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2059525713682 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 218410 (mod 8388608): B = 2061177220882 (mod 79164837199872), clock 43, endpoint 2451161180 + 94143178827 z. -/
def route881 : Chain :=
  ⟨⟨2061177220882, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2061177220882 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 218436 (mod 8388608): B = 2061422587666 (mod 79164837199872), clock 43, endpoint 7354358912 + 282429536481 z. -/
def route882 : Chain :=
  ⟨⟨2061422587666, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2061422587666 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 218563 (mod 8388608): B = 2062621110034 (mod 79164837199872), clock 43, endpoint 66227712986 + 2541865828329 z. -/
def route883 : Chain :=
  ⟨⟨2062621110034, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2062621110034 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 218689 (mod 8388608): B = 2063810195218 (mod 79164837199872), clock 43, endpoint 2454292325 + 94143178827 z. -/
def route884 : Chain :=
  ⟨⟨2063810195218, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063810195218 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 218827 (mod 8388608): B = 2065112526610 (mod 79164837199872), clock 43, endpoint 2455841063 + 94143178827 z. -/
def route885 : Chain :=
  ⟨⟨2065112526610, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2065112526610 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 219106 (mod 8388608): B = 2067745500946 (mod 79164837199872), clock 43, endpoint 2458972208 + 94143178827 z. -/
def route886 : Chain :=
  ⟨⟨2067745500946, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2067745500946 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 219243 (mod 8388608): B = 2069038395154 (mod 79164837199872), clock 43, endpoint 22144587509 + 847288609443 z. -/
def route887 : Chain :=
  ⟨⟨2069038395154, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069038395154 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 219247 (mod 8388608): B = 2069076143890 (mod 79164837199872), clock 43, endpoint 91131653 + 3486784401 z. -/
def route888 : Chain :=
  ⟨⟨2069076143890, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069076143890 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 219421 (mod 8388608): B = 2070718213906 (mod 79164837199872), clock 43, endpoint 2462507372 + 94143178827 z. -/
def route889 : Chain :=
  ⟨⟨2070718213906, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070718213906 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 219790 (mod 8388608): B = 2074200534802 (mod 79164837199872), clock 43, endpoint 822216188 + 31381059609 z. -/
def route890 : Chain :=
  ⟨⟨2074200534802, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074200534802 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 220139 (mod 8388608): B = 2077494112018 (mod 79164837199872), clock 43, endpoint 274507256 + 10460353203 z. -/
def route891 : Chain :=
  ⟨⟨2077494112018, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077494112018 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 220250 (mod 8388608): B = 2078541639442 (mod 79164837199872), clock 43, endpoint 7415433071 + 282429536481 z. -/
def route892 : Chain :=
  ⟨⟨2078541639442, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2078541639442 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 220820 (mod 8388608): B = 2083920834322 (mod 79164837199872), clock 43, endpoint 22303871876 + 847288609443 z. -/
def route893 : Chain :=
  ⟨⟨2083920834322, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083920834322 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 221055 (mod 8388608): B = 2086138572562 (mod 79164837199872), clock 43, endpoint 2480845331 + 94143178827 z. -/
def route894 : Chain :=
  ⟨⟨2086138572562, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086138572562 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 221085 (mod 8388608): B = 2086421688082 (mod 79164837199872), clock 43, endpoint 827060672 + 31381059609 z. -/
def route895 : Chain :=
  ⟨⟨2086421688082, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086421688082 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 221181 (mod 8388608): B = 2087327657746 (mod 79164837199872), clock 43, endpoint 7446778193 + 282429536481 z. -/
def route896 : Chain :=
  ⟨⟨2087327657746, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2087327657746 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 221556 (mod 8388608): B = 2090866601746 (mod 79164837199872), clock 43, endpoint 22378211315 + 847288609443 z. -/
def route897 : Chain :=
  ⟨⟨2090866601746, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090866601746 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 221743 (mod 8388608): B = 2092631355154 (mod 79164837199872), clock 43, endpoint 276507398 + 10460353203 z. -/
def route898 : Chain :=
  ⟨⟨2092631355154, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092631355154 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 221954 (mod 8388608): B = 2094622600978 (mod 79164837199872), clock 43, endpoint 830311526 + 31381059609 z. -/
def route899 : Chain :=
  ⟨⟨2094622600978, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094622600978 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 221988 (mod 8388608): B = 2094943465234 (mod 79164837199872), clock 43, endpoint 22421845334 + 847288609443 z. -/
def route900 : Chain :=
  ⟨⟨2094943465234, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094943465234 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 222055 (mod 8388608): B = 2095575756562 (mod 79164837199872), clock 43, endpoint 92298818 + 3486784401 z. -/
def route901 : Chain :=
  ⟨⟨2095575756562, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2095575756562 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 222441 (mod 8388608): B = 2099218509586 (mod 79164837199872), clock 43, endpoint 832133351 + 31381059609 z. -/
def route902 : Chain :=
  ⟨⟨2099218509586, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099218509586 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 222866 (mod 8388608): B = 2103229312786 (mod 79164837199872), clock 43, endpoint 2501169716 + 94143178827 z. -/
def route903 : Chain :=
  ⟨⟨2103229312786, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2103229312786 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 223646 (mod 8388608): B = 2110590316306 (mod 79164837199872), clock 43, endpoint 7529770361 + 282429536481 z. -/
def route904 : Chain :=
  ⟨⟨2110590316306, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110590316306 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 223684 (mod 8388608): B = 2110948929298 (mod 79164837199872), clock 43, endpoint 67779447779 + 2541865828329 z. -/
def route905 : Chain :=
  ⟨⟨2110948929298, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110948929298 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 223770 (mod 8388608): B = 2111760527122 (mod 79164837199872), clock 43, endpoint 2511315074 + 94143178827 z. -/
def route906 : Chain :=
  ⟨⟨2111760527122, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2111760527122 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 223779 (mod 8388608): B = 2111845461778 (mod 79164837199872), clock 43, endpoint 22602744704 + 847288609443 z. -/
def route907 : Chain :=
  ⟨⟨2111845461778, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2111845461778 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 223832 (mod 8388608): B = 2112345632530 (mod 79164837199872), clock 43, endpoint 7536032651 + 282429536481 z. -/
def route908 : Chain :=
  ⟨⟨2112345632530, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2112345632530 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 224046 (mod 8388608): B = 2114365189906 (mod 79164837199872), clock 43, endpoint 203667416570 + 7625597484987 z. -/
def route909 : Chain :=
  ⟨⟨2114365189906, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2114365189906 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 224065 (mod 8388608): B = 2114544496402 (mod 79164837199872), clock 43, endpoint 7543877348 + 282429536481 z. -/
def route910 : Chain :=
  ⟨⟨2114544496402, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2114544496402 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 224172 (mod 8388608): B = 2115554275090 (mod 79164837199872), clock 43, endpoint 7547479847 + 282429536481 z. -/
def route911 : Chain :=
  ⟨⟨2115554275090, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2115554275090 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 224329 (mod 8388608): B = 2117035912978 (mod 79164837199872), clock 43, endpoint 2517588587 + 94143178827 z. -/
def route912 : Chain :=
  ⟨⟨2117035912978, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117035912978 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 224385 (mod 8388608): B = 2117564395282 (mod 79164837199872), clock 43, endpoint 93267299 + 3486784401 z. -/
def route913 : Chain :=
  ⟨⟨2117564395282, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117564395282 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 224393 (mod 8388608): B = 2117639892754 (mod 79164837199872), clock 43, endpoint 7554920525 + 282429536481 z. -/
def route914 : Chain :=
  ⟨⟨2117639892754, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117639892754 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 224434 (mod 8388608): B = 2118026817298 (mod 79164837199872), clock 43, endpoint 2518766975 + 94143178827 z. -/
def route915 : Chain :=
  ⟨⟨2118026817298, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118026817298 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 224452 (mod 8388608): B = 2118196686610 (mod 79164837199872), clock 43, endpoint 22670720849 + 847288609443 z. -/
def route916 : Chain :=
  ⟨⟨2118196686610, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118196686610 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 224464 (mod 8388608): B = 2118309932818 (mod 79164837199872), clock 43, endpoint 22671932906 + 847288609443 z. -/
def route917 : Chain :=
  ⟨⟨2118309932818, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118309932818 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 224919 (mod 8388608): B = 2122603851538 (mod 79164837199872), clock 43, endpoint 2524210004 + 94143178827 z. -/
def route918 : Chain :=
  ⟨⟨2122603851538, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2122603851538 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 225214 (mod 8388608): B = 2125387820818 (mod 79164837199872), clock 43, endpoint 7582562138 + 282429536481 z. -/
def route919 : Chain :=
  ⟨⟨2125387820818, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125387820818 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 225294 (mod 8388608): B = 2126142795538 (mod 79164837199872), clock 43, endpoint 7585255595 + 282429536481 z. -/
def route920 : Chain :=
  ⟨⟨2126142795538, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126142795538 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 225392 (mod 8388608): B = 2127067639570 (mod 79164837199872), clock 43, endpoint 22765665242 + 847288609443 z. -/
def route921 : Chain :=
  ⟨⟨2127067639570, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127067639570 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 225409 (mod 8388608): B = 2127228071698 (mod 79164837199872), clock 43, endpoint 281078795 + 10460353203 z. -/
def route922 : Chain :=
  ⟨⟨2127228071698, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127228071698 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 225840 (mod 8388608): B = 2131295498002 (mod 79164837199872), clock 43, endpoint 7603638446 + 282429536481 z. -/
def route923 : Chain :=
  ⟨⟨2131295498002, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2131295498002 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 225857 (mod 8388608): B = 2131455930130 (mod 79164837199872), clock 43, endpoint 22812632417 + 847288609443 z. -/
def route924 : Chain :=
  ⟨⟨2131455930130, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2131455930130 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 226059 (mod 8388608): B = 2133362241298 (mod 79164837199872), clock 43, endpoint 281889326 + 10460353203 z. -/
def route925 : Chain :=
  ⟨⟨2133362241298, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2133362241298 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 226216 (mod 8388608): B = 2134843879186 (mod 79164837199872), clock 43, endpoint 22848893093 + 847288609443 z. -/
def route926 : Chain :=
  ⟨⟨2134843879186, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2134843879186 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 227559 (mod 8388608): B = 2147518017298 (mod 79164837199872), clock 43, endpoint 851279348 + 31381059609 z. -/
def route927 : Chain :=
  ⟨⟨2147518017298, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2147518017298 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 227696 (mod 8388608): B = 2148810911506 (mod 79164837199872), clock 43, endpoint 7666126670 + 282429536481 z. -/
def route928 : Chain :=
  ⟨⟨2148810911506, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148810911506 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 227801 (mod 8388608): B = 2149801815826 (mod 79164837199872), clock 43, endpoint 94687184 + 3486784401 z. -/
def route929 : Chain :=
  ⟨⟨2149801815826, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2149801815826 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 227963 (mod 8388608): B = 2151330639634 (mod 79164837199872), clock 43, endpoint 7675116086 + 282429536481 z. -/
def route930 : Chain :=
  ⟨⟨2151330639634, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2151330639634 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 228263 (mod 8388608): B = 2154161794834 (mod 79164837199872), clock 43, endpoint 2561738852 + 94143178827 z. -/
def route931 : Chain :=
  ⟨⟨2154161794834, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154161794834 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 228328 (mod 8388608): B = 2154775211794 (mod 79164837199872), clock 43, endpoint 23062214963 + 847288609443 z. -/
def route932 : Chain :=
  ⟨⟨2154775211794, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154775211794 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 228462 (mod 8388608): B = 2156039794450 (mod 79164837199872), clock 43, endpoint 7691916530 + 282429536481 z. -/
def route933 : Chain :=
  ⟨⟨2156039794450, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156039794450 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 228625 (mod 8388608): B = 2157578055442 (mod 79164837199872), clock 43, endpoint 7697404451 + 282429536481 z. -/
def route934 : Chain :=
  ⟨⟨2157578055442, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2157578055442 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 228818 (mod 8388608): B = 2159399431954 (mod 79164837199872), clock 43, endpoint 2567967473 + 94143178827 z. -/
def route935 : Chain :=
  ⟨⟨2159399431954, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2159399431954 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 228842 (mod 8388608): B = 2159625924370 (mod 79164837199872), clock 43, endpoint 856078940 + 31381059609 z. -/
def route936 : Chain :=
  ⟨⟨2159625924370, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2159625924370 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 229202 (mod 8388608): B = 2163023310610 (mod 79164837199872), clock 43, endpoint 2572277006 + 94143178827 z. -/
def route937 : Chain :=
  ⟨⟨2163023310610, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163023310610 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 229374 (mod 8388608): B = 2164646506258 (mod 79164837199872), clock 43, endpoint 23167865855 + 847288609443 z. -/
def route938 : Chain :=
  ⟨⟨2164646506258, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2164646506258 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 229410 (mod 8388608): B = 2164986244882 (mod 79164837199872), clock 43, endpoint 2574611336 + 94143178827 z. -/
def route939 : Chain :=
  ⟨⟨2164986244882, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2164986244882 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 229635 (mod 8388608): B = 2167109611282 (mod 79164837199872), clock 43, endpoint 7731409358 + 282429536481 z. -/
def route940 : Chain :=
  ⟨⟨2167109611282, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2167109611282 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 229739 (mod 8388608): B = 2168091078418 (mod 79164837199872), clock 43, endpoint 7734910853 + 282429536481 z. -/
def route941 : Chain :=
  ⟨⟨2168091078418, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2168091078418 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 230442 (mod 8388608): B = 2174725418770 (mod 79164837199872), clock 43, endpoint 287354801 + 10460353203 z. -/
def route942 : Chain :=
  ⟨⟨2174725418770, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2174725418770 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 230458 (mod 8388608): B = 2174876413714 (mod 79164837199872), clock 43, endpoint 7759118306 + 282429536481 z. -/
def route943 : Chain :=
  ⟨⟨2174876413714, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2174876413714 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 230852 (mod 8388608): B = 2178594664210 (mod 79164837199872), clock 43, endpoint 7772383586 + 282429536481 z. -/
def route944 : Chain :=
  ⟨⟨2178594664210, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2178594664210 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 231000 (mod 8388608): B = 2179991367442 (mod 79164837199872), clock 43, endpoint 864151832 + 31381059609 z. -/
def route945 : Chain :=
  ⟨⟨2179991367442, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2179991367442 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 231073 (mod 8388608): B = 2180680281874 (mod 79164837199872), clock 43, endpoint 7779824264 + 282429536481 z. -/
def route946 : Chain :=
  ⟨⟨2180680281874, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180680281874 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 231081 (mod 8388608): B = 2180755779346 (mod 79164837199872), clock 43, endpoint 2593364537 + 94143178827 z. -/
def route947 : Chain :=
  ⟨⟨2180755779346, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180755779346 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 231201 (mod 8388608): B = 2181888241426 (mod 79164837199872), clock 43, endpoint 7784133797 + 282429536481 z. -/
def route948 : Chain :=
  ⟨⟨2181888241426, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181888241426 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 231395 (mod 8388608): B = 2183719055122 (mod 79164837199872), clock 43, endpoint 2596888478 + 94143178827 z. -/
def route949 : Chain :=
  ⟨⟨2183719055122, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2183719055122 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 231716 (mod 8388608): B = 2186748391186 (mod 79164837199872), clock 43, endpoint 23404418795 + 847288609443 z. -/
def route950 : Chain :=
  ⟨⟨2186748391186, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2186748391186 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 232234 (mod 8388608): B = 2191636852498 (mod 79164837199872), clock 43, endpoint 7818913073 + 282429536481 z. -/
def route951 : Chain :=
  ⟨⟨2191636852498, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2191636852498 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 232835 (mod 8388608): B = 2197308600082 (mod 79164837199872), clock 43, endpoint 23517443024 + 847288609443 z. -/
def route952 : Chain :=
  ⟨⟨2197308600082, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2197308600082 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 232943 (mod 8388608): B = 2198327815954 (mod 79164837199872), clock 43, endpoint 7842783845 + 282429536481 z. -/
def route953 : Chain :=
  ⟨⟨2198327815954, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2198327815954 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 233002 (mod 8388608): B = 2198884609810 (mod 79164837199872), clock 43, endpoint 2614923425 + 94143178827 z. -/
def route954 : Chain :=
  ⟨⟨2198884609810, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2198884609810 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 233066 (mod 8388608): B = 2199488589586 (mod 79164837199872), clock 43, endpoint 2615641679 + 94143178827 z. -/
def route955 : Chain :=
  ⟨⟨2199488589586, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2199488589586 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 233265 (mod 8388608): B = 2201366589202 (mod 79164837199872), clock 43, endpoint 96958334 + 3486784401 z. -/
def route956 : Chain :=
  ⟨⟨2201366589202, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201366589202 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 233402 (mod 8388608): B = 2202659483410 (mod 79164837199872), clock 43, endpoint 291045836 + 10460353203 z. -/
def route957 : Chain :=
  ⟨⟨2202659483410, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2202659483410 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 234043 (mod 8388608): B = 2208708718354 (mod 79164837199872), clock 43, endpoint 2626606298 + 94143178827 z. -/
def route958 : Chain :=
  ⟨⟨2208708718354, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2208708718354 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 234107 (mod 8388608): B = 2209312698130 (mod 79164837199872), clock 43, endpoint 23645920970 + 847288609443 z. -/
def route959 : Chain :=
  ⟨⟨2209312698130, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209312698130 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 234225 (mod 8388608): B = 2210426285842 (mod 79164837199872), clock 43, endpoint 2628648836 + 94143178827 z. -/
def route960 : Chain :=
  ⟨⟨2210426285842, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210426285842 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 234737 (mod 8388608): B = 2215258124050 (mod 79164837199872), clock 43, endpoint 2634394880 + 94143178827 z. -/
def route961 : Chain :=
  ⟨⟨2215258124050, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2215258124050 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 234840 (mod 8388608): B = 2216230154002 (mod 79164837199872), clock 43, endpoint 2635550822 + 94143178827 z. -/
def route962 : Chain :=
  ⟨⟨2216230154002, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2216230154002 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 234968 (mod 8388608): B = 2217438113554 (mod 79164837199872), clock 43, endpoint 292998593 + 10460353203 z. -/
def route963 : Chain :=
  ⟨⟨2217438113554, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217438113554 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 236084 (mod 8388608): B = 2227970010898 (mod 79164837199872), clock 43, endpoint 23845607207 + 847288609443 z. -/
def route964 : Chain :=
  ⟨⟨2227970010898, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2227970010898 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 236155 (mod 8388608): B = 2228640050962 (mod 79164837199872), clock 43, endpoint 7950926180 + 282429536481 z. -/
def route965 : Chain :=
  ⟨⟨2228640050962, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2228640050962 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 236163 (mod 8388608): B = 2228715548434 (mod 79164837199872), clock 43, endpoint 2650398509 + 94143178827 z. -/
def route966 : Chain :=
  ⟨⟨2228715548434, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2228715548434 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 236276 (mod 8388608): B = 2229781950226 (mod 79164837199872), clock 43, endpoint 214785000938 + 7625597484987 z. -/
def route967 : Chain :=
  ⟨⟨2229781950226, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229781950226 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 236318 (mod 8388608): B = 2230178311954 (mod 79164837199872), clock 43, endpoint 7956414101 + 282429536481 z. -/
def route968 : Chain :=
  ⟨⟨2230178311954, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230178311954 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 236760 (mod 8388608): B = 2234349547282 (mod 79164837199872), clock 43, endpoint 23913886367 + 847288609443 z. -/
def route969 : Chain :=
  ⟨⟨2234349547282, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2234349547282 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 236847 (mod 8388608): B = 2235170582290 (mod 79164837199872), clock 43, endpoint 295341653 + 10460353203 z. -/
def route970 : Chain :=
  ⟨⟨2235170582290, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2235170582290 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 236890 (mod 8388608): B = 2235576381202 (mod 79164837199872), clock 43, endpoint 7975672325 + 282429536481 z. -/
def route971 : Chain :=
  ⟨⟨2235576381202, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2235576381202 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 237102 (mod 8388608): B = 2237577064210 (mod 79164837199872), clock 43, endpoint 71845289894 + 2541865828329 z. -/
def route972 : Chain :=
  ⟨⟨2237577064210, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237577064210 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 237537 (mod 8388608): B = 2241682239250 (mod 79164837199872), clock 43, endpoint 7997455667 + 282429536481 z. -/
def route973 : Chain :=
  ⟨⟨2241682239250, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241682239250 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 237579 (mod 8388608): B = 2242078600978 (mod 79164837199872), clock 43, endpoint 888763304 + 31381059609 z. -/
def route974 : Chain :=
  ⟨⟨2242078600978, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242078600978 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 237641 (mod 8388608): B = 2242663706386 (mod 79164837199872), clock 43, endpoint 8000957162 + 282429536481 z. -/
def route975 : Chain :=
  ⟨⟨2242663706386, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242663706386 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 238019 (mod 8388608): B = 2246230961938 (mod 79164837199872), clock 43, endpoint 72123153749 + 2541865828329 z. -/
def route976 : Chain :=
  ⟨⟨2246230961938, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246230961938 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 238381 (mod 8388608): B = 2249647222546 (mod 79164837199872), clock 43, endpoint 891763517 + 31381059609 z. -/
def route977 : Chain :=
  ⟨⟨2249647222546, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2249647222546 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 238400 (mod 8388608): B = 2249826529042 (mod 79164837199872), clock 43, endpoint 24079534031 + 847288609443 z. -/
def route978 : Chain :=
  ⟨⟨2249826529042, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2249826529042 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 238601 (mod 8388608): B = 2251723403026 (mod 79164837199872), clock 43, endpoint 2677759553 + 94143178827 z. -/
def route979 : Chain :=
  ⟨⟨2251723403026, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2251723403026 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 238754 (mod 8388608): B = 2253167292178 (mod 79164837199872), clock 43, endpoint 72345869057 + 2541865828329 z. -/
def route980 : Chain :=
  ⟨⟨2253167292178, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2253167292178 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 239158 (mod 8388608): B = 2256979914514 (mod 79164837199872), clock 43, endpoint 2684010620 + 94143178827 z. -/
def route981 : Chain :=
  ⟨⟨2256979914514, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256979914514 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 239855 (mod 8388608): B = 2263557631762 (mod 79164837199872), clock 43, endpoint 2691832871 + 94143178827 z. -/
def route982 : Chain :=
  ⟨⟨2263557631762, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2263557631762 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 239915 (mod 8388608): B = 2264123862802 (mod 79164837199872), clock 43, endpoint 897502079 + 31381059609 z. -/
def route983 : Chain :=
  ⟨⟨2264123862802, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2264123862802 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 240375 (mod 8388608): B = 2268464967442 (mod 79164837199872), clock 43, endpoint 2697668696 + 94143178827 z. -/
def route984 : Chain :=
  ⟨⟨2268464967442, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2268464967442 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 240851 (mod 8388608): B = 2272957067026 (mod 79164837199872), clock 43, endpoint 901003574 + 31381059609 z. -/
def route985 : Chain :=
  ⟨⟨2272957067026, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272957067026 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 240878 (mod 8388608): B = 2273211870994 (mod 79164837199872), clock 43, endpoint 8109941204 + 282429536481 z. -/
def route986 : Chain :=
  ⟨⟨2273211870994, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2273211870994 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 240975 (mod 8388608): B = 2274127277842 (mod 79164837199872), clock 43, endpoint 2704402343 + 94143178827 z. -/
def route987 : Chain :=
  ⟨⟨2274127277842, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274127277842 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 241039 (mod 8388608): B = 2274731257618 (mod 79164837199872), clock 43, endpoint 2705120597 + 94143178827 z. -/
def route988 : Chain :=
  ⟨⟨2274731257618, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274731257618 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 241131 (mod 8388608): B = 2275599478546 (mod 79164837199872), clock 43, endpoint 902051030 + 31381059609 z. -/
def route989 : Chain :=
  ⟨⟨2275599478546, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2275599478546 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 241195 (mod 8388608): B = 2276203458322 (mod 79164837199872), clock 43, endpoint 8120614034 + 282429536481 z. -/
def route990 : Chain :=
  ⟨⟨2276203458322, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2276203458322 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 241227 (mod 8388608): B = 2276505448210 (mod 79164837199872), clock 43, endpoint 8121691415 + 282429536481 z. -/
def route991 : Chain :=
  ⟨⟨2276505448210, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2276505448210 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 241278 (mod 8388608): B = 2276986744594 (mod 79164837199872), clock 43, endpoint 24370225481 + 847288609443 z. -/
def route992 : Chain :=
  ⟨⟨2276986744594, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2276986744594 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 241309 (mod 8388608): B = 2277279297298 (mod 79164837199872), clock 43, endpoint 902716913 + 31381059609 z. -/
def route993 : Chain :=
  ⟨⟨2277279297298, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2277279297298 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 241385 (mod 8388608): B = 2277996523282 (mod 79164837199872), clock 43, endpoint 903001223 + 31381059609 z. -/
def route994 : Chain :=
  ⟨⟨2277996523282, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2277996523282 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 241586 (mod 8388608): B = 2279893397266 (mod 79164837199872), clock 43, endpoint 8133778307 + 282429536481 z. -/
def route995 : Chain :=
  ⟨⟨2279893397266, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2279893397266 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 241714 (mod 8388608): B = 2281101356818 (mod 79164837199872), clock 43, endpoint 8138087840 + 282429536481 z. -/
def route996 : Chain :=
  ⟨⟨2281101356818, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2281101356818 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 242013 (mod 8388608): B = 2283923074834 (mod 79164837199872), clock 43, endpoint 2716051547 + 94143178827 z. -/
def route997 : Chain :=
  ⟨⟨2283923074834, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283923074834 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 242532 (mod 8388608): B = 2288820973330 (mod 79164837199872), clock 43, endpoint 24496885343 + 847288609443 z. -/
def route998 : Chain :=
  ⟨⟨2288820973330, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2288820973330 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 242568 (mod 8388608): B = 2289160711954 (mod 79164837199872), clock 43, endpoint 2722280168 + 94143178827 z. -/
def route999 : Chain :=
  ⟨⟨2289160711954, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2289160711954 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 243265 (mod 8388608): B = 2295738429202 (mod 79164837199872), clock 43, endpoint 2730102419 + 94143178827 z. -/
def route1000 : Chain :=
  ⟨⟨2295738429202, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2295738429202 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 243490 (mod 8388608): B = 2297861795602 (mod 79164837199872), clock 43, endpoint 8197882607 + 282429536481 z. -/
def route1001 : Chain :=
  ⟨⟨2297861795602, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297861795602 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 244336 (mod 8388608): B = 2305845653266 (mod 79164837199872), clock 43, endpoint 8226365924 + 282429536481 z. -/
def route1002 : Chain :=
  ⟨⟨2305845653266, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2305845653266 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 244763 (mod 8388608): B = 2309875330834 (mod 79164837199872), clock 43, endpoint 2746914086 + 94143178827 z. -/
def route1003 : Chain :=
  ⟨⟨2309875330834, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309875330834 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 245447 (mod 8388608): B = 2316330364690 (mod 79164837199872), clock 43, endpoint 918196814 + 31381059609 z. -/
def route1004 : Chain :=
  ⟨⟨2316330364690, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2316330364690 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 245458 (mod 8388608): B = 2316434173714 (mod 79164837199872), clock 43, endpoint 2754713891 + 94143178827 z. -/
def route1005 : Chain :=
  ⟨⟨2316434173714, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2316434173714 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 245879 (mod 8388608): B = 2320407228178 (mod 79164837199872), clock 43, endpoint 8278315994 + 282429536481 z. -/
def route1006 : Chain :=
  ⟨⟨2320407228178, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2320407228178 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 246026 (mod 8388608): B = 2321794494226 (mod 79164837199872), clock 43, endpoint 2761088411 + 94143178827 z. -/
def route1007 : Chain :=
  ⟨⟨2321794494226, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321794494226 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 246345 (mod 8388608): B = 2324804955922 (mod 79164837199872), clock 43, endpoint 8294005388 + 282429536481 z. -/
def route1008 : Chain :=
  ⟨⟨2324804955922, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2324804955922 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 246493 (mod 8388608): B = 2326201659154 (mod 79164837199872), clock 43, endpoint 307369937 + 10460353203 z. -/
def route1009 : Chain :=
  ⟨⟨2326201659154, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326201659154 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 246494 (mod 8388608): B = 2326211096338 (mod 79164837199872), clock 43, endpoint 8299021952 + 282429536481 z. -/
def route1010 : Chain :=
  ⟨⟨2326211096338, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326211096338 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 246642 (mod 8388608): B = 2327607799570 (mod 79164837199872), clock 43, endpoint 2768001617 + 94143178827 z. -/
def route1011 : Chain :=
  ⟨⟨2327607799570, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327607799570 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 248041 (mod 8388608): B = 2340810419986 (mod 79164837199872), clock 43, endpoint 2783702234 + 94143178827 z. -/
def route1012 : Chain :=
  ⟨⟨2340810419986, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340810419986 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 248052 (mod 8388608): B = 2340914229010 (mod 79164837199872), clock 43, endpoint 75163293407 + 2541865828329 z. -/
def route1013 : Chain :=
  ⟨⟨2340914229010, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340914229010 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 248275 (mod 8388608): B = 2343018721042 (mod 79164837199872), clock 43, endpoint 25076955179 + 847288609443 z. -/
def route1014 : Chain :=
  ⟨⟨2343018721042, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2343018721042 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 248490 (mod 8388608): B = 2345047715602 (mod 79164837199872), clock 43, endpoint 2788741244 + 94143178827 z. -/
def route1015 : Chain :=
  ⟨⟨2345047715602, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2345047715602 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 248832 (mod 8388608): B = 2348275232530 (mod 79164837199872), clock 43, endpoint 75399644342 + 2541865828329 z. -/
def route1016 : Chain :=
  ⟨⟨2348275232530, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2348275232530 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 249183 (mod 8388608): B = 2351587684114 (mod 79164837199872), clock 43, endpoint 2796518603 + 94143178827 z. -/
def route1017 : Chain :=
  ⟨⟨2351587684114, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2351587684114 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 249906 (mod 8388608): B = 2358410768146 (mod 79164837199872), clock 43, endpoint 8413897934 + 282429536481 z. -/
def route1018 : Chain :=
  ⟨⟨2358410768146, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358410768146 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 250366 (mod 8388608): B = 2362751872786 (mod 79164837199872), clock 43, endpoint 2809795106 + 94143178827 z. -/
def route1019 : Chain :=
  ⟨⟨2362751872786, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2362751872786 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 250712 (mod 8388608): B = 2366017138450 (mod 79164837199872), clock 43, endpoint 25323103568 + 847288609443 z. -/
def route1020 : Chain :=
  ⟨⟨2366017138450, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2366017138450 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 250737 (mod 8388608): B = 2366253068050 (mod 79164837199872), clock 43, endpoint 937986248 + 31381059609 z. -/
def route1021 : Chain :=
  ⟨⟨2366253068050, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2366253068050 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 250958 (mod 8388608): B = 2368338685714 (mod 79164837199872), clock 43, endpoint 2816438969 + 94143178827 z. -/
def route1022 : Chain :=
  ⟨⟨2368338685714, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2368338685714 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 251202 (mod 8388608): B = 2370641358610 (mod 79164837199872), clock 43, endpoint 25372595864 + 847288609443 z. -/
def route1023 : Chain :=
  ⟨⟨2370641358610, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370641358610 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 251921 (mod 8388608): B = 2377426693906 (mod 79164837199872), clock 43, endpoint 942415490 + 31381059609 z. -/
def route1024 : Chain :=
  ⟨⟨2377426693906, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2377426693906 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 252109 (mod 8388608): B = 2379200884498 (mod 79164837199872), clock 43, endpoint 25464207107 + 847288609443 z. -/
def route1025 : Chain :=
  ⟨⟨2379200884498, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2379200884498 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 252156 (mod 8388608): B = 2379644432146 (mod 79164837199872), clock 43, endpoint 76406862944 + 2541865828329 z. -/
def route1026 : Chain :=
  ⟨⟨2379644432146, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2379644432146 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 252819 (mod 8388608): B = 2385901285138 (mod 79164837199872), clock 43, endpoint 8511973472 + 282429536481 z. -/
def route1027 : Chain :=
  ⟨⟨2385901285138, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385901285138 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 252956 (mod 8388608): B = 2387194179346 (mod 79164837199872), clock 43, endpoint 25549758053 + 847288609443 z. -/
def route1028 : Chain :=
  ⟨⟨2387194179346, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2387194179346 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 253151 (mod 8388608): B = 2389034430226 (mod 79164837199872), clock 43, endpoint 2841050441 + 94143178827 z. -/
def route1029 : Chain :=
  ⟨⟨2389034430226, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2389034430226 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 253522 (mod 8388608): B = 2392535625490 (mod 79164837199872), clock 43, endpoint 948404693 + 31381059609 z. -/
def route1030 : Chain :=
  ⟨⟨2392535625490, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392535625490 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 253700 (mod 8388608): B = 2394215444242 (mod 79164837199872), clock 43, endpoint 8541635177 + 282429536481 z. -/
def route1031 : Chain :=
  ⟨⟨2394215444242, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394215444242 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 253735 (mod 8388608): B = 2394545745682 (mod 79164837199872), clock 43, endpoint 8542813565 + 282429536481 z. -/
def route1032 : Chain :=
  ⟨⟨2394545745682, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394545745682 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 254047 (mod 8388608): B = 2397490147090 (mod 79164837199872), clock 43, endpoint 950368673 + 31381059609 z. -/
def route1033 : Chain :=
  ⟨⟨2397490147090, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2397490147090 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 254715 (mod 8388608): B = 2403794186002 (mod 79164837199872), clock 43, endpoint 25727425274 + 847288609443 z. -/
def route1034 : Chain :=
  ⟨⟨2403794186002, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403794186002 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 255116 (mod 8388608): B = 2407578496786 (mod 79164837199872), clock 43, endpoint 8589309383 + 282429536481 z. -/
def route1035 : Chain :=
  ⟨⟨2407578496786, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2407578496786 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 255298 (mod 8388608): B = 2409296064274 (mod 79164837199872), clock 43, endpoint 955048556 + 31381059609 z. -/
def route1036 : Chain :=
  ⟨⟨2409296064274, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2409296064274 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 255379 (mod 8388608): B = 2410060476178 (mod 79164837199872), clock 43, endpoint 2866054709 + 94143178827 z. -/
def route1037 : Chain :=
  ⟨⟨2410060476178, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410060476178 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 255394 (mod 8388608): B = 2410202033938 (mod 79164837199872), clock 43, endpoint 77388022343 + 2541865828329 z. -/
def route1038 : Chain :=
  ⟨⟨2410202033938, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410202033938 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 255967 (mod 8388608): B = 2415609540370 (mod 79164837199872), clock 43, endpoint 8617961042 + 282429536481 z. -/
def route1039 : Chain :=
  ⟨⟨2415609540370, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2415609540370 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 256195 (mod 8388608): B = 2417761218322 (mod 79164837199872), clock 43, endpoint 8625637397 + 282429536481 z. -/
def route1040 : Chain :=
  ⟨⟨2417761218322, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2417761218322 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 256287 (mod 8388608): B = 2418629439250 (mod 79164837199872), clock 43, endpoint 2876244959 + 94143178827 z. -/
def route1041 : Chain :=
  ⟨⟨2418629439250, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2418629439250 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 256320 (mod 8388608): B = 2418940866322 (mod 79164837199872), clock 43, endpoint 2876615309 + 94143178827 z. -/
def route1042 : Chain :=
  ⟨⟨2418940866322, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2418940866322 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 256737 (mod 8388608): B = 2422876172050 (mod 79164837199872), clock 43, endpoint 2881295192 + 94143178827 z. -/
def route1043 : Chain :=
  ⟨⟨2422876172050, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2422876172050 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 256984 (mod 8388608): B = 2425207156498 (mod 79164837199872), clock 43, endpoint 8652201626 + 282429536481 z. -/
def route1044 : Chain :=
  ⟨⟨2425207156498, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2425207156498 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 257103 (mod 8388608): B = 2426330181394 (mod 79164837199872), clock 43, endpoint 8656208147 + 282429536481 z. -/
def route1045 : Chain :=
  ⟨⟨2426330181394, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2426330181394 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 257175 (mod 8388608): B = 2427009658642 (mod 79164837199872), clock 43, endpoint 25975896770 + 847288609443 z. -/
def route1046 : Chain :=
  ⟨⟨2427009658642, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2427009658642 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 257275 (mod 8388608): B = 2427953377042 (mod 79164837199872), clock 43, endpoint 8661999080 + 282429536481 z. -/
def route1047 : Chain :=
  ⟨⟨2427953377042, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2427953377042 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 257560 (mod 8388608): B = 2430642974482 (mod 79164837199872), clock 43, endpoint 321170168 + 10460353203 z. -/
def route1048 : Chain :=
  ⟨⟨2430642974482, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430642974482 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 257631 (mod 8388608): B = 2431313014546 (mod 79164837199872), clock 43, endpoint 963776108 + 31381059609 z. -/
def route1049 : Chain :=
  ⟨⟨2431313014546, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2431313014546 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 257943 (mod 8388608): B = 2434257415954 (mod 79164837199872), clock 43, endpoint 964943273 + 31381059609 z. -/
def route1050 : Chain :=
  ⟨⟨2434257415954, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2434257415954 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 258258 (mod 8388608): B = 2437230128914 (mod 79164837199872), clock 43, endpoint 26085284831 + 847288609443 z. -/
def route1051 : Chain :=
  ⟨⟨2437230128914, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2437230128914 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 258303 (mod 8388608): B = 2437654802194 (mod 79164837199872), clock 43, endpoint 2898870005 + 94143178827 z. -/
def route1052 : Chain :=
  ⟨⟨2437654802194, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2437654802194 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 258539 (mod 8388608): B = 2439881977618 (mod 79164837199872), clock 43, endpoint 8704555715 + 282429536481 z. -/
def route1053 : Chain :=
  ⟨⟨2439881977618, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2439881977618 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 258995 (mod 8388608): B = 2444185333522 (mod 79164837199872), clock 43, endpoint 8719908425 + 282429536481 z. -/
def route1054 : Chain :=
  ⟨⟨2444185333522, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2444185333522 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 259015 (mod 8388608): B = 2444374077202 (mod 79164837199872), clock 43, endpoint 8720581790 + 282429536481 z. -/
def route1055 : Chain :=
  ⟨⟨2444374077202, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2444374077202 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 259188 (mod 8388608): B = 2446006710034 (mod 79164837199872), clock 43, endpoint 78537657530 + 2541865828329 z. -/
def route1056 : Chain :=
  ⟨⟨2446006710034, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2446006710034 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 259549 (mod 8388608): B = 2449413533458 (mod 79164837199872), clock 43, endpoint 8738560622 + 282429536481 z. -/
def route1057 : Chain :=
  ⟨⟨2449413533458, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449413533458 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 259716 (mod 8388608): B = 2450989543186 (mod 79164837199872), clock 43, endpoint 26232549644 + 847288609443 z. -/
def route1058 : Chain :=
  ⟨⟨2450989543186, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2450989543186 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 259800 (mod 8388608): B = 2451782266642 (mod 79164837199872), clock 43, endpoint 2915670449 + 94143178827 z. -/
def route1059 : Chain :=
  ⟨⟨2451782266642, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2451782266642 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 259802 (mod 8388608): B = 2451801141010 (mod 79164837199872), clock 43, endpoint 2915692895 + 94143178827 z. -/
def route1060 : Chain :=
  ⟨⟨2451801141010, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2451801141010 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 259862 (mod 8388608): B = 2452367372050 (mod 79164837199872), clock 43, endpoint 972122087 + 31381059609 z. -/
def route1061 : Chain :=
  ⟨⟨2452367372050, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2452367372050 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 259904 (mod 8388608): B = 2452763733778 (mod 79164837199872), clock 43, endpoint 2916837614 + 94143178827 z. -/
def route1062 : Chain :=
  ⟨⟨2452763733778, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2452763733778 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 259937 (mod 8388608): B = 2453075160850 (mod 79164837199872), clock 43, endpoint 26254871678 + 847288609443 z. -/
def route1063 : Chain :=
  ⟨⟨2453075160850, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2453075160850 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 259966 (mod 8388608): B = 2453348839186 (mod 79164837199872), clock 43, endpoint 8752600271 + 282429536481 z. -/
def route1064 : Chain :=
  ⟨⟨2453348839186, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2453348839186 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 260496 (mod 8388608): B = 2458350546706 (mod 79164837199872), clock 43, endpoint 2923481477 + 94143178827 z. -/
def route1065 : Chain :=
  ⟨⟨2458350546706, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2458350546706 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 260563 (mod 8388608): B = 2458982838034 (mod 79164837199872), clock 43, endpoint 236862905420 + 7625597484987 z. -/
def route1066 : Chain :=
  ⟨⟨2458982838034, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2458982838034 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 260840 (mod 8388608): B = 2461596938002 (mod 79164837199872), clock 43, endpoint 8782026299 + 282429536481 z. -/
def route1067 : Chain :=
  ⟨⟨2461596938002, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461596938002 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 260846 (mod 8388608): B = 2461653561106 (mod 79164837199872), clock 43, endpoint 2927409437 + 94143178827 z. -/
def route1068 : Chain :=
  ⟨⟨2461653561106, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461653561106 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 261266 (mod 8388608): B = 2465617178386 (mod 79164837199872), clock 43, endpoint 2932122989 + 94143178827 z. -/
def route1069 : Chain :=
  ⟨⟨2465617178386, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2465617178386 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 261267 (mod 8388608): B = 2465626615570 (mod 79164837199872), clock 43, endpoint 26389207892 + 847288609443 z. -/
def route1070 : Chain :=
  ⟨⟨2465626615570, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2465626615570 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 262281 (mod 8388608): B = 2475195920146 (mod 79164837199872), clock 43, endpoint 26491626632 + 847288609443 z. -/
def route1071 : Chain :=
  ⟨⟨2475195920146, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2475195920146 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 262644 (mod 8388608): B = 2478621617938 (mod 79164837199872), clock 43, endpoint 26528291327 + 847288609443 z. -/
def route1072 : Chain :=
  ⟨⟨2478621617938, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2478621617938 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 262927 (mod 8388608): B = 2481292341010 (mod 79164837199872), clock 43, endpoint 983587988 + 31381059609 z. -/
def route1073 : Chain :=
  ⟨⟨2481292341010, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2481292341010 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 263247 (mod 8388608): B = 2484312239890 (mod 79164837199872), clock 43, endpoint 2954355239 + 94143178827 z. -/
def route1074 : Chain :=
  ⟨⟨2484312239890, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484312239890 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 263529 (mod 8388608): B = 2486973525778 (mod 79164837199872), clock 43, endpoint 2957520053 + 94143178827 z. -/
def route1075 : Chain :=
  ⟨⟨2486973525778, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2486973525778 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 263679 (mod 8388608): B = 2488389103378 (mod 79164837199872), clock 43, endpoint 79898493494 + 2541865828329 z. -/
def route1076 : Chain :=
  ⟨⟨2488389103378, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488389103378 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 263723 (mod 8388608): B = 2488804339474 (mod 79164837199872), clock 43, endpoint 986565755 + 31381059609 z. -/
def route1077 : Chain :=
  ⟨⟨2488804339474, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488804339474 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 264387 (mod 8388608): B = 2495070629650 (mod 79164837199872), clock 43, endpoint 8901447491 + 282429536481 z. -/
def route1078 : Chain :=
  ⟨⟨2495070629650, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2495070629650 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 264393 (mod 8388608): B = 2495127252754 (mod 79164837199872), clock 43, endpoint 26704948502 + 847288609443 z. -/
def route1079 : Chain :=
  ⟨⟨2495127252754, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2495127252754 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 264397 (mod 8388608): B = 2495165001490 (mod 79164837199872), clock 43, endpoint 989087132 + 31381059609 z. -/
def route1080 : Chain :=
  ⟨⟨2495165001490, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2495165001490 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 264525 (mod 8388608): B = 2496372961042 (mod 79164837199872), clock 43, endpoint 989565968 + 31381059609 z. -/
def route1081 : Chain :=
  ⟨⟨2496372961042, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2496372961042 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 264567 (mod 8388608): B = 2496769322770 (mod 79164837199872), clock 43, endpoint 26722523315 + 847288609443 z. -/
def route1082 : Chain :=
  ⟨⟨2496769322770, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2496769322770 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 265107 (mod 8388608): B = 2501865402130 (mod 79164837199872), clock 43, endpoint 8925688613 + 282429536481 z. -/
def route1083 : Chain :=
  ⟨⟨2501865402130, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2501865402130 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 265143 (mod 8388608): B = 2502205140754 (mod 79164837199872), clock 43, endpoint 8926900670 + 282429536481 z. -/
def route1084 : Chain :=
  ⟨⟨2502205140754, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2502205140754 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 265289 (mod 8388608): B = 2503582969618 (mod 79164837199872), clock 43, endpoint 992424026 + 31381059609 z. -/
def route1085 : Chain :=
  ⟨⟨2503582969618, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2503582969618 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 265327 (mod 8388608): B = 2503941582610 (mod 79164837199872), clock 43, endpoint 992566181 + 31381059609 z. -/
def route1086 : Chain :=
  ⟨⟨2503941582610, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2503941582610 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 265595 (mod 8388608): B = 2506470747922 (mod 79164837199872), clock 43, endpoint 8942118707 + 282429536481 z. -/
def route1087 : Chain :=
  ⟨⟨2506470747922, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2506470747922 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 265860 (mod 8388608): B = 2508971601682 (mod 79164837199872), clock 43, endpoint 80559367067 + 2541865828329 z. -/
def route1088 : Chain :=
  ⟨⟨2508971601682, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2508971601682 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 266116 (mod 8388608): B = 2511387520786 (mod 79164837199872), clock 43, endpoint 8959659851 + 282429536481 z. -/
def route1089 : Chain :=
  ⟨⟨2511387520786, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2511387520786 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 266160 (mod 8388608): B = 2511802756882 (mod 79164837199872), clock 43, endpoint 26883423758 + 847288609443 z. -/
def route1090 : Chain :=
  ⟨⟨2511802756882, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2511802756882 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 266368 (mod 8388608): B = 2513765691154 (mod 79164837199872), clock 43, endpoint 996460472 + 31381059609 z. -/
def route1091 : Chain :=
  ⟨⟨2513765691154, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2513765691154 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 266658 (mod 8388608): B = 2516502474514 (mod 79164837199872), clock 43, endpoint 2992636010 + 94143178827 z. -/
def route1092 : Chain :=
  ⟨⟨2516502474514, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2516502474514 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 266899 (mod 8388608): B = 2518776835858 (mod 79164837199872), clock 43, endpoint 26958066212 + 847288609443 z. -/
def route1093 : Chain :=
  ⟨⟨2518776835858, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2518776835858 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 266995 (mod 8388608): B = 2519682805522 (mod 79164837199872), clock 43, endpoint 998806025 + 31381059609 z. -/
def route1094 : Chain :=
  ⟨⟨2519682805522, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2519682805522 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 267275 (mod 8388608): B = 2522325217042 (mod 79164837199872), clock 43, endpoint 999853481 + 31381059609 z. -/
def route1095 : Chain :=
  ⟨⟨2522325217042, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2522325217042 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 267501 (mod 8388608): B = 2524458020626 (mod 79164837199872), clock 43, endpoint 3002096783 + 94143178827 z. -/
def route1096 : Chain :=
  ⟨⟨2524458020626, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2524458020626 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 267630 (mod 8388608): B = 2525675417362 (mod 79164837199872), clock 43, endpoint 27031900628 + 847288609443 z. -/
def route1097 : Chain :=
  ⟨⟨2525675417362, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2525675417362 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 267822 (mod 8388608): B = 2527487356690 (mod 79164837199872), clock 43, endpoint 9017097842 + 282429536481 z. -/
def route1098 : Chain :=
  ⟨⟨2527487356690, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2527487356690 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 267950 (mod 8388608): B = 2528695316242 (mod 79164837199872), clock 43, endpoint 3007135793 + 94143178827 z. -/
def route1099 : Chain :=
  ⟨⟨2528695316242, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528695316242 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 268039 (mod 8388608): B = 2529535225618 (mod 79164837199872), clock 43, endpoint 1002711539 + 31381059609 z. -/
def route1100 : Chain :=
  ⟨⟨2529535225618, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2529535225618 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 268449 (mod 8388608): B = 2533404471058 (mod 79164837199872), clock 43, endpoint 9038207819 + 282429536481 z. -/
def route1101 : Chain :=
  ⟨⟨2533404471058, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2533404471058 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 268450 (mod 8388608): B = 2533413908242 (mod 79164837199872), clock 43, endpoint 9038241488 + 282429536481 z. -/
def route1102 : Chain :=
  ⟨⟨2533413908242, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2533413908242 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 268590 (mod 8388608): B = 2534735114002 (mod 79164837199872), clock 43, endpoint 9042955040 + 282429536481 z. -/
def route1103 : Chain :=
  ⟨⟨2534735114002, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2534735114002 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 268841 (mod 8388608): B = 2537103847186 (mod 79164837199872), clock 43, endpoint 1005711752 + 31381059609 z. -/
def route1104 : Chain :=
  ⟨⟨2537103847186, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2537103847186 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 268976 (mod 8388608): B = 2538377867026 (mod 79164837199872), clock 43, endpoint 27167852918 + 847288609443 z. -/
def route1105 : Chain :=
  ⟨⟨2538377867026, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2538377867026 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 269163 (mod 8388608): B = 2540142620434 (mod 79164837199872), clock 43, endpoint 27186740795 + 847288609443 z. -/
def route1106 : Chain :=
  ⟨⟨2540142620434, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2540142620434 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 269513 (mod 8388608): B = 2543445634834 (mod 79164837199872), clock 43, endpoint 3024676937 + 94143178827 z. -/
def route1107 : Chain :=
  ⟨⟨2543445634834, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2543445634834 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 269563 (mod 8388608): B = 2543917494034 (mod 79164837199872), clock 43, endpoint 9075714221 + 282429536481 z. -/
def route1108 : Chain :=
  ⟨⟨2543917494034, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2543917494034 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 269721 (mod 8388608): B = 2545408569106 (mod 79164837199872), clock 43, endpoint 3027011267 + 94143178827 z. -/
def route1109 : Chain :=
  ⟨⟨2545408569106, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2545408569106 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 270121 (mod 8388608): B = 2549183442706 (mod 79164837199872), clock 43, endpoint 9094501091 + 282429536481 z. -/
def route1110 : Chain :=
  ⟨⟨2549183442706, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2549183442706 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 271009 (mod 8388608): B = 2557563662098 (mod 79164837199872), clock 43, endpoint 3041466158 + 94143178827 z. -/
def route1111 : Chain :=
  ⟨⟨2557563662098, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557563662098 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 271036 (mod 8388608): B = 2557818466066 (mod 79164837199872), clock 43, endpoint 9125307515 + 282429536481 z. -/
def route1112 : Chain :=
  ⟨⟨2557818466066, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557818466066 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 271415 (mod 8388608): B = 2561395158802 (mod 79164837199872), clock 43, endpoint 338446955 + 10460353203 z. -/
def route1113 : Chain :=
  ⟨⟨2561395158802, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2561395158802 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 271428 (mod 8388608): B = 2561517842194 (mod 79164837199872), clock 43, endpoint 27415516376 + 847288609443 z. -/
def route1114 : Chain :=
  ⟨⟨2561517842194, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2561517842194 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 271687 (mod 8388608): B = 2563962072850 (mod 79164837199872), clock 43, endpoint 9147225530 + 282429536481 z. -/
def route1115 : Chain :=
  ⟨⟨2563962072850, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2563962072850 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 271726 (mod 8388608): B = 2564330123026 (mod 79164837199872), clock 43, endpoint 27445615769 + 847288609443 z. -/
def route1116 : Chain :=
  ⟨⟨2564330123026, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2564330123026 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 271826 (mod 8388608): B = 2565273841426 (mod 79164837199872), clock 43, endpoint 9151905413 + 282429536481 z. -/
def route1117 : Chain :=
  ⟨⟨2565273841426, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2565273841426 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 271984 (mod 8388608): B = 2566764916498 (mod 79164837199872), clock 43, endpoint 3052408331 + 94143178827 z. -/
def route1118 : Chain :=
  ⟨⟨2566764916498, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2566764916498 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 273028 (mod 8388608): B = 2576617336594 (mod 79164837199872), clock 43, endpoint 3064124873 + 94143178827 z. -/
def route1119 : Chain :=
  ⟨⟨2576617336594, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576617336594 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 273065 (mod 8388608): B = 2576966512402 (mod 79164837199872), clock 43, endpoint 3064540115 + 94143178827 z. -/
def route1120 : Chain :=
  ⟨⟨2576966512402, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576966512402 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 273438 (mod 8388608): B = 2580486582034 (mod 79164837199872), clock 43, endpoint 9206178590 + 282429536481 z. -/
def route1121 : Chain :=
  ⟨⟨2580486582034, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2580486582034 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 274071 (mod 8388608): B = 2586460319506 (mod 79164837199872), clock 43, endpoint 27682471730 + 847288609443 z. -/
def route1122 : Chain :=
  ⟨⟨2586460319506, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2586460319506 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 274098 (mod 8388608): B = 2586715123474 (mod 79164837199872), clock 43, endpoint 341792579 + 10460353203 z. -/
def route1123 : Chain :=
  ⟨⟨2586715123474, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2586715123474 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 274302 (mod 8388608): B = 2588640309010 (mod 79164837199872), clock 43, endpoint 27705803807 + 847288609443 z. -/
def route1124 : Chain :=
  ⟨⟨2588640309010, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2588640309010 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 274529 (mod 8388608): B = 2590782549778 (mod 79164837199872), clock 43, endpoint 3080970209 + 94143178827 z. -/
def route1125 : Chain :=
  ⟨⟨2590782549778, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2590782549778 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 274631 (mod 8388608): B = 2591745142546 (mod 79164837199872), clock 43, endpoint 3082114928 + 94143178827 z. -/
def route1126 : Chain :=
  ⟨⟨2591745142546, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2591745142546 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 274909 (mod 8388608): B = 2594368679698 (mod 79164837199872), clock 43, endpoint 3085234850 + 94143178827 z. -/
def route1127 : Chain :=
  ⟨⟨2594368679698, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2594368679698 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 275063 (mod 8388608): B = 2595822006034 (mod 79164837199872), clock 43, endpoint 9260889455 + 282429536481 z. -/
def route1128 : Chain :=
  ⟨⟨2595822006034, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2595822006034 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 275293 (mod 8388608): B = 2597992558354 (mod 79164837199872), clock 43, endpoint 3089544383 + 94143178827 z. -/
def route1129 : Chain :=
  ⟨⟨2597992558354, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2597992558354 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 275468 (mod 8388608): B = 2599644065554 (mod 79164837199872), clock 43, endpoint 83470725767 + 2541865828329 z. -/
def route1130 : Chain :=
  ⟨⟨2599644065554, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2599644065554 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 275559 (mod 8388608): B = 2600502849298 (mod 79164837199872), clock 43, endpoint 343614404 + 10460353203 z. -/
def route1131 : Chain :=
  ⟨⟨2600502849298, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2600502849298 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 275672 (mod 8388608): B = 2601569251090 (mod 79164837199872), clock 43, endpoint 27844180211 + 847288609443 z. -/
def route1132 : Chain :=
  ⟨⟨2601569251090, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2601569251090 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 275710 (mod 8388608): B = 2601927864082 (mod 79164837199872), clock 43, endpoint 27848018387 + 847288609443 z. -/
def route1133 : Chain :=
  ⟨⟨2601927864082, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2601927864082 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 275883 (mod 8388608): B = 2603560496914 (mod 79164837199872), clock 43, endpoint 3096165800 + 94143178827 z. -/
def route1134 : Chain :=
  ⟨⟨2603560496914, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2603560496914 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 275913 (mod 8388608): B = 2603843612434 (mod 79164837199872), clock 43, endpoint 1032167495 + 31381059609 z. -/
def route1135 : Chain :=
  ⟨⟨2603843612434, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2603843612434 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 275950 (mod 8388608): B = 2604192788242 (mod 79164837199872), clock 43, endpoint 27872259509 + 847288609443 z. -/
def route1136 : Chain :=
  ⟨⟨2604192788242, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2604192788242 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 276108 (mod 8388608): B = 2605683863314 (mod 79164837199872), clock 43, endpoint 9296072750 + 282429536481 z. -/
def route1137 : Chain :=
  ⟨⟨2605683863314, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2605683863314 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 276317 (mod 8388608): B = 2607656234770 (mod 79164837199872), clock 43, endpoint 9303109409 + 282429536481 z. -/
def route1138 : Chain :=
  ⟨⟨2607656234770, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2607656234770 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 276353 (mod 8388608): B = 2607995973394 (mod 79164837199872), clock 43, endpoint 9304321466 + 282429536481 z. -/
def route1139 : Chain :=
  ⟨⟨2607995973394, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2607995973394 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 276432 (mod 8388608): B = 2608741510930 (mod 79164837199872), clock 43, endpoint 9306981254 + 282429536481 z. -/
def route1140 : Chain :=
  ⟨⟨2608741510930, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2608741510930 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 277052 (mod 8388608): B = 2614592565010 (mod 79164837199872), clock 43, endpoint 27983566658 + 847288609443 z. -/
def route1141 : Chain :=
  ⟨⟨2614592565010, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614592565010 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 277136 (mod 8388608): B = 2615385288466 (mod 79164837199872), clock 43, endpoint 3110227895 + 94143178827 z. -/
def route1142 : Chain :=
  ⟨⟨2615385288466, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2615385288466 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 277486 (mod 8388608): B = 2618688302866 (mod 79164837199872), clock 43, endpoint 3114155855 + 94143178827 z. -/
def route1143 : Chain :=
  ⟨⟨2618688302866, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2618688302866 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 277995 (mod 8388608): B = 2623491829522 (mod 79164837199872), clock 43, endpoint 1039956077 + 31381059609 z. -/
def route1144 : Chain :=
  ⟨⟨2623491829522, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623491829522 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 278138 (mod 8388608): B = 2624841346834 (mod 79164837199872), clock 43, endpoint 1040491028 + 31381059609 z. -/
def route1145 : Chain :=
  ⟨⟨2624841346834, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2624841346834 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 278512 (mod 8388608): B = 2628370853650 (mod 79164837199872), clock 43, endpoint 84393100442 + 2541865828329 z. -/
def route1146 : Chain :=
  ⟨⟨2628370853650, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2628370853650 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 278563 (mod 8388608): B = 2628852150034 (mod 79164837199872), clock 43, endpoint 3126242747 + 94143178827 z. -/
def route1147 : Chain :=
  ⟨⟨2628852150034, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2628852150034 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 278770 (mod 8388608): B = 2630805647122 (mod 79164837199872), clock 43, endpoint 28157092688 + 847288609443 z. -/
def route1148 : Chain :=
  ⟨⟨2630805647122, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2630805647122 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 278995 (mod 8388608): B = 2632929013522 (mod 79164837199872), clock 43, endpoint 28179818738 + 847288609443 z. -/
def route1149 : Chain :=
  ⟨⟨2632929013522, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632929013522 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 279074 (mod 8388608): B = 2633674551058 (mod 79164837199872), clock 43, endpoint 1043992523 + 31381059609 z. -/
def route1150 : Chain :=
  ⟨⟨2633674551058, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2633674551058 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 279332 (mod 8388608): B = 2636109344530 (mod 79164837199872), clock 43, endpoint 84641571938 + 2541865828329 z. -/
def route1151 : Chain :=
  ⟨⟨2636109344530, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2636109344530 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 279736 (mod 8388608): B = 2639921966866 (mod 79164837199872), clock 43, endpoint 1046469008 + 31381059609 z. -/
def route1152 : Chain :=
  ⟨⟨2639921966866, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2639921966866 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 280273 (mod 8388608): B = 2644989734674 (mod 79164837199872), clock 43, endpoint 9436300904 + 282429536481 z. -/
def route1153 : Chain :=
  ⟨⟨2644989734674, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2644989734674 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 280406 (mod 8388608): B = 2646244880146 (mod 79164837199872), clock 43, endpoint 28322336333 + 847288609443 z. -/
def route1154 : Chain :=
  ⟨⟨2646244880146, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2646244880146 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 280408 (mod 8388608): B = 2646263754514 (mod 79164837199872), clock 43, endpoint 3146948705 + 94143178827 z. -/
def route1155 : Chain :=
  ⟨⟨2646263754514, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2646263754514 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 280573 (mod 8388608): B = 2647820889874 (mod 79164837199872), clock 43, endpoint 1049600153 + 31381059609 z. -/
def route1156 : Chain :=
  ⟨⟨2647820889874, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2647820889874 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 280774 (mod 8388608): B = 2649717763858 (mod 79164837199872), clock 43, endpoint 9453168686 + 282429536481 z. -/
def route1157 : Chain :=
  ⟨⟨2649717763858, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2649717763858 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 280861 (mod 8388608): B = 2650538798866 (mod 79164837199872), clock 43, endpoint 3152032607 + 94143178827 z. -/
def route1158 : Chain :=
  ⟨⟨2650538798866, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650538798866 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 280898 (mod 8388608): B = 2650887974674 (mod 79164837199872), clock 43, endpoint 3152447849 + 94143178827 z. -/
def route1159 : Chain :=
  ⟨⟨2650887974674, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650887974674 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 282034 (mod 8388608): B = 2661608615698 (mod 79164837199872), clock 43, endpoint 1055065628 + 31381059609 z. -/
def route1160 : Chain :=
  ⟨⟨2661608615698, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2661608615698 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 282497 (mod 8388608): B = 2665978031890 (mod 79164837199872), clock 43, endpoint 3170393012 + 94143178827 z. -/
def route1161 : Chain :=
  ⟨⟨2665978031890, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2665978031890 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 282512 (mod 8388608): B = 2666119589650 (mod 79164837199872), clock 43, endpoint 85605156524 + 2541865828329 z. -/
def route1162 : Chain :=
  ⟨⟨2666119589650, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2666119589650 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 282756 (mod 8388608): B = 2668422262546 (mod 79164837199872), clock 43, endpoint 9519899105 + 282429536481 z. -/
def route1163 : Chain :=
  ⟨⟨2668422262546, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668422262546 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 282913 (mod 8388608): B = 2669903900434 (mod 79164837199872), clock 43, endpoint 28575555050 + 847288609443 z. -/
def route1164 : Chain :=
  ⟨⟨2669903900434, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2669903900434 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 283581 (mod 8388608): B = 2676207939346 (mod 79164837199872), clock 43, endpoint 3182558465 + 94143178827 z. -/
def route1165 : Chain :=
  ⟨⟨2676207939346, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676207939346 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 283678 (mod 8388608): B = 2677123346194 (mod 79164837199872), clock 43, endpoint 28652823623 + 847288609443 z. -/
def route1166 : Chain :=
  ⟨⟨2677123346194, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677123346194 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 283788 (mod 8388608): B = 2678161436434 (mod 79164837199872), clock 43, endpoint 85991802410 + 2541865828329 z. -/
def route1167 : Chain :=
  ⟨⟨2678161436434, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2678161436434 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 284102 (mod 8388608): B = 2681124712210 (mod 79164837199872), clock 43, endpoint 9565216535 + 282429536481 z. -/
def route1168 : Chain :=
  ⟨⟨2681124712210, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2681124712210 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 284367 (mod 8388608): B = 2683625565970 (mod 79164837199872), clock 43, endpoint 1063793180 + 31381059609 z. -/
def route1169 : Chain :=
  ⟨⟨2683625565970, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2683625565970 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 284450 (mod 8388608): B = 2684408852242 (mod 79164837199872), clock 43, endpoint 3192311027 + 94143178827 z. -/
def route1170 : Chain :=
  ⟨⟨2684408852242, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2684408852242 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 284502 (mod 8388608): B = 2684899585810 (mod 79164837199872), clock 43, endpoint 28736051474 + 847288609443 z. -/
def route1171 : Chain :=
  ⟨⟨2684899585810, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2684899585810 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 284926 (mod 8388608): B = 2688900951826 (mod 79164837199872), clock 43, endpoint 9592959152 + 282429536481 z. -/
def route1172 : Chain :=
  ⟨⟨2688900951826, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2688900951826 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 285332 (mod 8388608): B = 2692732448530 (mod 79164837199872), clock 43, endpoint 9606628451 + 282429536481 z. -/
def route1173 : Chain :=
  ⟨⟨2692732448530, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2692732448530 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 285367 (mod 8388608): B = 2693062749970 (mod 79164837199872), clock 43, endpoint 86470261553 + 2541865828329 z. -/
def route1174 : Chain :=
  ⟨⟨2693062749970, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2693062749970 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 285372 (mod 8388608): B = 2693109935890 (mod 79164837199872), clock 43, endpoint 28823925539 + 847288609443 z. -/
def route1175 : Chain :=
  ⟨⟨2693109935890, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2693109935890 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 285680 (mod 8388608): B = 2696016588562 (mod 79164837199872), clock 43, endpoint 9618344993 + 282429536481 z. -/
def route1176 : Chain :=
  ⟨⟨2696016588562, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2696016588562 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 285874 (mod 8388608): B = 2697847402258 (mod 79164837199872), clock 43, endpoint 3208292210 + 94143178827 z. -/
def route1177 : Chain :=
  ⟨⟨2697847402258, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2697847402258 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 285898 (mod 8388608): B = 2698073894674 (mod 79164837199872), clock 43, endpoint 1069520519 + 31381059609 z. -/
def route1178 : Chain :=
  ⟨⟨2698073894674, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2698073894674 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 286753 (mod 8388608): B = 2706142686994 (mod 79164837199872), clock 43, endpoint 28963412993 + 847288609443 z. -/
def route1179 : Chain :=
  ⟨⟨2706142686994, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2706142686994 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 286918 (mod 8388608): B = 2707699822354 (mod 79164837199872), clock 43, endpoint 3220008752 + 94143178827 z. -/
def route1180 : Chain :=
  ⟨⟨2707699822354, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707699822354 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 287043 (mod 8388608): B = 2708879470354 (mod 79164837199872), clock 43, endpoint 28992704348 + 847288609443 z. -/
def route1181 : Chain :=
  ⟨⟨2708879470354, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2708879470354 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 287108 (mod 8388608): B = 2709492887314 (mod 79164837199872), clock 43, endpoint 9666423218 + 282429536481 z. -/
def route1182 : Chain :=
  ⟨⟨2709492887314, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2709492887314 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 287324 (mod 8388608): B = 2711531319058 (mod 79164837199872), clock 43, endpoint 1074855062 + 31381059609 z. -/
def route1183 : Chain :=
  ⟨⟨2711531319058, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2711531319058 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 287600 (mod 8388608): B = 2714135981842 (mod 79164837199872), clock 43, endpoint 29048963951 + 847288609443 z. -/
def route1184 : Chain :=
  ⟨⟨2714135981842, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714135981842 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 287677 (mod 8388608): B = 2714862645010 (mod 79164837199872), clock 43, endpoint 1076175605 + 31381059609 z. -/
def route1185 : Chain :=
  ⟨⟨2714862645010, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714862645010 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 287735 (mod 8388608): B = 2715410001682 (mod 79164837199872), clock 43, endpoint 9687533195 + 282429536481 z. -/
def route1186 : Chain :=
  ⟨⟨2715410001682, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715410001682 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 287804 (mod 8388608): B = 2716061167378 (mod 79164837199872), clock 43, endpoint 9689856302 + 282429536481 z. -/
def route1187 : Chain :=
  ⟨⟨2716061167378, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2716061167378 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 287856 (mod 8388608): B = 2716551900946 (mod 79164837199872), clock 43, endpoint 29074821149 + 847288609443 z. -/
def route1188 : Chain :=
  ⟨⟨2716551900946, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2716551900946 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 287999 (mod 8388608): B = 2717901418258 (mod 79164837199872), clock 43, endpoint 3232140536 + 94143178827 z. -/
def route1189 : Chain :=
  ⟨⟨2717901418258, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2717901418258 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 288063 (mod 8388608): B = 2718505398034 (mod 79164837199872), clock 43, endpoint 9698576372 + 282429536481 z. -/
def route1190 : Chain :=
  ⟨⟨2718505398034, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2718505398034 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 288187 (mod 8388608): B = 2719675608850 (mod 79164837199872), clock 43, endpoint 9702751232 + 282429536481 z. -/
def route1191 : Chain :=
  ⟨⟨2719675608850, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2719675608850 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 288578 (mod 8388608): B = 2723365547794 (mod 79164837199872), clock 43, endpoint 1079546168 + 31381059609 z. -/
def route1192 : Chain :=
  ⟨⟨2723365547794, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2723365547794 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 289508 (mod 8388608): B = 2732142128914 (mod 79164837199872), clock 43, endpoint 29241680867 + 847288609443 z. -/
def route1193 : Chain :=
  ⟨⟨2732142128914, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2732142128914 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 289616 (mod 8388608): B = 2733161344786 (mod 79164837199872), clock 43, endpoint 9750863126 + 282429536481 z. -/
def route1194 : Chain :=
  ⟨⟨2733161344786, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2733161344786 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 290055 (mod 8388608): B = 2737304268562 (mod 79164837199872), clock 43, endpoint 3255214493 + 94143178827 z. -/
def route1195 : Chain :=
  ⟨⟨2737304268562, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2737304268562 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 290067 (mod 8388608): B = 2737417514770 (mod 79164837199872), clock 43, endpoint 9766047494 + 282429536481 z. -/
def route1196 : Chain :=
  ⟨⟨2737417514770, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2737417514770 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 290322 (mod 8388608): B = 2739823996690 (mod 79164837199872), clock 43, endpoint 1086070322 + 31381059609 z. -/
def route1197 : Chain :=
  ⟨⟨2739823996690, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2739823996690 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 290577 (mod 8388608): B = 2742230478610 (mod 79164837199872), clock 43, endpoint 9783218288 + 282429536481 z. -/
def route1198 : Chain :=
  ⟨⟨2742230478610, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2742230478610 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 290786 (mod 8388608): B = 2744202850066 (mod 79164837199872), clock 43, endpoint 9790254947 + 282429536481 z. -/
def route1199 : Chain :=
  ⟨⟨2744202850066, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2744202850066 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 290832 (mod 8388608): B = 2744636960530 (mod 79164837199872), clock 43, endpoint 9791803685 + 282429536481 z. -/
def route1200 : Chain :=
  ⟨⟨2744636960530, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2744636960530 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 290884 (mod 8388608): B = 2745127694098 (mod 79164837199872), clock 43, endpoint 29380663298 + 847288609443 z. -/
def route1201 : Chain :=
  ⟨⟨2745127694098, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2745127694098 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 291095 (mod 8388608): B = 2747118939922 (mod 79164837199872), clock 43, endpoint 3266886143 + 94143178827 z. -/
def route1202 : Chain :=
  ⟨⟨2747118939922, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2747118939922 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 291602 (mod 8388608): B = 2751903592210 (mod 79164837199872), clock 43, endpoint 9817728221 + 282429536481 z. -/
def route1203 : Chain :=
  ⟨⟨2751903592210, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751903592210 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 291710 (mod 8388608): B = 2752922808082 (mod 79164837199872), clock 43, endpoint 1091262710 + 31381059609 z. -/
def route1204 : Chain :=
  ⟨⟨2752922808082, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2752922808082 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 291998 (mod 8388608): B = 2755640717074 (mod 79164837199872), clock 43, endpoint 29493182504 + 847288609443 z. -/
def route1205 : Chain :=
  ⟨⟨2755640717074, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2755640717074 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 292209 (mod 8388608): B = 2757631962898 (mod 79164837199872), clock 43, endpoint 3279388277 + 94143178827 z. -/
def route1206 : Chain :=
  ⟨⟨2757631962898, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2757631962898 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 292306 (mod 8388608): B = 2758547369746 (mod 79164837199872), clock 43, endpoint 9841430648 + 282429536481 z. -/
def route1207 : Chain :=
  ⟨⟨2758547369746, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2758547369746 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 292574 (mod 8388608): B = 2761076535058 (mod 79164837199872), clock 43, endpoint 29551361195 + 847288609443 z. -/
def route1208 : Chain :=
  ⟨⟨2761076535058, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2761076535058 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 292590 (mod 8388608): B = 2761227530002 (mod 79164837199872), clock 43, endpoint 29552977271 + 847288609443 z. -/
def route1209 : Chain :=
  ⟨⟨2761227530002, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2761227530002 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 292592 (mod 8388608): B = 2761246404370 (mod 79164837199872), clock 43, endpoint 3283686587 + 94143178827 z. -/
def route1210 : Chain :=
  ⟨⟨2761246404370, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2761246404370 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 292990 (mod 8388608): B = 2765002403602 (mod 79164837199872), clock 43, endpoint 88780137419 + 2541865828329 z. -/
def route1211 : Chain :=
  ⟨⟨2765002403602, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2765002403602 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 292999 (mod 8388608): B = 2765087338258 (mod 79164837199872), clock 43, endpoint 1096084748 + 31381059609 z. -/
def route1212 : Chain :=
  ⟨⟨2765087338258, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2765087338258 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 293080 (mod 8388608): B = 2765851750162 (mod 79164837199872), clock 43, endpoint 3289163285 + 94143178827 z. -/
def route1213 : Chain :=
  ⟨⟨2765851750162, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2765851750162 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 293209 (mod 8388608): B = 2767069146898 (mod 79164837199872), clock 43, endpoint 1096870340 + 31381059609 z. -/
def route1214 : Chain :=
  ⟨⟨2767069146898, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767069146898 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 293393 (mod 8388608): B = 2768805588754 (mod 79164837199872), clock 43, endpoint 3292676003 + 94143178827 z. -/
def route1215 : Chain :=
  ⟨⟨2768805588754, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2768805588754 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 293409 (mod 8388608): B = 2768956583698 (mod 79164837199872), clock 43, endpoint 9878566700 + 282429536481 z. -/
def route1216 : Chain :=
  ⟨⟨2768956583698, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2768956583698 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 293497 (mod 8388608): B = 2769787055890 (mod 79164837199872), clock 43, endpoint 121994192 + 3486784401 z. -/
def route1217 : Chain :=
  ⟨⟨2769787055890, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2769787055890 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 293871 (mod 8388608): B = 2773316562706 (mod 79164837199872), clock 43, endpoint 1099346825 + 31381059609 z. -/
def route1218 : Chain :=
  ⟨⟨2773316562706, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2773316562706 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 294263 (mod 8388608): B = 2777015938834 (mod 79164837199872), clock 43, endpoint 3302439788 + 94143178827 z. -/
def route1219 : Chain :=
  ⟨⟨2777015938834, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2777015938834 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 294751 (mod 8388608): B = 2781621284626 (mod 79164837199872), clock 43, endpoint 3307916486 + 94143178827 z. -/
def route1220 : Chain :=
  ⟨⟨2781621284626, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2781621284626 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 295021 (mod 8388608): B = 2784169324306 (mod 79164837199872), clock 43, endpoint 1103648876 + 31381059609 z. -/
def route1221 : Chain :=
  ⟨⟨2784169324306, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2784169324306 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 295393 (mod 8388608): B = 2787679956754 (mod 79164837199872), clock 43, endpoint 89508280115 + 2541865828329 z. -/
def route1222 : Chain :=
  ⟨⟨2787679956754, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2787679956754 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 295622 (mod 8388608): B = 2789841071890 (mod 79164837199872), clock 43, endpoint 3317691494 + 94143178827 z. -/
def route1223 : Chain :=
  ⟨⟨2789841071890, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2789841071890 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 295760 (mod 8388608): B = 2791143403282 (mod 79164837199872), clock 43, endpoint 3319240232 + 94143178827 z. -/
def route1224 : Chain :=
  ⟨⟨2791143403282, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2791143403282 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 296379 (mod 8388608): B = 2796985020178 (mod 79164837199872), clock 43, endpoint 9978561326 + 282429536481 z. -/
def route1225 : Chain :=
  ⟨⟨2796985020178, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796985020178 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 296647 (mod 8388608): B = 2799514185490 (mod 79164837199872), clock 43, endpoint 9987584411 + 282429536481 z. -/
def route1226 : Chain :=
  ⟨⟨2799514185490, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2799514185490 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 296686 (mod 8388608): B = 2799882235666 (mod 79164837199872), clock 43, endpoint 29966692412 + 847288609443 z. -/
def route1227 : Chain :=
  ⟨⟨2799882235666, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2799882235666 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 296733 (mod 8388608): B = 2800325783314 (mod 79164837199872), clock 43, endpoint 29971439633 + 847288609443 z. -/
def route1228 : Chain :=
  ⟨⟨2800325783314, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2800325783314 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 297360 (mod 8388608): B = 2806242897682 (mod 79164837199872), clock 43, endpoint 30034769564 + 847288609443 z. -/
def route1229 : Chain :=
  ⟨⟨2806242897682, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2806242897682 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 297455 (mod 8388608): B = 2807139430162 (mod 79164837199872), clock 43, endpoint 1112754260 + 31381059609 z. -/
def route1230 : Chain :=
  ⟨⟨2807139430162, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2807139430162 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 297713 (mod 8388608): B = 2809574223634 (mod 79164837199872), clock 43, endpoint 3341158247 + 94143178827 z. -/
def route1231 : Chain :=
  ⟨⟨2809574223634, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809574223634 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 297726 (mod 8388608): B = 2809696907026 (mod 79164837199872), clock 43, endpoint 10023912425 + 282429536481 z. -/
def route1232 : Chain :=
  ⟨⟨2809696907026, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809696907026 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 298025 (mod 8388608): B = 2812518625042 (mod 79164837199872), clock 43, endpoint 3344659742 + 94143178827 z. -/
def route1233 : Chain :=
  ⟨⟨2812518625042, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2812518625042 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 298057 (mod 8388608): B = 2812820614930 (mod 79164837199872), clock 43, endpoint 30105169823 + 847288609443 z. -/
def route1234 : Chain :=
  ⟨⟨2812820614930, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2812820614930 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 298130 (mod 8388608): B = 2813509529362 (mod 79164837199872), clock 43, endpoint 3345838130 + 94143178827 z. -/
def route1235 : Chain :=
  ⟨⟨2813509529362, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2813509529362 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 298248 (mod 8388608): B = 2814623117074 (mod 79164837199872), clock 43, endpoint 10041487238 + 282429536481 z. -/
def route1236 : Chain :=
  ⟨⟨2814623117074, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2814623117074 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 298318 (mod 8388608): B = 2815283719954 (mod 79164837199872), clock 43, endpoint 10043844014 + 282429536481 z. -/
def route1237 : Chain :=
  ⟨⟨2815283719954, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2815283719954 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 298352 (mod 8388608): B = 2815604584210 (mod 79164837199872), clock 43, endpoint 10044988733 + 282429536481 z. -/
def route1238 : Chain :=
  ⟨⟨2815604584210, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2815604584210 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 298510 (mod 8388608): B = 2817095659282 (mod 79164837199872), clock 43, endpoint 3350102771 + 94143178827 z. -/
def route1239 : Chain :=
  ⟨⟨2817095659282, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2817095659282 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 298685 (mod 8388608): B = 2818747166482 (mod 79164837199872), clock 43, endpoint 3352066751 + 94143178827 z. -/
def route1240 : Chain :=
  ⟨⟨2818747166482, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2818747166482 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 298711 (mod 8388608): B = 2818992533266 (mod 79164837199872), clock 43, endpoint 10057075625 + 282429536481 z. -/
def route1241 : Chain :=
  ⟨⟨2818992533266, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2818992533266 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 300023 (mod 8388608): B = 2831374118674 (mod 79164837199872), clock 43, endpoint 10101248336 + 282429536481 z. -/
def route1242 : Chain :=
  ⟨⟨2831374118674, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2831374118674 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 300177 (mod 8388608): B = 2832827445010 (mod 79164837199872), clock 43, endpoint 10106433242 + 282429536481 z. -/
def route1243 : Chain :=
  ⟨⟨2832827445010, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2832827445010 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 300894 (mod 8388608): B = 2839593905938 (mod 79164837199872), clock 43, endpoint 30391720076 + 847288609443 z. -/
def route1244 : Chain :=
  ⟨⟨2839593905938, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839593905938 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 300948 (mod 8388608): B = 2840103513874 (mod 79164837199872), clock 43, endpoint 30397174328 + 847288609443 z. -/
def route1245 : Chain :=
  ⟨⟨2840103513874, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2840103513874 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 301311 (mod 8388608): B = 2843529211666 (mod 79164837199872), clock 43, endpoint 10144613009 + 282429536481 z. -/
def route1246 : Chain :=
  ⟨⟨2843529211666, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2843529211666 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 301326 (mod 8388608): B = 2843670769426 (mod 79164837199872), clock 43, endpoint 10145118032 + 282429536481 z. -/
def route1247 : Chain :=
  ⟨⟨2843670769426, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2843670769426 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 301903 (mod 8388608): B = 2849116024594 (mod 79164837199872), clock 43, endpoint 10164544598 + 282429536481 z. -/
def route1248 : Chain :=
  ⟨⟨2849116024594, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2849116024594 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 302271 (mod 8388608): B = 2852588908306 (mod 79164837199872), clock 43, endpoint 3392311502 + 94143178827 z. -/
def route1249 : Chain :=
  ⟨⟨2852588908306, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852588908306 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 302739 (mod 8388608): B = 2857005510418 (mod 79164837199872), clock 43, endpoint 10192691234 + 282429536481 z. -/
def route1250 : Chain :=
  ⟨⟨2857005510418, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2857005510418 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 302806 (mod 8388608): B = 2857637801746 (mod 79164837199872), clock 43, endpoint 30584841011 + 847288609443 z. -/
def route1251 : Chain :=
  ⟨⟨2857637801746, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2857637801746 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 302955 (mod 8388608): B = 2859043942162 (mod 79164837199872), clock 43, endpoint 1133329286 + 31381059609 z. -/
def route1252 : Chain :=
  ⟨⟨2859043942162, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2859043942162 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 303279 (mod 8388608): B = 2862101589778 (mod 79164837199872), clock 43, endpoint 1134541343 + 31381059609 z. -/
def route1253 : Chain :=
  ⟨⟨2862101589778, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2862101589778 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 303547 (mod 8388608): B = 2864630755090 (mod 79164837199872), clock 43, endpoint 1135543907 + 31381059609 z. -/
def route1254 : Chain :=
  ⟨⟨2864630755090, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2864630755090 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 303594 (mod 8388608): B = 2865074302738 (mod 79164837199872), clock 43, endpoint 1135719731 + 31381059609 z. -/
def route1255 : Chain :=
  ⟨⟨2865074302738, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2865074302738 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 303894 (mod 8388608): B = 2867905457938 (mod 79164837199872), clock 43, endpoint 1136842004 + 31381059609 z. -/
def route1256 : Chain :=
  ⟨⟨2867905457938, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2867905457938 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 303922 (mod 8388608): B = 2868169699090 (mod 79164837199872), clock 43, endpoint 10232520743 + 282429536481 z. -/
def route1257 : Chain :=
  ⟨⟨2868169699090, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2868169699090 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 304286 (mod 8388608): B = 2871604834066 (mod 79164837199872), clock 43, endpoint 276608951345 + 7625597484987 z. -/
def route1258 : Chain :=
  ⟨⟨2871604834066, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871604834066 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 304499 (mod 8388608): B = 2873614954258 (mod 79164837199872), clock 43, endpoint 3417315770 + 94143178827 z. -/
def route1259 : Chain :=
  ⟨⟨2873614954258, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2873614954258 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 304531 (mod 8388608): B = 2873916944146 (mod 79164837199872), clock 43, endpoint 30759074075 + 847288609443 z. -/
def route1260 : Chain :=
  ⟨⟨2873916944146, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2873916944146 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 304873 (mod 8388608): B = 2877144461074 (mod 79164837199872), clock 43, endpoint 380168120 + 10460353203 z. -/
def route1261 : Chain :=
  ⟨⟨2877144461074, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2877144461074 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 304925 (mod 8388608): B = 2877635194642 (mod 79164837199872), clock 43, endpoint 30798869915 + 847288609443 z. -/
def route1262 : Chain :=
  ⟨⟨2877635194642, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2877635194642 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 304966 (mod 8388608): B = 2878022119186 (mod 79164837199872), clock 43, endpoint 10267670369 + 282429536481 z. -/
def route1263 : Chain :=
  ⟨⟨2878022119186, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2878022119186 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 305155 (mod 8388608): B = 2879805746962 (mod 79164837199872), clock 43, endpoint 10274033663 + 282429536481 z. -/
def route1264 : Chain :=
  ⟨⟨2879805746962, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2879805746962 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 305199 (mod 8388608): B = 2880220983058 (mod 79164837199872), clock 43, endpoint 30826545212 + 847288609443 z. -/
def route1265 : Chain :=
  ⟨⟨2880220983058, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2880220983058 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 305323 (mod 8388608): B = 2881391193874 (mod 79164837199872), clock 43, endpoint 1142187770 + 31381059609 z. -/
def route1266 : Chain :=
  ⟨⟨2881391193874, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2881391193874 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 306428 (mod 8388608): B = 2891819282194 (mod 79164837199872), clock 43, endpoint 10316893313 + 282429536481 z. -/
def route1267 : Chain :=
  ⟨⟨2891819282194, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2891819282194 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 306672 (mod 8388608): B = 2894121955090 (mod 79164837199872), clock 43, endpoint 10325108360 + 282429536481 z. -/
def route1268 : Chain :=
  ⟨⟨2894121955090, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894121955090 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 307159 (mod 8388608): B = 2898717863698 (mod 79164837199872), clock 43, endpoint 10341504785 + 282429536481 z. -/
def route1269 : Chain :=
  ⟨⟨2898717863698, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898717863698 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 307160 (mod 8388608): B = 2898727300882 (mod 79164837199872), clock 43, endpoint 10341538454 + 282429536481 z. -/
def route1270 : Chain :=
  ⟨⟨2898727300882, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898727300882 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 308515 (mod 8388608): B = 2911514685202 (mod 79164837199872), clock 43, endpoint 31161476690 + 847288609443 z. -/
def route1271 : Chain :=
  ⟨⟨2911514685202, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2911514685202 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 308537 (mod 8388608): B = 2911722303250 (mod 79164837199872), clock 43, endpoint 3462633200 + 94143178827 z. -/
def route1272 : Chain :=
  ⟨⟨2911722303250, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2911722303250 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 309066 (mod 8388608): B = 2916714573586 (mod 79164837199872), clock 43, endpoint 3468570032 + 94143178827 z. -/
def route1273 : Chain :=
  ⟨⟨2916714573586, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2916714573586 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 309160 (mod 8388608): B = 2917601668882 (mod 79164837199872), clock 43, endpoint 31226624705 + 847288609443 z. -/
def route1274 : Chain :=
  ⟨⟨2917601668882, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2917601668882 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 309700 (mod 8388608): B = 2922697748242 (mod 79164837199872), clock 43, endpoint 10427055743 + 282429536481 z. -/
def route1275 : Chain :=
  ⟨⟨2922697748242, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2922697748242 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 310015 (mod 8388608): B = 2925670461202 (mod 79164837199872), clock 43, endpoint 10437661235 + 282429536481 z. -/
def route1276 : Chain :=
  ⟨⟨2925670461202, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925670461202 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 310049 (mod 8388608): B = 2925991325458 (mod 79164837199872), clock 43, endpoint 10438805954 + 282429536481 z. -/
def route1277 : Chain :=
  ⟨⟨2925991325458, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925991325458 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 310536 (mod 8388608): B = 2930587234066 (mod 79164837199872), clock 43, endpoint 10455202379 + 282429536481 z. -/
def route1278 : Chain :=
  ⟨⟨2930587234066, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2930587234066 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 310884 (mod 8388608): B = 2933871374098 (mod 79164837199872), clock 43, endpoint 10466918921 + 282429536481 z. -/
def route1279 : Chain :=
  ⟨⟨2933871374098, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933871374098 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 311393 (mod 8388608): B = 2938674900754 (mod 79164837199872), clock 43, endpoint 3494685350 + 94143178827 z. -/
def route1280 : Chain :=
  ⟨⟨2938674900754, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2938674900754 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 311632 (mod 8388608): B = 2940930387730 (mod 79164837199872), clock 43, endpoint 31476308258 + 847288609443 z. -/
def route1281 : Chain :=
  ⟨⟨2940930387730, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2940930387730 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 311711 (mod 8388608): B = 2941675925266 (mod 79164837199872), clock 43, endpoint 3498254183 + 94143178827 z. -/
def route1282 : Chain :=
  ⟨⟨2941675925266, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2941675925266 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 312160 (mod 8388608): B = 2945913220882 (mod 79164837199872), clock 43, endpoint 3503293193 + 94143178827 z. -/
def route1283 : Chain :=
  ⟨⟨2945913220882, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2945913220882 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 312400 (mod 8388608): B = 2948178145042 (mod 79164837199872), clock 43, endpoint 3505986650 + 94143178827 z. -/
def route1284 : Chain :=
  ⟨⟨2948178145042, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2948178145042 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 312889 (mod 8388608): B = 2952792928018 (mod 79164837199872), clock 43, endpoint 3511474571 + 94143178827 z. -/
def route1285 : Chain :=
  ⟨⟨2952792928018, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2952792928018 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 313191 (mod 8388608): B = 2955642957586 (mod 79164837199872), clock 43, endpoint 10544591522 + 282429536481 z. -/
def route1286 : Chain :=
  ⟨⟨2955642957586, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2955642957586 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 313303 (mod 8388608): B = 2956699922194 (mod 79164837199872), clock 43, endpoint 31645087067 + 847288609443 z. -/
def route1287 : Chain :=
  ⟨⟨2956699922194, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2956699922194 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 313497 (mod 8388608): B = 2958530735890 (mod 79164837199872), clock 43, endpoint 10554893993 + 282429536481 z. -/
def route1288 : Chain :=
  ⟨⟨2958530735890, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2958530735890 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 313677 (mod 8388608): B = 2960229429010 (mod 79164837199872), clock 43, endpoint 391146455 + 10460353203 z. -/
def route1289 : Chain :=
  ⟨⟨2960229429010, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2960229429010 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 313821 (mod 8388608): B = 2961588383506 (mod 79164837199872), clock 43, endpoint 1173978056 + 31381059609 z. -/
def route1290 : Chain :=
  ⟨⟨2961588383506, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2961588383506 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 314130 (mod 8388608): B = 2964504473362 (mod 79164837199872), clock 43, endpoint 1175133998 + 31381059609 z. -/
def route1291 : Chain :=
  ⟨⟨2964504473362, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2964504473362 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 314976 (mod 8388608): B = 2972488331026 (mod 79164837199872), clock 43, endpoint 3534896432 + 94143178827 z. -/
def route1292 : Chain :=
  ⟨⟨2972488331026, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2972488331026 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 315037 (mod 8388608): B = 2973063999250 (mod 79164837199872), clock 43, endpoint 1178527007 + 31381059609 z. -/
def route1293 : Chain :=
  ⟨⟨2973063999250, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2973063999250 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 315252 (mod 8388608): B = 2975092993810 (mod 79164837199872), clock 43, endpoint 31841945174 + 847288609443 z. -/
def route1294 : Chain :=
  ⟨⟨2975092993810, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2975092993810 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 315410 (mod 8388608): B = 2976584068882 (mod 79164837199872), clock 43, endpoint 10619301305 + 282429536481 z. -/
def route1295 : Chain :=
  ⟨⟨2976584068882, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2976584068882 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 315444 (mod 8388608): B = 2976904933138 (mod 79164837199872), clock 43, endpoint 10620446024 + 282429536481 z. -/
def route1296 : Chain :=
  ⟨⟨2976904933138, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2976904933138 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 315591 (mod 8388608): B = 2978292199186 (mod 79164837199872), clock 43, endpoint 1180599473 + 31381059609 z. -/
def route1297 : Chain :=
  ⟨⟨2978292199186, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2978292199186 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 316233 (mod 8388608): B = 2984350871314 (mod 79164837199872), clock 43, endpoint 10647010253 + 282429536481 z. -/
def route1298 : Chain :=
  ⟨⟨2984350871314, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2984350871314 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 316509 (mod 8388608): B = 2986955534098 (mod 79164837199872), clock 43, endpoint 3552100895 + 94143178827 z. -/
def route1299 : Chain :=
  ⟨⟨2986955534098, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2986955534098 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 316848 (mod 8388608): B = 2990154739474 (mod 79164837199872), clock 43, endpoint 10667716211 + 282429536481 z. -/
def route1300 : Chain :=
  ⟨⟨2990154739474, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2990154739474 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 317373 (mod 8388608): B = 2995109261074 (mod 79164837199872), clock 43, endpoint 1187265782 + 31381059609 z. -/
def route1301 : Chain :=
  ⟨⟨2995109261074, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2995109261074 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 317449 (mod 8388608): B = 2995826487058 (mod 79164837199872), clock 43, endpoint 1187550092 + 31381059609 z. -/
def route1302 : Chain :=
  ⟨⟨2995826487058, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2995826487058 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 317487 (mod 8388608): B = 2996185100050 (mod 79164837199872), clock 43, endpoint 1187692247 + 31381059609 z. -/
def route1303 : Chain :=
  ⟨⟨2996185100050, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2996185100050 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 317762 (mod 8388608): B = 2998780325650 (mod 79164837199872), clock 43, endpoint 3566162990 + 94143178827 z. -/
def route1304 : Chain :=
  ⟨⟨2998780325650, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2998780325650 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 318144 (mod 8388608): B = 3002385329938 (mod 79164837199872), clock 43, endpoint 3570450077 + 94143178827 z. -/
def route1305 : Chain :=
  ⟨⟨3002385329938, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3002385329938 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 318347 (mod 8388608): B = 3004301078290 (mod 79164837199872), clock 43, endpoint 1190909432 + 31381059609 z. -/
def route1306 : Chain :=
  ⟨⟨3004301078290, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3004301078290 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 318946 (mod 8388608): B = 3009953951506 (mod 79164837199872), clock 43, endpoint 3579450716 + 94143178827 z. -/
def route1307 : Chain :=
  ⟨⟨3009953951506, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3009953951506 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 319076 (mod 8388608): B = 3011180785426 (mod 79164837199872), clock 43, endpoint 10742729015 + 282429536481 z. -/
def route1308 : Chain :=
  ⟨⟨3011180785426, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3011180785426 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 319274 (mod 8388608): B = 3013049347858 (mod 79164837199872), clock 43, endpoint 96744557918 + 2541865828329 z. -/
def route1309 : Chain :=
  ⟨⟨3013049347858, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3013049347858 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 319513 (mod 8388608): B = 3015304834834 (mod 79164837199872), clock 43, endpoint 3585814010 + 94143178827 z. -/
def route1310 : Chain :=
  ⟨⟨3015304834834, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3015304834834 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 319769 (mod 8388608): B = 3017720753938 (mod 79164837199872), clock 43, endpoint 398743004 + 10460353203 z. -/
def route1311 : Chain :=
  ⟨⟨3017720753938, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3017720753938 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 320198 (mod 8388608): B = 3021769305874 (mod 79164837199872), clock 43, endpoint 3593501588 + 94143178827 z. -/
def route1312 : Chain :=
  ⟨⟨3021769305874, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3021769305874 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 320516 (mod 8388608): B = 3024770330386 (mod 79164837199872), clock 43, endpoint 32373633773 + 847288609443 z. -/
def route1313 : Chain :=
  ⟨⟨3024770330386, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3024770330386 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 320649 (mod 8388608): B = 3026025475858 (mod 79164837199872), clock 43, endpoint 32387067398 + 847288609443 z. -/
def route1314 : Chain :=
  ⟨⟨3026025475858, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3026025475858 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 320753 (mod 8388608): B = 3027006942994 (mod 79164837199872), clock 43, endpoint 32397571883 + 847288609443 z. -/
def route1315 : Chain :=
  ⟨⟨3027006942994, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3027006942994 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 321346 (mod 8388608): B = 3032603193106 (mod 79164837199872), clock 43, endpoint 32457467657 + 847288609443 z. -/
def route1316 : Chain :=
  ⟨⟨3032603193106, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3032603193106 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 321604 (mod 8388608): B = 3035037986578 (mod 79164837199872), clock 43, endpoint 32483526857 + 847288609443 z. -/
def route1317 : Chain :=
  ⟨⟨3035037986578, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3035037986578 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 322170 (mod 8388608): B = 3040379432722 (mod 79164837199872), clock 43, endpoint 1205210945 + 31381059609 z. -/
def route1318 : Chain :=
  ⟨⟨3040379432722, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3040379432722 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 322329 (mod 8388608): B = 3041879944978 (mod 79164837199872), clock 43, endpoint 3617417252 + 94143178827 z. -/
def route1319 : Chain :=
  ⟨⟨3041879944978, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3041879944978 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 322720 (mod 8388608): B = 3045569883922 (mod 79164837199872), clock 43, endpoint 10865416025 + 282429536481 z. -/
def route1320 : Chain :=
  ⟨⟨3045569883922, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3045569883922 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 322797 (mod 8388608): B = 3046296547090 (mod 79164837199872), clock 43, endpoint 1207556498 + 31381059609 z. -/
def route1321 : Chain :=
  ⟨⟨3046296547090, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3046296547090 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 323038 (mod 8388608): B = 3048570908434 (mod 79164837199872), clock 43, endpoint 32628367559 + 847288609443 z. -/
def route1322 : Chain :=
  ⟨⟨3048570908434, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3048570908434 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 323636 (mod 8388608): B = 3054214344466 (mod 79164837199872), clock 43, endpoint 10896256118 + 282429536481 z. -/
def route1323 : Chain :=
  ⟨⟨3054214344466, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3054214344466 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 324057 (mod 8388608): B = 3058187398930 (mod 79164837199872), clock 43, endpoint 1212270050 + 31381059609 z. -/
def route1324 : Chain :=
  ⟨⟨3058187398930, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3058187398930 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 324356 (mod 8388608): B = 3061009116946 (mod 79164837199872), clock 43, endpoint 10920497240 + 282429536481 z. -/
def route1325 : Chain :=
  ⟨⟨3061009116946, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3061009116946 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 324411 (mod 8388608): B = 3061528162066 (mod 79164837199872), clock 43, endpoint 3640782998 + 94143178827 z. -/
def route1326 : Chain :=
  ⟨⟨3061528162066, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3061528162066 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 324433 (mod 8388608): B = 3061735780114 (mod 79164837199872), clock 43, endpoint 1213676633 + 31381059609 z. -/
def route1327 : Chain :=
  ⟨⟨3061735780114, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3061735780114 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 325106 (mod 8388608): B = 3068087004946 (mod 79164837199872), clock 43, endpoint 3648582803 + 94143178827 z. -/
def route1328 : Chain :=
  ⟨⟨3068087004946, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3068087004946 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 325479 (mod 8388608): B = 3071607074578 (mod 79164837199872), clock 43, endpoint 405863210 + 10460353203 z. -/
def route1329 : Chain :=
  ⟨⟨3071607074578, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071607074578 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 326212 (mod 8388608): B = 3078524530450 (mod 79164837199872), clock 43, endpoint 10982985464 + 282429536481 z. -/
def route1330 : Chain :=
  ⟨⟨3078524530450, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078524530450 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 326244 (mod 8388608): B = 3078826520338 (mod 79164837199872), clock 43, endpoint 1220451428 + 31381059609 z. -/
def route1331 : Chain :=
  ⟨⟨3078826520338, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078826520338 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 326429 (mod 8388608): B = 3080572399378 (mod 79164837199872), clock 43, endpoint 3663430490 + 94143178827 z. -/
def route1332 : Chain :=
  ⟨⟨3080572399378, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3080572399378 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 326511 (mod 8388608): B = 3081346248466 (mod 79164837199872), clock 43, endpoint 3664350758 + 94143178827 z. -/
def route1333 : Chain :=
  ⟨⟨3081346248466, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3081346248466 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 326595 (mod 8388608): B = 3082138971922 (mod 79164837199872), clock 43, endpoint 10995880394 + 282429536481 z. -/
def route1334 : Chain :=
  ⟨⟨3082138971922, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3082138971922 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 326647 (mod 8388608): B = 3082629705490 (mod 79164837199872), clock 43, endpoint 32992893425 + 847288609443 z. -/
def route1335 : Chain :=
  ⟨⟨3082629705490, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3082629705490 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 326931 (mod 8388608): B = 3085309865746 (mod 79164837199872), clock 43, endpoint 99064736255 + 2541865828329 z. -/
def route1336 : Chain :=
  ⟨⟨3085309865746, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3085309865746 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 327698 (mod 8388608): B = 3092548185874 (mod 79164837199872), clock 43, endpoint 11033016446 + 282429536481 z. -/
def route1337 : Chain :=
  ⟨⟨3092548185874, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3092548185874 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 327856 (mod 8388608): B = 3094039260946 (mod 79164837199872), clock 43, endpoint 3679445342 + 94143178827 z. -/
def route1338 : Chain :=
  ⟨⟨3094039260946, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3094039260946 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 328673 (mod 8388608): B = 3101749440274 (mod 79164837199872), clock 43, endpoint 11065842965 + 282429536481 z. -/
def route1339 : Chain :=
  ⟨⟨3101749440274, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3101749440274 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 328959 (mod 8388608): B = 3104448474898 (mod 79164837199872), clock 43, endpoint 1230608009 + 31381059609 z. -/
def route1340 : Chain :=
  ⟨⟨3104448474898, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3104448474898 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 329171 (mod 8388608): B = 3106449157906 (mod 79164837199872), clock 43, endpoint 11082609740 + 282429536481 z. -/
def route1341 : Chain :=
  ⟨⟨3106449157906, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3106449157906 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 329833 (mod 8388608): B = 3112696573714 (mod 79164837199872), clock 43, endpoint 411292523 + 10460353203 z. -/
def route1342 : Chain :=
  ⟨⟨3112696573714, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3112696573714 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 330328 (mod 8388608): B = 3117367979794 (mod 79164837199872), clock 43, endpoint 3707187959 + 94143178827 z. -/
def route1343 : Chain :=
  ⟨⟨3117367979794, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3117367979794 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 330781 (mod 8388608): B = 3121643024146 (mod 79164837199872), clock 43, endpoint 3712271861 + 94143178827 z. -/
def route1344 : Chain :=
  ⟨⟨3121643024146, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3121643024146 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 331047 (mod 8388608): B = 3124153315090 (mod 79164837199872), clock 43, endpoint 1238419037 + 31381059609 z. -/
def route1345 : Chain :=
  ⟨⟨3124153315090, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3124153315090 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 331305 (mod 8388608): B = 3126588108562 (mod 79164837199872), clock 43, endpoint 3718152578 + 94143178827 z. -/
def route1346 : Chain :=
  ⟨⟨3126588108562, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3126588108562 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 331720 (mod 8388608): B = 3130504539922 (mod 79164837199872), clock 43, endpoint 3722810015 + 94143178827 z. -/
def route1347 : Chain :=
  ⟨⟨3130504539922, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3130504539922 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 332449 (mod 8388608): B = 3137384247058 (mod 79164837199872), clock 43, endpoint 33578922539 + 847288609443 z. -/
def route1348 : Chain :=
  ⟨⟨3137384247058, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137384247058 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 332511 (mod 8388608): B = 3137969352466 (mod 79164837199872), clock 43, endpoint 1243895735 + 31381059609 z. -/
def route1349 : Chain :=
  ⟨⟨3137969352466, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137969352466 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 333457 (mod 8388608): B = 3146896928530 (mod 79164837199872), clock 43, endpoint 11226911750 + 282429536481 z. -/
def route1350 : Chain :=
  ⟨⟨3146896928530, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3146896928530 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 333590 (mod 8388608): B = 3148152074002 (mod 79164837199872), clock 43, endpoint 1247932181 + 31381059609 z. -/
def route1351 : Chain :=
  ⟨⟨3148152074002, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3148152074002 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 333686 (mod 8388608): B = 3149058043666 (mod 79164837199872), clock 43, endpoint 11234621774 + 282429536481 z. -/
def route1352 : Chain :=
  ⟨⟨3149058043666, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3149058043666 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 333791 (mod 8388608): B = 3150048947986 (mod 79164837199872), clock 43, endpoint 11238156938 + 282429536481 z. -/
def route1353 : Chain :=
  ⟨⟨3150048947986, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3150048947986 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 333902 (mod 8388608): B = 3151096475410 (mod 79164837199872), clock 43, endpoint 1249099346 + 31381059609 z. -/
def route1354 : Chain :=
  ⟨⟨3151096475410, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3151096475410 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 334382 (mod 8388608): B = 3155626323730 (mod 79164837199872), clock 43, endpoint 11258054858 + 282429536481 z. -/
def route1355 : Chain :=
  ⟨⟨3155626323730, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3155626323730 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 334951 (mod 8388608): B = 3160996081426 (mod 79164837199872), clock 43, endpoint 417674522 + 10460353203 z. -/
def route1356 : Chain :=
  ⟨⟨3160996081426, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3160996081426 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 335449 (mod 8388608): B = 3165695799058 (mod 79164837199872), clock 43, endpoint 3764659619 + 94143178827 z. -/
def route1357 : Chain :=
  ⟨⟨3165695799058, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3165695799058 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 335677 (mod 8388608): B = 3167847477010 (mod 79164837199872), clock 43, endpoint 418579823 + 10460353203 z. -/
def route1358 : Chain :=
  ⟨⟨3167847477010, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3167847477010 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 335748 (mod 8388608): B = 3168517517074 (mod 79164837199872), clock 43, endpoint 33912136955 + 847288609443 z. -/
def route1359 : Chain :=
  ⟨⟨3168517517074, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3168517517074 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 336031 (mod 8388608): B = 3171188240146 (mod 79164837199872), clock 43, endpoint 1257063752 + 31381059609 z. -/
def route1360 : Chain :=
  ⟨⟨3171188240146, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3171188240146 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 336041 (mod 8388608): B = 3171282611986 (mod 79164837199872), clock 43, endpoint 3771303482 + 94143178827 z. -/
def route1361 : Chain :=
  ⟨⟨3171282611986, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3171282611986 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 336194 (mod 8388608): B = 3172726501138 (mod 79164837199872), clock 43, endpoint 11319061682 + 282429536481 z. -/
def route1362 : Chain :=
  ⟨⟨3172726501138, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3172726501138 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 336735 (mod 8388608): B = 3177832017682 (mod 79164837199872), clock 43, endpoint 3779092064 + 94143178827 z. -/
def route1363 : Chain :=
  ⟨⟨3177832017682, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3177832017682 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 336786 (mod 8388608): B = 3178313314066 (mod 79164837199872), clock 43, endpoint 11338993271 + 282429536481 z. -/
def route1364 : Chain :=
  ⟨⟨3178313314066, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3178313314066 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 336879 (mod 8388608): B = 3179190972178 (mod 79164837199872), clock 43, endpoint 420078683 + 10460353203 z. -/
def route1365 : Chain :=
  ⟨⟨3179190972178, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3179190972178 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 336909 (mod 8388608): B = 3179474087698 (mod 79164837199872), clock 43, endpoint 1260348275 + 31381059609 z. -/
def route1366 : Chain :=
  ⟨⟨3179474087698, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3179474087698 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 337204 (mod 8388608): B = 3182258056978 (mod 79164837199872), clock 43, endpoint 102177599276 + 2541865828329 z. -/
def route1367 : Chain :=
  ⟨⟨3182258056978, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3182258056978 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 337340 (mod 8388608): B = 3183541514002 (mod 79164837199872), clock 43, endpoint 102218809187 + 2541865828329 z. -/
def route1368 : Chain :=
  ⟨⟨3183541514002, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3183541514002 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 338055 (mod 8388608): B = 3190289100562 (mod 79164837199872), clock 43, endpoint 1264635362 + 31381059609 z. -/
def route1369 : Chain :=
  ⟨⟨3190289100562, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3190289100562 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 338237 (mod 8388608): B = 3192006668050 (mod 79164837199872), clock 43, endpoint 3795948623 + 94143178827 z. -/
def route1370 : Chain :=
  ⟨⟨3192006668050, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3192006668050 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 338858 (mod 8388608): B = 3197867159314 (mod 79164837199872), clock 43, endpoint 3802917944 + 94143178827 z. -/
def route1371 : Chain :=
  ⟨⟨3197867159314, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3197867159314 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 338905 (mod 8388608): B = 3198310706962 (mod 79164837199872), clock 43, endpoint 3803445416 + 94143178827 z. -/
def route1372 : Chain :=
  ⟨⟨3198310706962, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3198310706962 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 338991 (mod 8388608): B = 3199122304786 (mod 79164837199872), clock 43, endpoint 1268136857 + 31381059609 z. -/
def route1373 : Chain :=
  ⟨⟨3199122304786, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3199122304786 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 339336 (mod 8388608): B = 3202378133266 (mod 79164837199872), clock 43, endpoint 11424847241 + 282429536481 z. -/
def route1374 : Chain :=
  ⟨⟨3202378133266, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3202378133266 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 339483 (mod 8388608): B = 3203765399314 (mod 79164837199872), clock 43, endpoint 3809932157 + 94143178827 z. -/
def route1375 : Chain :=
  ⟨⟨3203765399314, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3203765399314 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 339603 (mod 8388608): B = 3204897861394 (mod 79164837199872), clock 43, endpoint 102904529915 + 2541865828329 z. -/
def route1376 : Chain :=
  ⟨⟨3204897861394, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3204897861394 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 339910 (mod 8388608): B = 3207795076882 (mod 79164837199872), clock 43, endpoint 34332518405 + 847288609443 z. -/
def route1377 : Chain :=
  ⟨⟨3207795076882, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3207795076882 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 340075 (mod 8388608): B = 3209352212242 (mod 79164837199872), clock 43, endpoint 3816576020 + 94143178827 z. -/
def route1378 : Chain :=
  ⟨⟨3209352212242, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209352212242 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 340667 (mod 8388608): B = 3214939025170 (mod 79164837199872), clock 43, endpoint 3823219883 + 94143178827 z. -/
def route1379 : Chain :=
  ⟨⟨3214939025170, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3214939025170 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 340734 (mod 8388608): B = 3215571316498 (mod 79164837199872), clock 43, endpoint 34415746256 + 847288609443 z. -/
def route1380 : Chain :=
  ⟨⟨3215571316498, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3215571316498 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 341051 (mod 8388608): B = 3218562903826 (mod 79164837199872), clock 43, endpoint 3827529416 + 94143178827 z. -/
def route1381 : Chain :=
  ⟨⟨3218562903826, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218562903826 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 341193 (mod 8388608): B = 3219902983954 (mod 79164837199872), clock 43, endpoint 11487369134 + 282429536481 z. -/
def route1382 : Chain :=
  ⟨⟨3219902983954, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3219902983954 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 341607 (mod 8388608): B = 3223809978130 (mod 79164837199872), clock 43, endpoint 1277923088 + 31381059609 z. -/
def route1383 : Chain :=
  ⟨⟨3223809978130, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3223809978130 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 341746 (mod 8388608): B = 3225121746706 (mod 79164837199872), clock 43, endpoint 3835329221 + 94143178827 z. -/
def route1384 : Chain :=
  ⟨⟨3225121746706, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3225121746706 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 342512 (mod 8388608): B = 3232350629650 (mod 79164837199872), clock 43, endpoint 3843925841 + 94143178827 z. -/
def route1385 : Chain :=
  ⟨⟨3232350629650, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3232350629650 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 342702 (mod 8388608): B = 3234143694610 (mod 79164837199872), clock 43, endpoint 11538174485 + 282429536481 z. -/
def route1386 : Chain :=
  ⟨⟨3234143694610, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234143694610 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 342744 (mod 8388608): B = 3234540056338 (mod 79164837199872), clock 43, endpoint 1282176506 + 31381059609 z. -/
def route1387 : Chain :=
  ⟨⟨3234540056338, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234540056338 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 342754 (mod 8388608): B = 3234634428178 (mod 79164837199872), clock 43, endpoint 34619775698 + 847288609443 z. -/
def route1388 : Chain :=
  ⟨⟨3234634428178, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234634428178 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 342790 (mod 8388608): B = 3234974166802 (mod 79164837199872), clock 43, endpoint 3847045763 + 94143178827 z. -/
def route1389 : Chain :=
  ⟨⟨3234974166802, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234974166802 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 343097 (mod 8388608): B = 3237871382290 (mod 79164837199872), clock 43, endpoint 1283497049 + 31381059609 z. -/
def route1390 : Chain :=
  ⟨⟨3237871382290, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237871382290 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 343536 (mod 8388608): B = 3242014306066 (mod 79164837199872), clock 43, endpoint 104096284049 + 2541865828329 z. -/
def route1391 : Chain :=
  ⟨⟨3242014306066, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3242014306066 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 343712 (mod 8388608): B = 3243675250450 (mod 79164837199872), clock 43, endpoint 11572179392 + 282429536481 z. -/
def route1392 : Chain :=
  ⟨⟨3243675250450, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3243675250450 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 343792 (mod 8388608): B = 3244430225170 (mod 79164837199872), clock 43, endpoint 11574872849 + 282429536481 z. -/
def route1393 : Chain :=
  ⟨⟨3244430225170, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3244430225170 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 343906 (mod 8388608): B = 3245506064146 (mod 79164837199872), clock 43, endpoint 3859570343 + 94143178827 z. -/
def route1394 : Chain :=
  ⟨⟨3245506064146, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245506064146 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 343931 (mod 8388608): B = 3245741993746 (mod 79164837199872), clock 43, endpoint 11579552732 + 282429536481 z. -/
def route1395 : Chain :=
  ⟨⟨3245741993746, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245741993746 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 343998 (mod 8388608): B = 3246374285074 (mod 79164837199872), clock 43, endpoint 1286867612 + 31381059609 z. -/
def route1396 : Chain :=
  ⟨⟨3246374285074, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3246374285074 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 344686 (mod 8388608): B = 3252867067666 (mod 79164837199872), clock 43, endpoint 11604972242 + 282429536481 z. -/
def route1397 : Chain :=
  ⟨⟨3252867067666, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252867067666 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 345417 (mod 8388608): B = 3259765649170 (mod 79164837199872), clock 43, endpoint 11629583714 + 282429536481 z. -/
def route1398 : Chain :=
  ⟨⟨3259765649170, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3259765649170 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 345542 (mod 8388608): B = 3260945297170 (mod 79164837199872), clock 43, endpoint 3877930748 + 94143178827 z. -/
def route1399 : Chain :=
  ⟨⟨3260945297170, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3260945297170 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 345657 (mod 8388608): B = 3262030573330 (mod 79164837199872), clock 43, endpoint 3879221363 + 94143178827 z. -/
def route1400 : Chain :=
  ⟨⟨3262030573330, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3262030573330 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 345854 (mod 8388608): B = 3263889698578 (mod 79164837199872), clock 43, endpoint 3881432243 + 94143178827 z. -/
def route1401 : Chain :=
  ⟨⟨3263889698578, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263889698578 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 346446 (mod 8388608): B = 3269476511506 (mod 79164837199872), clock 43, endpoint 3888076106 + 94143178827 z. -/
def route1402 : Chain :=
  ⟨⟨3269476511506, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3269476511506 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 346913 (mod 8388608): B = 3273883676434 (mod 79164837199872), clock 43, endpoint 105119562395 + 2541865828329 z. -/
def route1403 : Chain :=
  ⟨⟨3273883676434, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273883676434 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 347123 (mod 8388608): B = 3275865485074 (mod 79164837199872), clock 43, endpoint 11687021705 + 282429536481 z. -/
def route1404 : Chain :=
  ⟨⟨3275865485074, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3275865485074 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 347165 (mod 8388608): B = 3276261846802 (mod 79164837199872), clock 43, endpoint 1298715086 + 31381059609 z. -/
def route1405 : Chain :=
  ⟨⟨3276261846802, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3276261846802 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 347353 (mod 8388608): B = 3278036037394 (mod 79164837199872), clock 43, endpoint 3898255133 + 94143178827 z. -/
def route1406 : Chain :=
  ⟨⟨3278036037394, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3278036037394 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 347770 (mod 8388608): B = 3281971343122 (mod 79164837199872), clock 43, endpoint 3902935016 + 94143178827 z. -/
def route1407 : Chain :=
  ⟨⟨3281971343122, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3281971343122 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 348071 (mod 8388608): B = 3284811935506 (mod 79164837199872), clock 43, endpoint 434034785 + 10460353203 z. -/
def route1408 : Chain :=
  ⟨⟨3284811935506, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3284811935506 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 348120 (mod 8388608): B = 3285274357522 (mod 79164837199872), clock 43, endpoint 3906862976 + 94143178827 z. -/
def route1409 : Chain :=
  ⟨⟨3285274357522, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3285274357522 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 348349 (mod 8388608): B = 3287435472658 (mod 79164837199872), clock 43, endpoint 1303144328 + 31381059609 z. -/
def route1410 : Chain :=
  ⟨⟨3287435472658, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3287435472658 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 348425 (mod 8388608): B = 3288152698642 (mod 79164837199872), clock 43, endpoint 1303428638 + 31381059609 z. -/
def route1411 : Chain :=
  ⟨⟨3288152698642, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3288152698642 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 348465 (mod 8388608): B = 3288530186002 (mod 79164837199872), clock 43, endpoint 3910734821 + 94143178827 z. -/
def route1412 : Chain :=
  ⟨⟨3288530186002, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3288530186002 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 349072 (mod 8388608): B = 3294258556690 (mod 79164837199872), clock 43, endpoint 11752641074 + 282429536481 z. -/
def route1413 : Chain :=
  ⟨⟨3294258556690, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3294258556690 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 349443 (mod 8388608): B = 3297759751954 (mod 79164837199872), clock 43, endpoint 11765131985 + 282429536481 z. -/
def route1414 : Chain :=
  ⟨⟨3297759751954, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3297759751954 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 349609 (mod 8388608): B = 3299326324498 (mod 79164837199872), clock 43, endpoint 1307857880 + 31381059609 z. -/
def route1415 : Chain :=
  ⟨⟨3299326324498, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3299326324498 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 350395 (mod 8388608): B = 3306743951122 (mod 79164837199872), clock 43, endpoint 11797184135 + 282429536481 z. -/
def route1416 : Chain :=
  ⟨⟨3306743951122, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3306743951122 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 350534 (mod 8388608): B = 3308055719698 (mod 79164837199872), clock 43, endpoint 11801864018 + 282429536481 z. -/
def route1417 : Chain :=
  ⟨⟨3308055719698, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3308055719698 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 350967 (mod 8388608): B = 3312142020370 (mod 79164837199872), clock 43, endpoint 11816442359 + 282429536481 z. -/
def route1418 : Chain :=
  ⟨⟨3312142020370, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312142020370 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 351854 (mod 8388608): B = 3320512802578 (mod 79164837199872), clock 43, endpoint 35538918221 + 847288609443 z. -/
def route1419 : Chain :=
  ⟨⟨3320512802578, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3320512802578 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 351866 (mod 8388608): B = 3320626048786 (mod 79164837199872), clock 43, endpoint 1316301122 + 31381059609 z. -/
def route1420 : Chain :=
  ⟨⟨3320626048786, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3320626048786 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 351949 (mod 8388608): B = 3321409335058 (mod 79164837199872), clock 43, endpoint 3949834853 + 94143178827 z. -/
def route1421 : Chain :=
  ⟨⟨3321409335058, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3321409335058 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 352220 (mod 8388608): B = 3323966811922 (mod 79164837199872), clock 43, endpoint 11858628644 + 282429536481 z. -/
def route1422 : Chain :=
  ⟨⟨3323966811922, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323966811922 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 352226 (mod 8388608): B = 3324023435026 (mod 79164837199872), clock 43, endpoint 3952943552 + 94143178827 z. -/
def route1423 : Chain :=
  ⟨⟨3324023435026, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3324023435026 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 352562 (mod 8388608): B = 3327194328850 (mod 79164837199872), clock 43, endpoint 35610429530 + 847288609443 z. -/
def route1424 : Chain :=
  ⟨⟨3327194328850, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327194328850 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 352642 (mod 8388608): B = 3327949303570 (mod 79164837199872), clock 43, endpoint 3957612212 + 94143178827 z. -/
def route1425 : Chain :=
  ⟨⟨3327949303570, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327949303570 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 352643 (mod 8388608): B = 3327958740754 (mod 79164837199872), clock 43, endpoint 3957623435 + 94143178827 z. -/
def route1426 : Chain :=
  ⟨⟨3327958740754, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327958740754 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 352846 (mod 8388608): B = 3329874489106 (mod 79164837199872), clock 43, endpoint 1319967218 + 31381059609 z. -/
def route1427 : Chain :=
  ⟨⟨3329874489106, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3329874489106 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 353235 (mod 8388608): B = 3333545553682 (mod 79164837199872), clock 43, endpoint 3964267298 + 94143178827 z. -/
def route1428 : Chain :=
  ⟨⟨3333545553682, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3333545553682 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 353250 (mod 8388608): B = 3333687111442 (mod 79164837199872), clock 43, endpoint 11893306916 + 282429536481 z. -/
def route1429 : Chain :=
  ⟨⟨3333687111442, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3333687111442 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 353286 (mod 8388608): B = 3334026850066 (mod 79164837199872), clock 43, endpoint 11894518973 + 282429536481 z. -/
def route1430 : Chain :=
  ⟨⟨3334026850066, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3334026850066 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 353437 (mod 8388608): B = 3335451864850 (mod 79164837199872), clock 43, endpoint 440726033 + 10460353203 z. -/
def route1431 : Chain :=
  ⟨⟨3335451864850, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3335451864850 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 353725 (mod 8388608): B = 3338169773842 (mod 79164837199872), clock 43, endpoint 3969766442 + 94143178827 z. -/
def route1432 : Chain :=
  ⟨⟨3338169773842, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3338169773842 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 354514 (mod 8388608): B = 3345615712018 (mod 79164837199872), clock 43, endpoint 11935863551 + 282429536481 z. -/
def route1433 : Chain :=
  ⟨⟨3345615712018, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3345615712018 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 354747 (mod 8388608): B = 3347814575890 (mod 79164837199872), clock 43, endpoint 11943708248 + 282429536481 z. -/
def route1434 : Chain :=
  ⟨⟨3347814575890, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3347814575890 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 354816 (mod 8388608): B = 3348465741586 (mod 79164837199872), clock 43, endpoint 11946031355 + 282429536481 z. -/
def route1435 : Chain :=
  ⟨⟨3348465741586, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3348465741586 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 355153 (mod 8388608): B = 3351646072594 (mod 79164837199872), clock 43, endpoint 11957377547 + 282429536481 z. -/
def route1436 : Chain :=
  ⟨⟨3351646072594, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3351646072594 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 355531 (mod 8388608): B = 3355213328146 (mod 79164837199872), clock 43, endpoint 3990034712 + 94143178827 z. -/
def route1437 : Chain :=
  ⟨⟨3355213328146, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3355213328146 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 355601 (mod 8388608): B = 3355873931026 (mod 79164837199872), clock 43, endpoint 3990820304 + 94143178827 z. -/
def route1438 : Chain :=
  ⟨⟨3355873931026, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3355873931026 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 355883 (mod 8388608): B = 3358535216914 (mod 79164837199872), clock 43, endpoint 3993985118 + 94143178827 z. -/
def route1439 : Chain :=
  ⟨⟨3358535216914, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3358535216914 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 355953 (mod 8388608): B = 3359195819794 (mod 79164837199872), clock 43, endpoint 11984312126 + 282429536481 z. -/
def route1440 : Chain :=
  ⟨⟨3359195819794, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3359195819794 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 356011 (mod 8388608): B = 3359743176466 (mod 79164837199872), clock 43, endpoint 11986264883 + 282429536481 z. -/
def route1441 : Chain :=
  ⟨⟨3359743176466, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3359743176466 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 356090 (mod 8388608): B = 3360488714002 (mod 79164837199872), clock 43, endpoint 3996308225 + 94143178827 z. -/
def route1442 : Chain :=
  ⟨⟨3360488714002, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3360488714002 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 356244 (mod 8388608): B = 3361942040338 (mod 79164837199872), clock 43, endpoint 35982328736 + 847288609443 z. -/
def route1443 : Chain :=
  ⟨⟨3361942040338, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3361942040338 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 356255 (mod 8388608): B = 3362045849362 (mod 79164837199872), clock 43, endpoint 1332719993 + 31381059609 z. -/
def route1444 : Chain :=
  ⟨⟨3362045849362, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3362045849362 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 356609 (mod 8388608): B = 3365386612498 (mod 79164837199872), clock 43, endpoint 36019195445 + 847288609443 z. -/
def route1445 : Chain :=
  ⟨⟨3365386612498, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365386612498 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 356660 (mod 8388608): B = 3365867908882 (mod 79164837199872), clock 43, endpoint 108073040042 + 2541865828329 z. -/
def route1446 : Chain :=
  ⟨⟨3365867908882, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365867908882 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 356669 (mod 8388608): B = 3365952843538 (mod 79164837199872), clock 43, endpoint 1334268731 + 31381059609 z. -/
def route1447 : Chain :=
  ⟨⟨3365952843538, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365952843538 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 357899 (mod 8388608): B = 3377560579858 (mod 79164837199872), clock 43, endpoint 4016610164 + 94143178827 z. -/
def route1448 : Chain :=
  ⟨⟨3377560579858, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3377560579858 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 357982 (mod 8388608): B = 3378343866130 (mod 79164837199872), clock 43, endpoint 36157874858 + 847288609443 z. -/
def route1449 : Chain :=
  ⟨⟨3378343866130, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3378343866130 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 358318 (mod 8388608): B = 3381514759954 (mod 79164837199872), clock 43, endpoint 4021312493 + 94143178827 z. -/
def route1450 : Chain :=
  ⟨⟨3381514759954, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3381514759954 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 358331 (mod 8388608): B = 3381637443346 (mod 79164837199872), clock 43, endpoint 108579376469 + 2541865828329 z. -/
def route1451 : Chain :=
  ⟨⟨3381637443346, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3381637443346 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 359376 (mod 8388608): B = 3391499300626 (mod 79164837199872), clock 43, endpoint 12099558458 + 282429536481 z. -/
def route1452 : Chain :=
  ⟨⟨3391499300626, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3391499300626 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 359430 (mod 8388608): B = 3392008908562 (mod 79164837199872), clock 43, endpoint 4033792181 + 94143178827 z. -/
def route1453 : Chain :=
  ⟨⟨3392008908562, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3392008908562 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 359500 (mod 8388608): B = 3392669511442 (mod 79164837199872), clock 43, endpoint 4034577773 + 94143178827 z. -/
def route1454 : Chain :=
  ⟨⟨3392669511442, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3392669511442 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 359663 (mod 8388608): B = 3394207772434 (mod 79164837199872), clock 43, endpoint 448489676 + 10460353203 z. -/
def route1455 : Chain :=
  ⟨⟨3394207772434, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3394207772434 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 359840 (mod 8388608): B = 3395878154002 (mod 79164837199872), clock 43, endpoint 12115180514 + 282429536481 z. -/
def route1456 : Chain :=
  ⟨⟨3395878154002, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3395878154002 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 360103 (mod 8388608): B = 3398360133394 (mod 79164837199872), clock 43, endpoint 4041345089 + 94143178827 z. -/
def route1457 : Chain :=
  ⟨⟨3398360133394, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3398360133394 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 360188 (mod 8388608): B = 3399162294034 (mod 79164837199872), clock 43, endpoint 12126897056 + 282429536481 z. -/
def route1458 : Chain :=
  ⟨⟨3399162294034, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3399162294034 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 360514 (mod 8388608): B = 3402238816018 (mod 79164837199872), clock 43, endpoint 4045957634 + 94143178827 z. -/
def route1459 : Chain :=
  ⟨⟨3402238816018, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402238816018 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 360919 (mod 8388608): B = 3406060875538 (mod 79164837199872), clock 43, endpoint 12151508528 + 282429536481 z. -/
def route1460 : Chain :=
  ⟨⟨3406060875538, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3406060875538 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 361430 (mod 8388608): B = 3410883276562 (mod 79164837199872), clock 43, endpoint 12168712991 + 282429536481 z. -/
def route1461 : Chain :=
  ⟨⟨3410883276562, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410883276562 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 361469 (mod 8388608): B = 3411251326738 (mod 79164837199872), clock 43, endpoint 12170026055 + 282429536481 z. -/
def route1462 : Chain :=
  ⟨⟨3411251326738, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411251326738 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 361476 (mod 8388608): B = 3411317387026 (mod 79164837199872), clock 43, endpoint 12170261729 + 282429536481 z. -/
def route1463 : Chain :=
  ⟨⟨3411317387026, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411317387026 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 361501 (mod 8388608): B = 3411553316626 (mod 79164837199872), clock 43, endpoint 12171103436 + 282429536481 z. -/
def route1464 : Chain :=
  ⟨⟨3411553316626, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411553316626 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 361627 (mod 8388608): B = 3412742401810 (mod 79164837199872), clock 43, endpoint 12175345631 + 282429536481 z. -/
def route1465 : Chain :=
  ⟨⟨3412742401810, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3412742401810 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 361695 (mod 8388608): B = 3413384130322 (mod 79164837199872), clock 43, endpoint 4059211691 + 94143178827 z. -/
def route1466 : Chain :=
  ⟨⟨3413384130322, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3413384130322 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 361727 (mod 8388608): B = 3413686120210 (mod 79164837199872), clock 43, endpoint 36536137364 + 847288609443 z. -/
def route1467 : Chain :=
  ⟨⟨3413686120210, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3413686120210 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 361988 (mod 8388608): B = 3416149225234 (mod 79164837199872), clock 43, endpoint 12187499861 + 282429536481 z. -/
def route1468 : Chain :=
  ⟨⟨3416149225234, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3416149225234 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 362510 (mod 8388608): B = 3421075435282 (mod 79164837199872), clock 43, endpoint 12205074674 + 282429536481 z. -/
def route1469 : Chain :=
  ⟨⟨3421075435282, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3421075435282 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 362866 (mod 8388608): B = 3424435072786 (mod 79164837199872), clock 43, endpoint 1357451174 + 31381059609 z. -/
def route1470 : Chain :=
  ⟨⟨3424435072786, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3424435072786 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 363770 (mod 8388608): B = 3432966287122 (mod 79164837199872), clock 43, endpoint 1360832960 + 31381059609 z. -/
def route1471 : Chain :=
  ⟨⟨3432966287122, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3432966287122 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 364230 (mod 8388608): B = 3437307391762 (mod 79164837199872), clock 43, endpoint 12262984019 + 282429536481 z. -/
def route1472 : Chain :=
  ⟨⟨3437307391762, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3437307391762 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 364528 (mod 8388608): B = 3440119672594 (mod 79164837199872), clock 43, endpoint 12273017150 + 282429536481 z. -/
def route1473 : Chain :=
  ⟨⟨3440119672594, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3440119672594 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 364610 (mod 8388608): B = 3440893521682 (mod 79164837199872), clock 43, endpoint 1363975328 + 31381059609 z. -/
def route1474 : Chain :=
  ⟨⟨3440893521682, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3440893521682 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 365035 (mod 8388608): B = 3444904324882 (mod 79164837199872), clock 43, endpoint 4096695647 + 94143178827 z. -/
def route1475 : Chain :=
  ⟨⟨3444904324882, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3444904324882 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 365384 (mod 8388608): B = 3448197902098 (mod 79164837199872), clock 43, endpoint 4100612384 + 94143178827 z. -/
def route1476 : Chain :=
  ⟨⟨3448197902098, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3448197902098 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 365500 (mod 8388608): B = 3449292615442 (mod 79164837199872), clock 43, endpoint 36917227991 + 847288609443 z. -/
def route1477 : Chain :=
  ⟨⟨3449292615442, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3449292615442 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 365652 (mod 8388608): B = 3450727067410 (mod 79164837199872), clock 43, endpoint 36932580701 + 847288609443 z. -/
def route1478 : Chain :=
  ⟨⟨3450727067410, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3450727067410 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 365721 (mod 8388608): B = 3451378233106 (mod 79164837199872), clock 43, endpoint 1368131483 + 31381059609 z. -/
def route1479 : Chain :=
  ⟨⟨3451378233106, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3451378233106 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 365890 (mod 8388608): B = 3452973117202 (mod 79164837199872), clock 43, endpoint 12318873275 + 282429536481 z. -/
def route1480 : Chain :=
  ⟨⟨3452973117202, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3452973117202 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 365991 (mod 8388608): B = 3453926272786 (mod 79164837199872), clock 43, endpoint 12322273763 + 282429536481 z. -/
def route1481 : Chain :=
  ⟨⟨3453926272786, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3453926272786 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 366208 (mod 8388608): B = 3455974141714 (mod 79164837199872), clock 43, endpoint 36988739300 + 847288609443 z. -/
def route1482 : Chain :=
  ⟨⟨3455974141714, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3455974141714 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 366476 (mod 8388608): B = 3458503307026 (mod 79164837199872), clock 43, endpoint 37015808552 + 847288609443 z. -/
def route1483 : Chain :=
  ⟨⟨3458503307026, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3458503307026 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 366706 (mod 8388608): B = 3460673859346 (mod 79164837199872), clock 43, endpoint 4115448848 + 94143178827 z. -/
def route1484 : Chain :=
  ⟨⟨3460673859346, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3460673859346 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 366873 (mod 8388608): B = 3462249869074 (mod 79164837199872), clock 43, endpoint 1372441016 + 31381059609 z. -/
def route1485 : Chain :=
  ⟨⟨3462249869074, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3462249869074 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 367035 (mod 8388608): B = 3463778692882 (mod 79164837199872), clock 43, endpoint 12357423389 + 282429536481 z. -/
def route1486 : Chain :=
  ⟨⟨3463778692882, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3463778692882 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 367090 (mod 8388608): B = 3464297738002 (mod 79164837199872), clock 43, endpoint 4119758381 + 94143178827 z. -/
def route1487 : Chain :=
  ⟨⟨3464297738002, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464297738002 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 367510 (mod 8388608): B = 3468261355282 (mod 79164837199872), clock 43, endpoint 12373415795 + 282429536481 z. -/
def route1488 : Chain :=
  ⟨⟨3468261355282, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468261355282 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 368272 (mod 8388608): B = 3475452489490 (mod 79164837199872), clock 43, endpoint 4133023661 + 94143178827 z. -/
def route1489 : Chain :=
  ⟨⟨3475452489490, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475452489490 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 369353 (mod 8388608): B = 3485654085394 (mod 79164837199872), clock 43, endpoint 4145155445 + 94143178827 z. -/
def route1490 : Chain :=
  ⟨⟨3485654085394, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3485654085394 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 369456 (mod 8388608): B = 3486626115346 (mod 79164837199872), clock 43, endpoint 4146311387 + 94143178827 z. -/
def route1491 : Chain :=
  ⟨⟨3486626115346, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3486626115346 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 369622 (mod 8388608): B = 3488192687890 (mod 79164837199872), clock 43, endpoint 12444523085 + 282429536481 z. -/
def route1492 : Chain :=
  ⟨⟨3488192687890, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488192687890 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 369689 (mod 8388608): B = 3488824979218 (mod 79164837199872), clock 43, endpoint 460991810 + 10460353203 z. -/
def route1493 : Chain :=
  ⟨⟨3488824979218, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488824979218 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 370419 (mod 8388608): B = 3495714123538 (mod 79164837199872), clock 43, endpoint 1385706296 + 31381059609 z. -/
def route1494 : Chain :=
  ⟨⟨3495714123538, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3495714123538 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 370496 (mod 8388608): B = 3496440786706 (mod 79164837199872), clock 43, endpoint 12473949113 + 282429536481 z. -/
def route1495 : Chain :=
  ⟨⟨3496440786706, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3496440786706 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 370723 (mod 8388608): B = 3498583027474 (mod 79164837199872), clock 43, endpoint 37444775399 + 847288609443 z. -/
def route1496 : Chain :=
  ⟨⟨3498583027474, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3498583027474 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 370881 (mod 8388608): B = 3500074102546 (mod 79164837199872), clock 43, endpoint 37460734139 + 847288609443 z. -/
def route1497 : Chain :=
  ⟨⟨3500074102546, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3500074102546 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 371328 (mod 8388608): B = 3504292523794 (mod 79164837199872), clock 43, endpoint 12501961076 + 282429536481 z. -/
def route1498 : Chain :=
  ⟨⟨3504292523794, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3504292523794 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 372135 (mod 8388608): B = 3511908331282 (mod 79164837199872), clock 43, endpoint 37587394001 + 847288609443 z. -/
def route1499 : Chain :=
  ⟨⟨3511908331282, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3511908331282 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 372402 (mod 8388608): B = 3514428059410 (mod 79164837199872), clock 43, endpoint 12538120754 + 282429536481 z. -/
def route1500 : Chain :=
  ⟨⟨3514428059410, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3514428059410 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 372554 (mod 8388608): B = 3515862511378 (mod 79164837199872), clock 43, endpoint 1393693148 + 31381059609 z. -/
def route1501 : Chain :=
  ⟨⟨3515862511378, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3515862511378 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 373947 (mod 8388608): B = 3529008508690 (mod 79164837199872), clock 43, endpoint 4196712719 + 94143178827 z. -/
def route1502 : Chain :=
  ⟨⟨3529008508690, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3529008508690 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 374283 (mod 8388608): B = 3532179402514 (mod 79164837199872), clock 43, endpoint 1400161187 + 31381059609 z. -/
def route1503 : Chain :=
  ⟨⟨3532179402514, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3532179402514 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 374382 (mod 8388608): B = 3533113683730 (mod 79164837199872), clock 43, endpoint 37814351498 + 847288609443 z. -/
def route1504 : Chain :=
  ⟨⟨3533113683730, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3533113683730 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 374524 (mod 8388608): B = 3534453763858 (mod 79164837199872), clock 43, endpoint 37828694162 + 847288609443 z. -/
def route1505 : Chain :=
  ⟨⟨3534453763858, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3534453763858 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 374958 (mod 8388608): B = 3538549501714 (mod 79164837199872), clock 43, endpoint 4208058911 + 94143178827 z. -/
def route1506 : Chain :=
  ⟨⟨3538549501714, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3538549501714 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 375427 (mod 8388608): B = 3542975541010 (mod 79164837199872), clock 43, endpoint 113759704145 + 2541865828329 z. -/
def route1507 : Chain :=
  ⟨⟨3542975541010, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3542975541010 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 375467 (mod 8388608): B = 3543353028370 (mod 79164837199872), clock 43, endpoint 1404590429 + 31381059609 z. -/
def route1508 : Chain :=
  ⟨⟨3543353028370, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3543353028370 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 375537 (mod 8388608): B = 3544013631250 (mod 79164837199872), clock 43, endpoint 1404852293 + 31381059609 z. -/
def route1509 : Chain :=
  ⟨⟨3544013631250, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3544013631250 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 375638 (mod 8388608): B = 3544966786834 (mod 79164837199872), clock 43, endpoint 37941213368 + 847288609443 z. -/
def route1510 : Chain :=
  ⟨⟨3544966786834, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3544966786834 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 375841 (mod 8388608): B = 3546882535186 (mod 79164837199872), clock 43, endpoint 113885151950 + 2541865828329 z. -/
def route1511 : Chain :=
  ⟨⟨3546882535186, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3546882535186 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 376000 (mod 8388608): B = 3548383047442 (mod 79164837199872), clock 43, endpoint 4219753007 + 94143178827 z. -/
def route1512 : Chain :=
  ⟨⟨3548383047442, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548383047442 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 377167 (mod 8388608): B = 3559396241170 (mod 79164837199872), clock 43, endpoint 12698549840 + 282429536481 z. -/
def route1513 : Chain :=
  ⟨⟨3559396241170, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3559396241170 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 377444 (mod 8388608): B = 3562010341138 (mod 79164837199872), clock 43, endpoint 12707875937 + 282429536481 z. -/
def route1514 : Chain :=
  ⟨⟨3562010341138, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562010341138 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 377497 (mod 8388608): B = 3562510511890 (mod 79164837199872), clock 43, endpoint 4236553451 + 94143178827 z. -/
def route1515 : Chain :=
  ⟨⟨3562510511890, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562510511890 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 377514 (mod 8388608): B = 3562670944018 (mod 79164837199872), clock 43, endpoint 12710232713 + 282429536481 z. -/
def route1516 : Chain :=
  ⟨⟨3562670944018, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562670944018 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 377620 (mod 8388608): B = 3563671285522 (mod 79164837199872), clock 43, endpoint 114424213889 + 2541865828329 z. -/
def route1517 : Chain :=
  ⟨⟨3563671285522, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3563671285522 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 377873 (mod 8388608): B = 3566058893074 (mod 79164837199872), clock 43, endpoint 1413591068 + 31381059609 z. -/
def route1518 : Chain :=
  ⟨⟨3566058893074, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3566058893074 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 378001 (mod 8388608): B = 3567266852626 (mod 79164837199872), clock 43, endpoint 12726629138 + 282429536481 z. -/
def route1519 : Chain :=
  ⟨⟨3567266852626, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3567266852626 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 378388 (mod 8388608): B = 3570919042834 (mod 79164837199872), clock 43, endpoint 38218976219 + 847288609443 z. -/
def route1520 : Chain :=
  ⟨⟨3570919042834, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3570919042834 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 378426 (mod 8388608): B = 3571277655826 (mod 79164837199872), clock 43, endpoint 471886598 + 10460353203 z. -/
def route1521 : Chain :=
  ⟨⟨3571277655826, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3571277655826 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 378465 (mod 8388608): B = 3571645706002 (mod 79164837199872), clock 43, endpoint 1415805689 + 31381059609 z. -/
def route1522 : Chain :=
  ⟨⟨3571645706002, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3571645706002 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 379073 (mod 8388608): B = 3577383513874 (mod 79164837199872), clock 43, endpoint 38288164421 + 847288609443 z. -/
def route1523 : Chain :=
  ⟨⟨3577383513874, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3577383513874 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 379344 (mod 8388608): B = 3579940990738 (mod 79164837199872), clock 43, endpoint 4257281855 + 94143178827 z. -/
def route1524 : Chain :=
  ⟨⟨3579940990738, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3579940990738 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 379903 (mod 8388608): B = 3585216376594 (mod 79164837199872), clock 43, endpoint 12790666100 + 282429536481 z. -/
def route1525 : Chain :=
  ⟨⟨3585216376594, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3585216376594 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 380527 (mod 8388608): B = 3591105179410 (mod 79164837199872), clock 43, endpoint 1423519454 + 31381059609 z. -/
def route1526 : Chain :=
  ⟨⟨3591105179410, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3591105179410 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 380538 (mod 8388608): B = 3591208988434 (mod 79164837199872), clock 43, endpoint 4270681808 + 94143178827 z. -/
def route1527 : Chain :=
  ⟨⟨3591208988434, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3591208988434 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 381071 (mod 8388608): B = 3596239007506 (mod 79164837199872), clock 43, endpoint 475184837 + 10460353203 z. -/
def route1528 : Chain :=
  ⟨⟨3596239007506, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3596239007506 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 381119 (mod 8388608): B = 3596691992338 (mod 79164837199872), clock 43, endpoint 1425734075 + 31381059609 z. -/
def route1529 : Chain :=
  ⟨⟨3596691992338, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3596691992338 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 381153 (mod 8388608): B = 3597012856594 (mod 79164837199872), clock 43, endpoint 4277583794 + 94143178827 z. -/
def route1530 : Chain :=
  ⟨⟨3597012856594, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3597012856594 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 381458 (mod 8388608): B = 3599891197714 (mod 79164837199872), clock 43, endpoint 12843020189 + 282429536481 z. -/
def route1531 : Chain :=
  ⟨⟨3599891197714, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3599891197714 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 382491 (mod 8388608): B = 3609639808786 (mod 79164837199872), clock 43, endpoint 12877799465 + 282429536481 z. -/
def route1532 : Chain :=
  ⟨⟨3609639808786, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3609639808786 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 382638 (mod 8388608): B = 3611027074834 (mod 79164837199872), clock 43, endpoint 1431416522 + 31381059609 z. -/
def route1533 : Chain :=
  ⟨⟨3611027074834, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3611027074834 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 383311 (mod 8388608): B = 3617378299666 (mod 79164837199872), clock 43, endpoint 4301802470 + 94143178827 z. -/
def route1534 : Chain :=
  ⟨⟨3617378299666, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3617378299666 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 383396 (mod 8388608): B = 3618180460306 (mod 79164837199872), clock 43, endpoint 12908269208 + 282429536481 z. -/
def route1535 : Chain :=
  ⟨⟨3618180460306, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3618180460306 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 383439 (mod 8388608): B = 3618586259218 (mod 79164837199872), clock 43, endpoint 478137665 + 10460353203 z. -/
def route1536 : Chain :=
  ⟨⟨3618586259218, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3618586259218 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 383611 (mod 8388608): B = 3620209454866 (mod 79164837199872), clock 43, endpoint 38746523627 + 847288609443 z. -/
def route1537 : Chain :=
  ⟨⟨3620209454866, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3620209454866 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 384382 (mod 8388608): B = 3627485523730 (mod 79164837199872), clock 43, endpoint 12941466077 + 282429536481 z. -/
def route1538 : Chain :=
  ⟨⟨3627485523730, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3627485523730 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 384423 (mod 8388608): B = 3627872448274 (mod 79164837199872), clock 43, endpoint 38828539424 + 847288609443 z. -/
def route1539 : Chain :=
  ⟨⟨3627872448274, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3627872448274 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 384904 (mod 8388608): B = 3632411733778 (mod 79164837199872), clock 43, endpoint 12959040890 + 282429536481 z. -/
def route1540 : Chain :=
  ⟨⟨3632411733778, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3632411733778 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 385571 (mod 8388608): B = 3638706335506 (mod 79164837199872), clock 43, endpoint 38944492787 + 847288609443 z. -/
def route1541 : Chain :=
  ⟨⟨3638706335506, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3638706335506 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 386050 (mod 8388608): B = 3643226746642 (mod 79164837199872), clock 43, endpoint 1444180520 + 31381059609 z. -/
def route1542 : Chain :=
  ⟨⟨3643226746642, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3643226746642 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 386390 (mod 8388608): B = 3646435389202 (mod 79164837199872), clock 43, endpoint 13009071872 + 282429536481 z. -/
def route1543 : Chain :=
  ⟨⟨3646435389202, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3646435389202 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 386409 (mod 8388608): B = 3646614695698 (mod 79164837199872), clock 43, endpoint 1445523509 + 31381059609 z. -/
def route1544 : Chain :=
  ⟨⟨3646614695698, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3646614695698 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 386999 (mod 8388608): B = 3652182634258 (mod 79164837199872), clock 43, endpoint 39088727462 + 847288609443 z. -/
def route1545 : Chain :=
  ⟨⟨3652182634258, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3652182634258 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 387306 (mod 8388608): B = 3655079849746 (mod 79164837199872), clock 43, endpoint 482959703 + 10460353203 z. -/
def route1546 : Chain :=
  ⟨⟨3655079849746, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3655079849746 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 387549 (mod 8388608): B = 3657373085458 (mod 79164837199872), clock 43, endpoint 1449788150 + 31381059609 z. -/
def route1547 : Chain :=
  ⟨⟨3657373085458, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3657373085458 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 387712 (mod 8388608): B = 3658911346450 (mod 79164837199872), clock 43, endpoint 117482231378 + 2541865828329 z. -/
def route1548 : Chain :=
  ⟨⟨3658911346450, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3658911346450 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 388184 (mod 8388608): B = 3663365697298 (mod 79164837199872), clock 43, endpoint 4356490889 + 94143178827 z. -/
def route1549 : Chain :=
  ⟨⟨3663365697298, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3663365697298 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 388188 (mod 8388608): B = 3663403446034 (mod 79164837199872), clock 43, endpoint 13069607339 + 282429536481 z. -/
def route1550 : Chain :=
  ⟨⟨3663403446034, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3663403446034 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 388356 (mod 8388608): B = 3664988892946 (mod 79164837199872), clock 43, endpoint 39225790802 + 847288609443 z. -/
def route1551 : Chain :=
  ⟨⟨3664988892946, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3664988892946 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 388756 (mod 8388608): B = 3668763766546 (mod 79164837199872), clock 43, endpoint 117798578012 + 2541865828329 z. -/
def route1552 : Chain :=
  ⟨⟨3668763766546, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3668763766546 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 389405 (mod 8388608): B = 3674888498962 (mod 79164837199872), clock 43, endpoint 4370193857 + 94143178827 z. -/
def route1553 : Chain :=
  ⟨⟨3674888498962, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3674888498962 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 389437 (mod 8388608): B = 3675190488850 (mod 79164837199872), clock 43, endpoint 39334976858 + 847288609443 z. -/
def route1554 : Chain :=
  ⟨⟨3675190488850, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3675190488850 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 389732 (mod 8388608): B = 3677974458130 (mod 79164837199872), clock 43, endpoint 13121591078 + 282429536481 z. -/
def route1555 : Chain :=
  ⟨⟨3677974458130, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3677974458130 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 389960 (mod 8388608): B = 3680126136082 (mod 79164837199872), clock 43, endpoint 4376422478 + 94143178827 z. -/
def route1556 : Chain :=
  ⟨⟨3680126136082, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3680126136082 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 390110 (mod 8388608): B = 3681541713682 (mod 79164837199872), clock 43, endpoint 118208858993 + 2541865828329 z. -/
def route1557 : Chain :=
  ⟨⟨3681541713682, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3681541713682 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 390482 (mod 8388608): B = 3685052346130 (mod 79164837199872), clock 43, endpoint 4382280749 + 94143178827 z. -/
def route1558 : Chain :=
  ⟨⟨3685052346130, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3685052346130 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 391074 (mod 8388608): B = 3690639159058 (mod 79164837199872), clock 43, endpoint 4388924612 + 94143178827 z. -/
def route1559 : Chain :=
  ⟨⟨3690639159058, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690639159058 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 391156 (mod 8388608): B = 3691413008146 (mod 79164837199872), clock 43, endpoint 39508603886 + 847288609443 z. -/
def route1560 : Chain :=
  ⟨⟨3691413008146, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3691413008146 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 391368 (mod 8388608): B = 3693413691154 (mod 79164837199872), clock 43, endpoint 13176672293 + 282429536481 z. -/
def route1561 : Chain :=
  ⟨⟨3693413691154, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3693413691154 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 391588 (mod 8388608): B = 3695489871634 (mod 79164837199872), clock 43, endpoint 13184079302 + 282429536481 z. -/
def route1562 : Chain :=
  ⟨⟨3695489871634, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3695489871634 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 391705 (mod 8388608): B = 3696594022162 (mod 79164837199872), clock 43, endpoint 13188018485 + 282429536481 z. -/
def route1563 : Chain :=
  ⟨⟨3696594022162, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3696594022162 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 391932 (mod 8388608): B = 3698736262930 (mod 79164837199872), clock 43, endpoint 1466184575 + 31381059609 z. -/
def route1564 : Chain :=
  ⟨⟨3698736262930, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3698736262930 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 391936 (mod 8388608): B = 3698774011666 (mod 79164837199872), clock 43, endpoint 13195795844 + 282429536481 z. -/
def route1565 : Chain :=
  ⟨⟨3698774011666, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3698774011666 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 392050 (mod 8388608): B = 3699849850642 (mod 79164837199872), clock 43, endpoint 4399878008 + 94143178827 z. -/
def route1566 : Chain :=
  ⟨⟨3699849850642, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3699849850642 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 392099 (mod 8388608): B = 3700312272658 (mod 79164837199872), clock 43, endpoint 13201283765 + 282429536481 z. -/
def route1567 : Chain :=
  ⟨⟨3700312272658, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3700312272658 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 392332 (mod 8388608): B = 3702511136530 (mod 79164837199872), clock 43, endpoint 39627385382 + 847288609443 z. -/
def route1568 : Chain :=
  ⟨⟨3702511136530, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3702511136530 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 392386 (mod 8388608): B = 3703020744466 (mod 79164837199872), clock 43, endpoint 489294317 + 10460353203 z. -/
def route1569 : Chain :=
  ⟨⟨3703020744466, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3703020744466 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 392747 (mod 8388608): B = 3706427567890 (mod 79164837199872), clock 43, endpoint 4407700259 + 94143178827 z. -/
def route1570 : Chain :=
  ⟨⟨3706427567890, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3706427567890 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 392850 (mod 8388608): B = 3707399597842 (mod 79164837199872), clock 43, endpoint 4408856201 + 94143178827 z. -/
def route1571 : Chain :=
  ⟨⟨3707399597842, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3707399597842 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 392874 (mod 8388608): B = 3707626090258 (mod 79164837199872), clock 43, endpoint 1469708516 + 31381059609 z. -/
def route1572 : Chain :=
  ⟨⟨3707626090258, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3707626090258 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 392946 (mod 8388608): B = 3708305567506 (mod 79164837199872), clock 43, endpoint 13229800751 + 282429536481 z. -/
def route1573 : Chain :=
  ⟨⟨3708305567506, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3708305567506 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 393302 (mod 8388608): B = 3711665205010 (mod 79164837199872), clock 43, endpoint 4413928880 + 94143178827 z. -/
def route1574 : Chain :=
  ⟨⟨3711665205010, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3711665205010 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 393816 (mod 8388608): B = 3716515917586 (mod 79164837199872), clock 43, endpoint 13259092106 + 282429536481 z. -/
def route1575 : Chain :=
  ⟨⟨3716515917586, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3716515917586 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 394003 (mod 8388608): B = 3718280670994 (mod 79164837199872), clock 43, endpoint 39796164191 + 847288609443 z. -/
def route1576 : Chain :=
  ⟨⟨3718280670994, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3718280670994 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 394448 (mod 8388608): B = 3722480217874 (mod 79164837199872), clock 43, endpoint 39841111271 + 847288609443 z. -/
def route1577 : Chain :=
  ⟨⟨3722480217874, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722480217874 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 394672 (mod 8388608): B = 3724594147090 (mod 79164837199872), clock 43, endpoint 39863736317 + 847288609443 z. -/
def route1578 : Chain :=
  ⟨⟨3724594147090, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724594147090 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 394883 (mod 8388608): B = 3726585392914 (mod 79164837199872), clock 43, endpoint 119655144911 + 2541865828329 z. -/
def route1579 : Chain :=
  ⟨⟨3726585392914, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3726585392914 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 394903 (mod 8388608): B = 3726774136594 (mod 79164837199872), clock 43, endpoint 4431896489 + 94143178827 z. -/
def route1580 : Chain :=
  ⟨⟨3726774136594, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3726774136594 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 394926 (mod 8388608): B = 3726991191826 (mod 79164837199872), clock 43, endpoint 492461624 + 10460353203 z. -/
def route1581 : Chain :=
  ⟨⟨3726991191826, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3726991191826 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 394975 (mod 8388608): B = 3727453613842 (mod 79164837199872), clock 43, endpoint 4432704527 + 94143178827 z. -/
def route1582 : Chain :=
  ⟨⟨3727453613842, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3727453613842 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 395175 (mod 8388608): B = 3729341050642 (mod 79164837199872), clock 43, endpoint 1478316359 + 31381059609 z. -/
def route1583 : Chain :=
  ⟨⟨3729341050642, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3729341050642 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 395452 (mod 8388608): B = 3731955150610 (mod 79164837199872), clock 43, endpoint 13314173321 + 282429536481 z. -/
def route1584 : Chain :=
  ⟨⟨3731955150610, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3731955150610 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 395474 (mod 8388608): B = 3732162768658 (mod 79164837199872), clock 43, endpoint 39944742065 + 847288609443 z. -/
def route1585 : Chain :=
  ⟨⟨3732162768658, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3732162768658 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 395984 (mod 8388608): B = 3736975732498 (mod 79164837199872), clock 43, endpoint 4444028273 + 94143178827 z. -/
def route1586 : Chain :=
  ⟨⟨3736975732498, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3736975732498 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 396493 (mod 8388608): B = 3741779259154 (mod 79164837199872), clock 43, endpoint 1483246883 + 31381059609 z. -/
def route1587 : Chain :=
  ⟨⟨3741779259154, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741779259154 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 397270 (mod 8388608): B = 3749111951122 (mod 79164837199872), clock 43, endpoint 4458460718 + 94143178827 z. -/
def route1588 : Chain :=
  ⟨⟨3749111951122, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3749111951122 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 397360 (mod 8388608): B = 3749961297682 (mod 79164837199872), clock 43, endpoint 361217131904 + 7625597484987 z. -/
def route1589 : Chain :=
  ⟨⟨3749961297682, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3749961297682 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 397723 (mod 8388608): B = 3753386995474 (mod 79164837199872), clock 43, endpoint 4463544620 + 94143178827 z. -/
def route1590 : Chain :=
  ⟨⟨3753386995474, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3753386995474 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 397792 (mod 8388608): B = 3754038161170 (mod 79164837199872), clock 43, endpoint 4464318989 + 94143178827 z. -/
def route1591 : Chain :=
  ⟨⟨3754038161170, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3754038161170 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 398190 (mod 8388608): B = 3757794160402 (mod 79164837199872), clock 43, endpoint 120657212273 + 2541865828329 z. -/
def route1592 : Chain :=
  ⟨⟨3757794160402, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3757794160402 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 398852 (mod 8388608): B = 3764041576210 (mod 79164837199872), clock 43, endpoint 120857807558 + 2541865828329 z. -/
def route1593 : Chain :=
  ⟨⟨3764041576210, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3764041576210 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 399027 (mod 8388608): B = 3765693083410 (mod 79164837199872), clock 43, endpoint 13434537224 + 282429536481 z. -/
def route1594 : Chain :=
  ⟨⟨3765693083410, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3765693083410 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 399177 (mod 8388608): B = 3767108661010 (mod 79164837199872), clock 43, endpoint 13439587457 + 282429536481 z. -/
def route1595 : Chain :=
  ⟨⟨3767108661010, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3767108661010 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 399274 (mod 8388608): B = 3768024067858 (mod 79164837199872), clock 43, endpoint 13442853275 + 282429536481 z. -/
def route1596 : Chain :=
  ⟨⟨3768024067858, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3768024067858 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 399385 (mod 8388608): B = 3769071595282 (mod 79164837199872), clock 43, endpoint 498021869 + 10460353203 z. -/
def route1597 : Chain :=
  ⟨⟨3769071595282, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3769071595282 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 399711 (mod 8388608): B = 3772148117266 (mod 79164837199872), clock 43, endpoint 4485855431 + 94143178827 z. -/
def route1598 : Chain :=
  ⟨⟨3772148117266, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3772148117266 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 400256 (mod 8388608): B = 3777291382546 (mod 79164837199872), clock 43, endpoint 13475915471 + 282429536481 z. -/
def route1599 : Chain :=
  ⟨⟨3777291382546, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3777291382546 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 400615 (mod 8388608): B = 3780679331602 (mod 79164837199872), clock 43, endpoint 4496000789 + 94143178827 z. -/
def route1600 : Chain :=
  ⟨⟨3780679331602, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3780679331602 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 400767 (mod 8388608): B = 3782113783570 (mod 79164837199872), clock 43, endpoint 13493119934 + 282429536481 z. -/
def route1601 : Chain :=
  ⟨⟨3782113783570, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782113783570 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 400802 (mod 8388608): B = 3782444085010 (mod 79164837199872), clock 43, endpoint 13494298322 + 282429536481 z. -/
def route1602 : Chain :=
  ⟨⟨3782444085010, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782444085010 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 401022 (mod 8388608): B = 3784520265490 (mod 79164837199872), clock 43, endpoint 13501705331 + 282429536481 z. -/
def route1603 : Chain :=
  ⟨⟨3784520265490, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3784520265490 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 401065 (mod 8388608): B = 3784926064402 (mod 79164837199872), clock 43, endpoint 4501051022 + 94143178827 z. -/
def route1604 : Chain :=
  ⟨⟨3784926064402, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3784926064402 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 401147 (mod 8388608): B = 3785699913490 (mod 79164837199872), clock 43, endpoint 40517741576 + 847288609443 z. -/
def route1605 : Chain :=
  ⟨⟨3785699913490, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3785699913490 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 401194 (mod 8388608): B = 3786143461138 (mod 79164837199872), clock 43, endpoint 1500832919 + 31381059609 z. -/
def route1606 : Chain :=
  ⟨⟨3786143461138, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3786143461138 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 401886 (mod 8388608): B = 3792673992466 (mod 79164837199872), clock 43, endpoint 40592384030 + 847288609443 z. -/
def route1607 : Chain :=
  ⟨⟨3792673992466, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3792673992466 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 401993 (mod 8388608): B = 3793683771154 (mod 79164837199872), clock 43, endpoint 1503821909 + 31381059609 z. -/
def route1608 : Chain :=
  ⟨⟨3793683771154, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793683771154 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 402052 (mod 8388608): B = 3794240565010 (mod 79164837199872), clock 43, endpoint 40609150805 + 847288609443 z. -/
def route1609 : Chain :=
  ⟨⟨3794240565010, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3794240565010 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 402286 (mod 8388608): B = 3796448866066 (mod 79164837199872), clock 43, endpoint 121898357696 + 2541865828329 z. -/
def route1610 : Chain :=
  ⟨⟨3796448866066, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3796448866066 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 402439 (mod 8388608): B = 3797892755218 (mod 79164837199872), clock 43, endpoint 13549413206 + 282429536481 z. -/
def route1611 : Chain :=
  ⟨⟨3797892755218, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3797892755218 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 402633 (mod 8388608): B = 3799723568914 (mod 79164837199872), clock 43, endpoint 4518648281 + 94143178827 z. -/
def route1612 : Chain :=
  ⟨⟨3799723568914, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3799723568914 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 402961 (mod 8388608): B = 3802818965266 (mod 79164837199872), clock 43, endpoint 13566988019 + 282429536481 z. -/
def route1613 : Chain :=
  ⟨⟨3802818965266, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3802818965266 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 403587 (mod 8388608): B = 3808726642450 (mod 79164837199872), clock 43, endpoint 13588064327 + 282429536481 z. -/
def route1614 : Chain :=
  ⟨⟨3808726642450, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3808726642450 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 403645 (mod 8388608): B = 3809273999122 (mod 79164837199872), clock 43, endpoint 4530005696 + 94143178827 z. -/
def route1615 : Chain :=
  ⟨⟨3809273999122, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3809273999122 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 403657 (mod 8388608): B = 3809387245330 (mod 79164837199872), clock 43, endpoint 13590421103 + 282429536481 z. -/
def route1616 : Chain :=
  ⟨⟨3809387245330, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3809387245330 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 403745 (mod 8388608): B = 3810217717522 (mod 79164837199872), clock 43, endpoint 4531127969 + 94143178827 z. -/
def route1617 : Chain :=
  ⟨⟨3810217717522, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3810217717522 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 403870 (mod 8388608): B = 3811397365522 (mod 79164837199872), clock 43, endpoint 40792777301 + 847288609443 z. -/
def route1618 : Chain :=
  ⟨⟨3811397365522, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3811397365522 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 403900 (mod 8388608): B = 3811680481042 (mod 79164837199872), clock 43, endpoint 13598602481 + 282429536481 z. -/
def route1619 : Chain :=
  ⟨⟨3811680481042, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3811680481042 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 404144 (mod 8388608): B = 3813983153938 (mod 79164837199872), clock 43, endpoint 13606817528 + 282429536481 z. -/
def route1620 : Chain :=
  ⟨⟨3813983153938, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3813983153938 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 404269 (mod 8388608): B = 3815162801938 (mod 79164837199872), clock 43, endpoint 4537008686 + 94143178827 z. -/
def route1621 : Chain :=
  ⟨⟨3815162801938, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3815162801938 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 404285 (mod 8388608): B = 3815313796882 (mod 79164837199872), clock 43, endpoint 13611564749 + 282429536481 z. -/
def route1622 : Chain :=
  ⟨⟨3815313796882, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3815313796882 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 404713 (mod 8388608): B = 3819352911634 (mod 79164837199872), clock 43, endpoint 504665732 + 10460353203 z. -/
def route1623 : Chain :=
  ⟨⟨3819352911634, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3819352911634 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 405313 (mod 8388608): B = 3825015222034 (mod 79164837199872), clock 43, endpoint 4548725228 + 94143178827 z. -/
def route1624 : Chain :=
  ⟨⟨3825015222034, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825015222034 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 405418 (mod 8388608): B = 3826006126354 (mod 79164837199872), clock 43, endpoint 4549903616 + 94143178827 z. -/
def route1625 : Chain :=
  ⟨⟨3826006126354, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3826006126354 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 405486 (mod 8388608): B = 3826647854866 (mod 79164837199872), clock 43, endpoint 4550666762 + 94143178827 z. -/
def route1626 : Chain :=
  ⟨⟨3826647854866, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3826647854866 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 405867 (mod 8388608): B = 3830243421970 (mod 79164837199872), clock 43, endpoint 40994483636 + 847288609443 z. -/
def route1627 : Chain :=
  ⟨⟨3830243421970, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3830243421970 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 405869 (mod 8388608): B = 3830262296338 (mod 79164837199872), clock 43, endpoint 1518321692 + 31381059609 z. -/
def route1628 : Chain :=
  ⟨⟨3830262296338, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3830262296338 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 405997 (mod 8388608): B = 3831470255890 (mod 79164837199872), clock 43, endpoint 1518800528 + 31381059609 z. -/
def route1629 : Chain :=
  ⟨⟨3831470255890, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3831470255890 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 406090 (mod 8388608): B = 3832347914002 (mod 79164837199872), clock 43, endpoint 4557445298 + 94143178827 z. -/
def route1630 : Chain :=
  ⟨⟨3832347914002, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3832347914002 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 406290 (mod 8388608): B = 3834235350802 (mod 79164837199872), clock 43, endpoint 4559689847 + 94143178827 z. -/
def route1631 : Chain :=
  ⟨⟨3834235350802, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3834235350802 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 406372 (mod 8388608): B = 3835009199890 (mod 79164837199872), clock 43, endpoint 13681830332 + 282429536481 z. -/
def route1632 : Chain :=
  ⟨⟨3835009199890, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3835009199890 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 406424 (mod 8388608): B = 3835499933458 (mod 79164837199872), clock 43, endpoint 41050743239 + 847288609443 z. -/
def route1633 : Chain :=
  ⟨⟨3835499933458, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3835499933458 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 406589 (mod 8388608): B = 3837057068818 (mod 79164837199872), clock 43, endpoint 1521015149 + 31381059609 z. -/
def route1634 : Chain :=
  ⟨⟨3837057068818, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3837057068818 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 406767 (mod 8388608): B = 3838736887570 (mod 79164837199872), clock 43, endpoint 1521681032 + 31381059609 z. -/
def route1635 : Chain :=
  ⟨⟨3838736887570, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3838736887570 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 407431 (mod 8388608): B = 3845003177746 (mod 79164837199872), clock 43, endpoint 13717484981 + 282429536481 z. -/
def route1636 : Chain :=
  ⟨⟨3845003177746, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3845003177746 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 407920 (mod 8388608): B = 3849617960722 (mod 79164837199872), clock 43, endpoint 41201846228 + 847288609443 z. -/
def route1637 : Chain :=
  ⟨⟨3849617960722, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849617960722 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 408201 (mod 8388608): B = 3852269809426 (mod 79164837199872), clock 43, endpoint 4581136505 + 94143178827 z. -/
def route1638 : Chain :=
  ⟨⟨3852269809426, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3852269809426 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 408617 (mod 8388608): B = 3856195677970 (mod 79164837199872), clock 43, endpoint 41272246487 + 847288609443 z. -/
def route1639 : Chain :=
  ⟨⟨3856195677970, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3856195677970 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 409087 (mod 8388608): B = 3860631154450 (mod 79164837199872), clock 43, endpoint 13773239561 + 282429536481 z. -/
def route1640 : Chain :=
  ⟨⟨3860631154450, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3860631154450 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 409122 (mod 8388608): B = 3860961455890 (mod 79164837199872), clock 43, endpoint 13774417949 + 282429536481 z. -/
def route1641 : Chain :=
  ⟨⟨3860961455890, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3860961455890 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 410200 (mod 8388608): B = 3871134740242 (mod 79164837199872), clock 43, endpoint 124296410648 + 2541865828329 z. -/
def route1642 : Chain :=
  ⟨⟨3871134740242, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3871134740242 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 410707 (mod 8388608): B = 3875919392530 (mod 79164837199872), clock 43, endpoint 4609260695 + 94143178827 z. -/
def route1643 : Chain :=
  ⟨⟨3875919392530, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3875919392530 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 410740 (mod 8388608): B = 3876230819602 (mod 79164837199872), clock 43, endpoint 41486679407 + 847288609443 z. -/
def route1644 : Chain :=
  ⟨⟨3876230819602, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3876230819602 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 410883 (mod 8388608): B = 3877580336914 (mod 79164837199872), clock 43, endpoint 4611235898 + 94143178827 z. -/
def route1645 : Chain :=
  ⟨⟨3877580336914, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3877580336914 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 410921 (mod 8388608): B = 3877938949906 (mod 79164837199872), clock 43, endpoint 4611662363 + 94143178827 z. -/
def route1646 : Chain :=
  ⟨⟨3877938949906, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3877938949906 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 411023 (mod 8388608): B = 3878901542674 (mod 79164837199872), clock 43, endpoint 4612807082 + 94143178827 z. -/
def route1647 : Chain :=
  ⟨⟨3878901542674, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878901542674 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 411076 (mod 8388608): B = 3879401713426 (mod 79164837199872), clock 43, endpoint 41520616976 + 847288609443 z. -/
def route1648 : Chain :=
  ⟨⟨3879401713426, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3879401713426 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 411088 (mod 8388608): B = 3879514959634 (mod 79164837199872), clock 43, endpoint 41521829033 + 847288609443 z. -/
def route1649 : Chain :=
  ⟨⟨3879514959634, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3879514959634 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 411741 (mod 8388608): B = 3885677440786 (mod 79164837199872), clock 43, endpoint 513429446 + 10460353203 z. -/
def route1650 : Chain :=
  ⟨⟨3885677440786, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3885677440786 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 412016 (mod 8388608): B = 3888272666386 (mod 79164837199872), clock 43, endpoint 41615561369 + 847288609443 z. -/
def route1651 : Chain :=
  ⟨⟨3888272666386, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3888272666386 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 412279 (mod 8388608): B = 3890754645778 (mod 79164837199872), clock 43, endpoint 41642125598 + 847288609443 z. -/
def route1652 : Chain :=
  ⟨⟨3890754645778, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3890754645778 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 412395 (mod 8388608): B = 3891849359122 (mod 79164837199872), clock 43, endpoint 13884614048 + 282429536481 z. -/
def route1653 : Chain :=
  ⟨⟨3891849359122, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3891849359122 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 412622 (mod 8388608): B = 3893991599890 (mod 79164837199872), clock 43, endpoint 4630752245 + 94143178827 z. -/
def route1654 : Chain :=
  ⟨⟨3893991599890, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3893991599890 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 412681 (mod 8388608): B = 3894548393746 (mod 79164837199872), clock 43, endpoint 1543804796 + 31381059609 z. -/
def route1655 : Chain :=
  ⟨⟨3894548393746, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3894548393746 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 412935 (mod 8388608): B = 3896945438482 (mod 79164837199872), clock 43, endpoint 1544754989 + 31381059609 z. -/
def route1656 : Chain :=
  ⟨⟨3896945438482, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3896945438482 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 413241 (mod 8388608): B = 3899833216786 (mod 79164837199872), clock 43, endpoint 1545899708 + 31381059609 z. -/
def route1657 : Chain :=
  ⟨⟨3899833216786, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3899833216786 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 413273 (mod 8388608): B = 3900135206674 (mod 79164837199872), clock 43, endpoint 1546019417 + 31381059609 z. -/
def route1658 : Chain :=
  ⟨⟨3900135206674, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3900135206674 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 413279 (mod 8388608): B = 3900191829778 (mod 79164837199872), clock 43, endpoint 1546041863 + 31381059609 z. -/
def route1659 : Chain :=
  ⟨⟨3900191829778, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3900191829778 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 413635 (mod 8388608): B = 3903551467282 (mod 79164837199872), clock 43, endpoint 13926362645 + 282429536481 z. -/
def route1660 : Chain :=
  ⟨⟨3903551467282, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3903551467282 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 414317 (mod 8388608): B = 3909987626770 (mod 79164837199872), clock 43, endpoint 1549924931 + 31381059609 z. -/
def route1661 : Chain :=
  ⟨⟨3909987626770, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3909987626770 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 415017 (mod 8388608): B = 3916593655570 (mod 79164837199872), clock 43, endpoint 1552543571 + 31381059609 z. -/
def route1662 : Chain :=
  ⟨⟨3916593655570, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3916593655570 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 415184 (mod 8388608): B = 3918169665298 (mod 79164837199872), clock 43, endpoint 41935544174 + 847288609443 z. -/
def route1663 : Chain :=
  ⟨⟨3918169665298, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3918169665298 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 415339 (mod 8388608): B = 3919632428818 (mod 79164837199872), clock 43, endpoint 4661244434 + 94143178827 z. -/
def route1664 : Chain :=
  ⟨⟨3919632428818, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3919632428818 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 415643 (mod 8388608): B = 3922501332754 (mod 79164837199872), clock 43, endpoint 13993968440 + 282429536481 z. -/
def route1665 : Chain :=
  ⟨⟨3922501332754, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3922501332754 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 415918 (mod 8388608): B = 3925096558354 (mod 79164837199872), clock 43, endpoint 1555914134 + 31381059609 z. -/
def route1666 : Chain :=
  ⟨⟨3925096558354, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925096558354 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 416077 (mod 8388608): B = 3926597070610 (mod 79164837199872), clock 43, endpoint 4669526819 + 94143178827 z. -/
def route1667 : Chain :=
  ⟨⟨3926597070610, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926597070610 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 416224 (mod 8388608): B = 3927984336658 (mod 79164837199872), clock 43, endpoint 14013529679 + 282429536481 z. -/
def route1668 : Chain :=
  ⟨⟨3927984336658, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3927984336658 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 416400 (mod 8388608): B = 3929645281042 (mod 79164837199872), clock 43, endpoint 126175097567 + 2541865828329 z. -/
def route1669 : Chain :=
  ⟨⟨3929645281042, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3929645281042 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 416440 (mod 8388608): B = 3930022768402 (mod 79164837199872), clock 43, endpoint 1557866891 + 31381059609 z. -/
def route1670 : Chain :=
  ⟨⟨3930022768402, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3930022768402 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 416652 (mod 8388608): B = 3932023451410 (mod 79164837199872), clock 43, endpoint 14027939678 + 282429536481 z. -/
def route1671 : Chain :=
  ⟨⟨3932023451410, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3932023451410 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 417078 (mod 8388608): B = 3936043691794 (mod 79164837199872), clock 43, endpoint 4680760781 + 94143178827 z. -/
def route1672 : Chain :=
  ⟨⟨3936043691794, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3936043691794 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 417323 (mod 8388608): B = 3938355801874 (mod 79164837199872), clock 43, endpoint 4683510353 + 94143178827 z. -/
def route1673 : Chain :=
  ⟨⟨3938355801874, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3938355801874 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 417347 (mod 8388608): B = 3938582294290 (mod 79164837199872), clock 43, endpoint 42154017281 + 847288609443 z. -/
def route1674 : Chain :=
  ⟨⟨3938582294290, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3938582294290 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 417408 (mod 8388608): B = 3939157962514 (mod 79164837199872), clock 43, endpoint 14053392857 + 282429536481 z. -/
def route1675 : Chain :=
  ⟨⟨3939157962514, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3939157962514 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 417600 (mod 8388608): B = 3940969901842 (mod 79164837199872), clock 43, endpoint 4686619052 + 94143178827 z. -/
def route1676 : Chain :=
  ⟨⟨3940969901842, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3940969901842 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 418126 (mod 8388608): B = 3945933860626 (mod 79164837199872), clock 43, endpoint 14077566641 + 282429536481 z. -/
def route1677 : Chain :=
  ⟨⟨3945933860626, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3945933860626 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 418253 (mod 8388608): B = 3947132382994 (mod 79164837199872), clock 43, endpoint 521549723 + 10460353203 z. -/
def route1678 : Chain :=
  ⟨⟨3947132382994, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3947132382994 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 418487 (mod 8388608): B = 3949340684050 (mod 79164837199872), clock 43, endpoint 14089720871 + 282429536481 z. -/
def route1679 : Chain :=
  ⟨⟨3949340684050, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3949340684050 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 418648 (mod 8388608): B = 3950860070674 (mod 79164837199872), clock 43, endpoint 14095141454 + 282429536481 z. -/
def route1680 : Chain :=
  ⟨⟨3950860070674, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3950860070674 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 418823 (mod 8388608): B = 3952511577874 (mod 79164837199872), clock 43, endpoint 14101033394 + 282429536481 z. -/
def route1681 : Chain :=
  ⟨⟨3952511577874, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952511577874 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 419286 (mod 8388608): B = 3956880994066 (mod 79164837199872), clock 43, endpoint 127049596031 + 2541865828329 z. -/
def route1682 : Chain :=
  ⟨⟨3956880994066, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3956880994066 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 419553 (mod 8388608): B = 3959400722194 (mod 79164837199872), clock 43, endpoint 4708537067 + 94143178827 z. -/
def route1683 : Chain :=
  ⟨⟨3959400722194, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3959400722194 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 419617 (mod 8388608): B = 3960004701970 (mod 79164837199872), clock 43, endpoint 42383297891 + 847288609443 z. -/
def route1684 : Chain :=
  ⟨⟨3960004701970, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960004701970 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 419623 (mod 8388608): B = 3960061325074 (mod 79164837199872), clock 43, endpoint 14127967973 + 282429536481 z. -/
def route1685 : Chain :=
  ⟨⟨3960061325074, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960061325074 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 419646 (mod 8388608): B = 3960278380306 (mod 79164837199872), clock 43, endpoint 14128742342 + 282429536481 z. -/
def route1686 : Chain :=
  ⟨⟨3960278380306, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960278380306 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 419681 (mod 8388608): B = 3960608681746 (mod 79164837199872), clock 43, endpoint 14129920730 + 282429536481 z. -/
def route1687 : Chain :=
  ⟨⟨3960608681746, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960608681746 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 420279 (mod 8388608): B = 3966252117778 (mod 79164837199872), clock 43, endpoint 42450162986 + 847288609443 z. -/
def route1688 : Chain :=
  ⟨⟨3966252117778, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3966252117778 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 420498 (mod 8388608): B = 3968318861074 (mod 79164837199872), clock 43, endpoint 4719142559 + 94143178827 z. -/
def route1689 : Chain :=
  ⟨⟨3968318861074, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3968318861074 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 420540 (mod 8388608): B = 3968715222802 (mod 79164837199872), clock 43, endpoint 14158841735 + 282429536481 z. -/
def route1690 : Chain :=
  ⟨⟨3968715222802, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3968715222802 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 421709 (mod 8388608): B = 3979747290898 (mod 79164837199872), clock 43, endpoint 525859256 + 10460353203 z. -/
def route1691 : Chain :=
  ⟨⟨3979747290898, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3979747290898 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 421806 (mod 8388608): B = 3980662697746 (mod 79164837199872), clock 43, endpoint 1577940635 + 31381059609 z. -/
def route1692 : Chain :=
  ⟨⟨3980662697746, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3980662697746 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 421874 (mod 8388608): B = 3981304426258 (mod 79164837199872), clock 43, endpoint 14203755146 + 282429536481 z. -/
def route1693 : Chain :=
  ⟨⟨3981304426258, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3981304426258 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 422361 (mod 8388608): B = 3985900334866 (mod 79164837199872), clock 43, endpoint 1580016842 + 31381059609 z. -/
def route1694 : Chain :=
  ⟨⟨3985900334866, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3985900334866 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 422763 (mod 8388608): B = 3989694082834 (mod 79164837199872), clock 43, endpoint 128103175775 + 2541865828329 z. -/
def route1695 : Chain :=
  ⟨⟨3989694082834, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989694082834 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 423067 (mod 8388608): B = 3992562986770 (mod 79164837199872), clock 43, endpoint 4747973780 + 94143178827 z. -/
def route1696 : Chain :=
  ⟨⟨3992562986770, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3992562986770 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 423229 (mod 8388608): B = 3994091810578 (mod 79164837199872), clock 43, endpoint 1583263955 + 31381059609 z. -/
def route1697 : Chain :=
  ⟨⟨3994091810578, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3994091810578 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 424067 (mod 8388608): B = 4002000170770 (mod 79164837199872), clock 43, endpoint 14277589562 + 282429536481 z. -/
def route1698 : Chain :=
  ⟨⟨4002000170770, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4002000170770 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 424073 (mod 8388608): B = 4002056793874 (mod 79164837199872), clock 43, endpoint 42833374715 + 847288609443 z. -/
def route1699 : Chain :=
  ⟨⟨4002056793874, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4002056793874 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 424354 (mod 8388608): B = 4004708642578 (mod 79164837199872), clock 43, endpoint 4762417448 + 94143178827 z. -/
def route1700 : Chain :=
  ⟨⟨4004708642578, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4004708642578 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 425363 (mod 8388608): B = 4014230761234 (mod 79164837199872), clock 43, endpoint 4773741194 + 94143178827 z. -/
def route1701 : Chain :=
  ⟨⟨4014230761234, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4014230761234 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 425398 (mod 8388608): B = 4014561062674 (mod 79164837199872), clock 43, endpoint 4774133990 + 94143178827 z. -/
def route1702 : Chain :=
  ⟨⟨4014561062674, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4014561062674 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 425800 (mod 8388608): B = 4018354810642 (mod 79164837199872), clock 43, endpoint 14335936595 + 282429536481 z. -/
def route1703 : Chain :=
  ⟨⟨4018354810642, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4018354810642 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 426145 (mod 8388608): B = 4021610639122 (mod 79164837199872), clock 43, endpoint 14347552133 + 282429536481 z. -/
def route1704 : Chain :=
  ⟨⟨4021610639122, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4021610639122 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 426660 (mod 8388608): B = 4026470788882 (mod 79164837199872), clock 43, endpoint 43094673803 + 847288609443 z. -/
def route1705 : Chain :=
  ⟨⟨4026470788882, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4026470788882 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 426806 (mod 8388608): B = 4027848617746 (mod 79164837199872), clock 43, endpoint 14369806829 + 282429536481 z. -/
def route1706 : Chain :=
  ⟨⟨4027848617746, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027848617746 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 427708 (mod 8388608): B = 4036360957714 (mod 79164837199872), clock 43, endpoint 43200526700 + 847288609443 z. -/
def route1707 : Chain :=
  ⟨⟨4036360957714, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4036360957714 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 427920 (mod 8388608): B = 4038361640722 (mod 79164837199872), clock 43, endpoint 14407313231 + 282429536481 z. -/
def route1708 : Chain :=
  ⟨⟨4038361640722, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4038361640722 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 428800 (mod 8388608): B = 4046666362642 (mod 79164837199872), clock 43, endpoint 43310823803 + 847288609443 z. -/
def route1709 : Chain :=
  ⟨⟨4046666362642, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4046666362642 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 428843 (mod 8388608): B = 4047072161554 (mod 79164837199872), clock 43, endpoint 1604265446 + 31381059609 z. -/
def route1710 : Chain :=
  ⟨⟨4047072161554, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4047072161554 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 429391 (mod 8388608): B = 4052243738386 (mod 79164837199872), clock 43, endpoint 1606315466 + 31381059609 z. -/
def route1711 : Chain :=
  ⟨⟨4052243738386, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052243738386 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 429789 (mod 8388608): B = 4055999737618 (mod 79164837199872), clock 43, endpoint 4823413049 + 94143178827 z. -/
def route1712 : Chain :=
  ⟨⟨4055999737618, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4055999737618 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 429983 (mod 8388608): B = 4057830551314 (mod 79164837199872), clock 43, endpoint 1608530087 + 31381059609 z. -/
def route1713 : Chain :=
  ⟨⟨4057830551314, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4057830551314 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 430113 (mod 8388608): B = 4059057385234 (mod 79164837199872), clock 43, endpoint 14481147647 + 282429536481 z. -/
def route1714 : Chain :=
  ⟨⟨4059057385234, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4059057385234 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 430168 (mod 8388608): B = 4059576430354 (mod 79164837199872), clock 43, endpoint 4827666467 + 94143178827 z. -/
def route1715 : Chain :=
  ⟨⟨4059576430354, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4059576430354 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 430480 (mod 8388608): B = 4062520831762 (mod 79164837199872), clock 43, endpoint 4831167962 + 94143178827 z. -/
def route1716 : Chain :=
  ⟨⟨4062520831762, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4062520831762 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 430543 (mod 8388608): B = 4063115374354 (mod 79164837199872), clock 43, endpoint 1610624999 + 31381059609 z. -/
def route1717 : Chain :=
  ⟨⟨4063115374354, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4063115374354 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 430788 (mod 8388608): B = 4065427484434 (mod 79164837199872), clock 43, endpoint 43511621093 + 847288609443 z. -/
def route1718 : Chain :=
  ⟨⟨4065427484434, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4065427484434 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 430957 (mod 8388608): B = 4067022368530 (mod 79164837199872), clock 43, endpoint 1612173737 + 31381059609 z. -/
def route1719 : Chain :=
  ⟨⟨4067022368530, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4067022368530 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 431227 (mod 8388608): B = 4069570408210 (mod 79164837199872), clock 43, endpoint 14518654049 + 282429536481 z. -/
def route1720 : Chain :=
  ⟨⟨4069570408210, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4069570408210 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 431479 (mod 8388608): B = 4071948578578 (mod 79164837199872), clock 43, endpoint 1614126494 + 31381059609 z. -/
def route1721 : Chain :=
  ⟨⟨4071948578578, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071948578578 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 431794 (mod 8388608): B = 4074921291538 (mod 79164837199872), clock 43, endpoint 1615304882 + 31381059609 z. -/
def route1722 : Chain :=
  ⟨⟨4074921291538, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4074921291538 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 431944 (mod 8388608): B = 4076336869138 (mod 79164837199872), clock 43, endpoint 4847598056 + 94143178827 z. -/
def route1723 : Chain :=
  ⟨⟨4076336869138, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4076336869138 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 432265 (mod 8388608): B = 4079366205202 (mod 79164837199872), clock 43, endpoint 43660804997 + 847288609443 z. -/
def route1724 : Chain :=
  ⟨⟨4079366205202, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4079366205202 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 432342 (mod 8388608): B = 4080092868370 (mod 79164837199872), clock 43, endpoint 14556194120 + 282429536481 z. -/
def route1725 : Chain :=
  ⟨⟨4080092868370, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4080092868370 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 432913 (mod 8388608): B = 4085481500434 (mod 79164837199872), clock 43, endpoint 14575418675 + 282429536481 z. -/
def route1726 : Chain :=
  ⟨⟨4085481500434, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4085481500434 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 433118 (mod 8388608): B = 4087416123154 (mod 79164837199872), clock 43, endpoint 14582320661 + 282429536481 z. -/
def route1727 : Chain :=
  ⟨⟨4087416123154, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4087416123154 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 434102 (mod 8388608): B = 4096702312210 (mod 79164837199872), clock 43, endpoint 4871816732 + 94143178827 z. -/
def route1728 : Chain :=
  ⟨⟨4096702312210, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4096702312210 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 434134 (mod 8388608): B = 4097004302098 (mod 79164837199872), clock 43, endpoint 43849582733 + 847288609443 z. -/
def route1729 : Chain :=
  ⟨⟨4097004302098, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4097004302098 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 434307 (mod 8388608): B = 4098636934930 (mod 79164837199872), clock 43, endpoint 43867056539 + 847288609443 z. -/
def route1730 : Chain :=
  ⟨⟨4098636934930, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4098636934930 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 434487 (mod 8388608): B = 4100335628050 (mod 79164837199872), clock 43, endpoint 4876137488 + 94143178827 z. -/
def route1731 : Chain :=
  ⟨⟨4100335628050, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4100335628050 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 434499 (mod 8388608): B = 4100448874258 (mod 79164837199872), clock 43, endpoint 14628816479 + 282429536481 z. -/
def route1732 : Chain :=
  ⟨⟨4100448874258, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4100448874258 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 434802 (mod 8388608): B = 4103308341010 (mod 79164837199872), clock 43, endpoint 4879672652 + 94143178827 z. -/
def route1733 : Chain :=
  ⟨⟨4103308341010, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4103308341010 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 435040 (mod 8388608): B = 4105554390802 (mod 79164837199872), clock 43, endpoint 1627447889 + 31381059609 z. -/
def route1734 : Chain :=
  ⟨⟨4105554390802, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4105554390802 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 435143 (mod 8388608): B = 4106526420754 (mod 79164837199872), clock 43, endpoint 43951496447 + 847288609443 z. -/
def route1735 : Chain :=
  ⟨⟨4106526420754, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4106526420754 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 435212 (mod 8388608): B = 4107177586450 (mod 79164837199872), clock 43, endpoint 43958465768 + 847288609443 z. -/
def route1736 : Chain :=
  ⟨⟨4107177586450, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4107177586450 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 435378 (mod 8388608): B = 4108744158994 (mod 79164837199872), clock 43, endpoint 1628712317 + 31381059609 z. -/
def route1737 : Chain :=
  ⟨⟨4108744158994, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4108744158994 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 435741 (mod 8388608): B = 4112169856786 (mod 79164837199872), clock 43, endpoint 14670632414 + 282429536481 z. -/
def route1738 : Chain :=
  ⟨⟨4112169856786, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4112169856786 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 436050 (mod 8388608): B = 4115085946642 (mod 79164837199872), clock 43, endpoint 4893678632 + 94143178827 z. -/
def route1739 : Chain :=
  ⟨⟨4115085946642, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4115085946642 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 436955 (mod 8388608): B = 4123626598162 (mod 79164837199872), clock 43, endpoint 4903835213 + 94143178827 z. -/
def route1740 : Chain :=
  ⟨⟨4123626598162, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4123626598162 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 437037 (mod 8388608): B = 4124400447250 (mod 79164837199872), clock 43, endpoint 4904755478 + 94143178827 z. -/
def route1741 : Chain :=
  ⟨⟨4124400447250, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4124400447250 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 437284 (mod 8388608): B = 4126731431698 (mod 79164837199872), clock 43, endpoint 14722582484 + 282429536481 z. -/
def route1742 : Chain :=
  ⟨⟨4126731431698, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4126731431698 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 437355 (mod 8388608): B = 4127401471762 (mod 79164837199872), clock 43, endpoint 14724972929 + 282429536481 z. -/
def route1743 : Chain :=
  ⟨⟨4127401471762, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4127401471762 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 437549 (mod 8388608): B = 4129232285458 (mod 79164837199872), clock 43, endpoint 4910501522 + 94143178827 z. -/
def route1744 : Chain :=
  ⟨⟨4129232285458, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4129232285458 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 438049 (mod 8388608): B = 4133950877458 (mod 79164837199872), clock 43, endpoint 1194615432695 + 22876792454961 z. -/
def route1745 : Chain :=
  ⟨⟨4133950877458, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4133950877458 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 438104 (mod 8388608): B = 4134469922578 (mod 79164837199872), clock 43, endpoint 4916730143 + 94143178827 z. -/
def route1746 : Chain :=
  ⟨⟨4134469922578, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4134469922578 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 438433 (mod 8388608): B = 4137574756114 (mod 79164837199872), clock 43, endpoint 14761267274 + 282429536481 z. -/
def route1747 : Chain :=
  ⟨⟨4137574756114, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4137574756114 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 439207 (mod 8388608): B = 4144879136530 (mod 79164837199872), clock 43, endpoint 1643036276 + 31381059609 z. -/
def route1748 : Chain :=
  ⟨⟨4144879136530, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4144879136530 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 439308 (mod 8388608): B = 4145832292114 (mod 79164837199872), clock 43, endpoint 44372180909 + 847288609443 z. -/
def route1749 : Chain :=
  ⟨⟨4145832292114, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4145832292114 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 439424 (mod 8388608): B = 4146927005458 (mod 79164837199872), clock 43, endpoint 399455077061 + 7625597484987 z. -/
def route1750 : Chain :=
  ⟨⟨4146927005458, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4146927005458 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 439805 (mod 8388608): B = 4150522572562 (mod 79164837199872), clock 43, endpoint 1645273343 + 31381059609 z. -/
def route1751 : Chain :=
  ⟨⟨4150522572562, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4150522572562 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 440193 (mod 8388608): B = 4154184199954 (mod 79164837199872), clock 43, endpoint 4940174450 + 94143178827 z. -/
def route1752 : Chain :=
  ⟨⟨4154184199954, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4154184199954 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 440601 (mod 8388608): B = 4158034571026 (mod 79164837199872), clock 43, endpoint 1648251110 + 31381059609 z. -/
def route1753 : Chain :=
  ⟨⟨4158034571026, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4158034571026 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 440674 (mod 8388608): B = 4158723485458 (mod 79164837199872), clock 43, endpoint 1648524197 + 31381059609 z. -/
def route1754 : Chain :=
  ⟨⟨4158723485458, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4158723485458 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 441200 (mod 8388608): B = 4163687444242 (mod 79164837199872), clock 43, endpoint 44563281752 + 847288609443 z. -/
def route1755 : Chain :=
  ⟨⟨4163687444242, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163687444242 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 441227 (mod 8388608): B = 4163942248210 (mod 79164837199872), clock 43, endpoint 550197641 + 10460353203 z. -/
def route1756 : Chain :=
  ⟨⟨4163942248210, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163942248210 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 441235 (mod 8388608): B = 4164017745682 (mod 79164837199872), clock 43, endpoint 44566816916 + 847288609443 z. -/
def route1757 : Chain :=
  ⟨⟨4164017745682, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4164017745682 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 441696 (mod 8388608): B = 4168368287506 (mod 79164837199872), clock 43, endpoint 4957042232 + 94143178827 z. -/
def route1758 : Chain :=
  ⟨⟨4168368287506, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4168368287506 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 441782 (mod 8388608): B = 4169179885330 (mod 79164837199872), clock 43, endpoint 1652669129 + 31381059609 z. -/
def route1759 : Chain :=
  ⟨⟨4169179885330, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4169179885330 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 441959 (mod 8388608): B = 4170850266898 (mod 79164837199872), clock 43, endpoint 183703475 + 3486784401 z. -/
def route1760 : Chain :=
  ⟨⟨4170850266898, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4170850266898 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 442088 (mod 8388608): B = 4172067663634 (mod 79164837199872), clock 43, endpoint 14884324634 + 282429536481 z. -/
def route1761 : Chain :=
  ⟨⟨4172067663634, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172067663634 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 442691 (mod 8388608): B = 4177758285586 (mod 79164837199872), clock 43, endpoint 14904626573 + 282429536481 z. -/
def route1762 : Chain :=
  ⟨⟨4177758285586, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4177758285586 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 442743 (mod 8388608): B = 4178249019154 (mod 79164837199872), clock 43, endpoint 44719131962 + 847288609443 z. -/
def route1763 : Chain :=
  ⟨⟨4178249019154, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4178249019154 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 442931 (mod 8388608): B = 4180023209746 (mod 79164837199872), clock 43, endpoint 1656967439 + 31381059609 z. -/
def route1764 : Chain :=
  ⟨⟨4180023209746, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180023209746 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 443154 (mod 8388608): B = 4182127701778 (mod 79164837199872), clock 43, endpoint 4973404988 + 94143178827 z. -/
def route1765 : Chain :=
  ⟨⟨4182127701778, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4182127701778 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 443319 (mod 8388608): B = 4183684837138 (mod 79164837199872), clock 43, endpoint 1658418914 + 31381059609 z. -/
def route1766 : Chain :=
  ⟨⟨4183684837138, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4183684837138 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 443758 (mod 8388608): B = 4187827760914 (mod 79164837199872), clock 43, endpoint 134464955114 + 2541865828329 z. -/
def route1767 : Chain :=
  ⟨⟨4187827760914, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4187827760914 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 443849 (mod 8388608): B = 4188686544658 (mod 79164837199872), clock 43, endpoint 4981204793 + 94143178827 z. -/
def route1768 : Chain :=
  ⟨⟨4188686544658, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4188686544658 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 444188 (mod 8388608): B = 4191885750034 (mod 79164837199872), clock 43, endpoint 14955027905 + 282429536481 z. -/
def route1769 : Chain :=
  ⟨⟨4191885750034, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4191885750034 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 444858 (mod 8388608): B = 4198208663314 (mod 79164837199872), clock 43, endpoint 4992528539 + 94143178827 z. -/
def route1770 : Chain :=
  ⟨⟨4198208663314, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4198208663314 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 446340 (mod 8388608): B = 4212194570002 (mod 79164837199872), clock 43, endpoint 45082445771 + 847288609443 z. -/
def route1771 : Chain :=
  ⟨⟨4212194570002, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212194570002 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 446391 (mod 8388608): B = 4212675866386 (mod 79164837199872), clock 43, endpoint 5009733002 + 94143178827 z. -/
def route1772 : Chain :=
  ⟨⟨4212675866386, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212675866386 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 447151 (mod 8388608): B = 4219848126226 (mod 79164837199872), clock 43, endpoint 185861567 + 3486784401 z. -/
def route1773 : Chain :=
  ⟨⟨4219848126226, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4219848126226 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 447415 (mod 8388608): B = 4222339542802 (mod 79164837199872), clock 43, endpoint 15063675266 + 282429536481 z. -/
def route1774 : Chain :=
  ⟨⟨4222339542802, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4222339542802 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 447470 (mod 8388608): B = 4222858587922 (mod 79164837199872), clock 43, endpoint 5021842340 + 94143178827 z. -/
def route1775 : Chain :=
  ⟨⟨4222858587922, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4222858587922 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 447628 (mod 8388608): B = 4224349662994 (mod 79164837199872), clock 43, endpoint 45212539790 + 847288609443 z. -/
def route1776 : Chain :=
  ⟨⟨4224349662994, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4224349662994 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 447675 (mod 8388608): B = 4224793210642 (mod 79164837199872), clock 43, endpoint 45217287011 + 847288609443 z. -/
def route1777 : Chain :=
  ⟨⟨4224793210642, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4224793210642 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 447979 (mod 8388608): B = 4227662114578 (mod 79164837199872), clock 43, endpoint 1675851572 + 31381059609 z. -/
def route1778 : Chain :=
  ⟨⟨4227662114578, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4227662114578 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 448046 (mod 8388608): B = 4228294405906 (mod 79164837199872), clock 43, endpoint 45254759744 + 847288609443 z. -/
def route1779 : Chain :=
  ⟨⟨4228294405906, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228294405906 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 448083 (mod 8388608): B = 4228643581714 (mod 79164837199872), clock 43, endpoint 558746876 + 10460353203 z. -/
def route1780 : Chain :=
  ⟨⟨4228643581714, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228643581714 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 448641 (mod 8388608): B = 4233909530386 (mod 79164837199872), clock 43, endpoint 1678328057 + 31381059609 z. -/
def route1781 : Chain :=
  ⟨⟨4233909530386, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233909530386 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 448647 (mod 8388608): B = 4233966153490 (mod 79164837199872), clock 43, endpoint 1678350503 + 31381059609 z. -/
def route1782 : Chain :=
  ⟨⟨4233966153490, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233966153490 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 448686 (mod 8388608): B = 4234334203666 (mod 79164837199872), clock 43, endpoint 45319402739 + 847288609443 z. -/
def route1783 : Chain :=
  ⟨⟨4234334203666, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4234334203666 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 449555 (mod 8388608): B = 4242535116562 (mod 79164837199872), clock 43, endpoint 45407175797 + 847288609443 z. -/
def route1784 : Chain :=
  ⟨⟨4242535116562, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4242535116562 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 449683 (mod 8388608): B = 4243743076114 (mod 79164837199872), clock 43, endpoint 45420104393 + 847288609443 z. -/
def route1785 : Chain :=
  ⟨⟨4243743076114, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4243743076114 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 450280 (mod 8388608): B = 4249377074962 (mod 79164837199872), clock 43, endpoint 15160134728 + 282429536481 z. -/
def route1786 : Chain :=
  ⟨⟨4249377074962, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4249377074962 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 450323 (mod 8388608): B = 4249782873874 (mod 79164837199872), clock 43, endpoint 5053860821 + 94143178827 z. -/
def route1787 : Chain :=
  ⟨⟨4249782873874, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4249782873874 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 450481 (mod 8388608): B = 4251273948946 (mod 79164837199872), clock 43, endpoint 15166902044 + 282429536481 z. -/
def route1788 : Chain :=
  ⟨⟨4251273948946, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4251273948946 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 450880 (mod 8388608): B = 4255039385362 (mod 79164837199872), clock 43, endpoint 5060111888 + 94143178827 z. -/
def route1789 : Chain :=
  ⟨⟨4255039385362, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4255039385362 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 451603 (mod 8388608): B = 4261862469394 (mod 79164837199872), clock 43, endpoint 15204677789 + 282429536481 z. -/
def route1790 : Chain :=
  ⟨⟨4261862469394, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4261862469394 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 452088 (mod 8388608): B = 4266439503634 (mod 79164837199872), clock 43, endpoint 1691222987 + 31381059609 z. -/
def route1791 : Chain :=
  ⟨⟨4266439503634, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4266439503634 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 452945 (mod 8388608): B = 4274527170322 (mod 79164837199872), clock 43, endpoint 5083286849 + 94143178827 z. -/
def route1792 : Chain :=
  ⟨⟨4274527170322, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274527170322 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 452957 (mod 8388608): B = 4274640416530 (mod 79164837199872), clock 43, endpoint 1694473841 + 31381059609 z. -/
def route1793 : Chain :=
  ⟨⟨4274640416530, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4274640416530 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 453167 (mod 8388608): B = 4276622225170 (mod 79164837199872), clock 43, endpoint 1695259433 + 31381059609 z. -/
def route1794 : Chain :=
  ⟨⟨4276622225170, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4276622225170 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 453769 (mod 8388608): B = 4282303409938 (mod 79164837199872), clock 43, endpoint 5092534388 + 94143178827 z. -/
def route1795 : Chain :=
  ⟨⟨4282303409938, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4282303409938 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 454068 (mod 8388608): B = 4285125127954 (mod 79164837199872), clock 43, endpoint 45863009885 + 847288609443 z. -/
def route1796 : Chain :=
  ⟨⟨4285125127954, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4285125127954 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 454086 (mod 8388608): B = 4285294997266 (mod 79164837199872), clock 43, endpoint 15288275990 + 282429536481 z. -/
def route1797 : Chain :=
  ⟨⟨4285294997266, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4285294997266 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 454539 (mod 8388608): B = 4289570041618 (mod 79164837199872), clock 43, endpoint 5101175900 + 94143178827 z. -/
def route1798 : Chain :=
  ⟨⟨4289570041618, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4289570041618 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 455917 (mod 8388608): B = 4302574481170 (mod 79164837199872), clock 43, endpoint 1705546946 + 31381059609 z. -/
def route1799 : Chain :=
  ⟨⟨4302574481170, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4302574481170 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 456299 (mod 8388608): B = 4306179485458 (mod 79164837199872), clock 43, endpoint 1706975975 + 31381059609 z. -/
def route1800 : Chain :=
  ⟨⟨4306179485458, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4306179485458 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 456345 (mod 8388608): B = 4306613595922 (mod 79164837199872), clock 43, endpoint 5121444170 + 94143178827 z. -/
def route1801 : Chain :=
  ⟨⟨4306613595922, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4306613595922 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 456417 (mod 8388608): B = 4307293073170 (mod 79164837199872), clock 43, endpoint 5122252208 + 94143178827 z. -/
def route1802 : Chain :=
  ⟨⟨4307293073170, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4307293073170 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 456880 (mod 8388608): B = 4311662489362 (mod 79164837199872), clock 43, endpoint 46147035026 + 847288609443 z. -/
def route1803 : Chain :=
  ⟨⟨4311662489362, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4311662489362 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 457184 (mod 8388608): B = 4314531393298 (mod 79164837199872), clock 43, endpoint 5130860051 + 94143178827 z. -/
def route1804 : Chain :=
  ⟨⟨4314531393298, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4314531393298 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 458569 (mod 8388608): B = 4327601893138 (mod 79164837199872), clock 43, endpoint 15439210640 + 282429536481 z. -/
def route1805 : Chain :=
  ⟨⟨4327601893138, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4327601893138 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 458785 (mod 8388608): B = 4329640324882 (mod 79164837199872), clock 43, endpoint 139018346786 + 2541865828329 z. -/
def route1806 : Chain :=
  ⟨⟨4329640324882, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4329640324882 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 458845 (mod 8388608): B = 4330206555922 (mod 79164837199872), clock 43, endpoint 1716500342 + 31381059609 z. -/
def route1807 : Chain :=
  ⟨⟨4330206555922, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4330206555922 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 458884 (mod 8388608): B = 4330574606098 (mod 79164837199872), clock 43, endpoint 46349448392 + 847288609443 z. -/
def route1808 : Chain :=
  ⟨⟨4330574606098, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4330574606098 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 458921 (mod 8388608): B = 4330923781906 (mod 79164837199872), clock 43, endpoint 1716784652 + 31381059609 z. -/
def route1809 : Chain :=
  ⟨⟨4330923781906, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4330923781906 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 459144 (mod 8388608): B = 4333028273938 (mod 79164837199872), clock 43, endpoint 46375709606 + 847288609443 z. -/
def route1810 : Chain :=
  ⟨⟨4333028273938, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4333028273938 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 460196 (mod 8388608): B = 4342956191506 (mod 79164837199872), clock 43, endpoint 46481966522 + 847288609443 z. -/
def route1811 : Chain :=
  ⟨⟨4342956191506, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4342956191506 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 460432 (mod 8388608): B = 4345183366930 (mod 79164837199872), clock 43, endpoint 46505803625 + 847288609443 z. -/
def route1812 : Chain :=
  ⟨⟨4345183366930, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4345183366930 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 460523 (mod 8388608): B = 4346042150674 (mod 79164837199872), clock 43, endpoint 5168332784 + 94143178827 z. -/
def route1813 : Chain :=
  ⟨⟨4346042150674, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346042150674 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 460539 (mod 8388608): B = 4346193145618 (mod 79164837199872), clock 43, endpoint 46516611125 + 847288609443 z. -/
def route1814 : Chain :=
  ⟨⟨4346193145618, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346193145618 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 460590 (mod 8388608): B = 4346674442002 (mod 79164837199872), clock 43, endpoint 46521762365 + 847288609443 z. -/
def route1815 : Chain :=
  ⟨⟨4346674442002, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346674442002 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 460940 (mod 8388608): B = 4349977456402 (mod 79164837199872), clock 43, endpoint 5173012667 + 94143178827 z. -/
def route1816 : Chain :=
  ⟨⟨4349977456402, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4349977456402 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 461242 (mod 8388608): B = 4352827485970 (mod 79164837199872), clock 43, endpoint 1725467312 + 31381059609 z. -/
def route1817 : Chain :=
  ⟨⟨4352827485970, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4352827485970 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 461756 (mod 8388608): B = 4357678198546 (mod 79164837199872), clock 43, endpoint 15546511271 + 282429536481 z. -/
def route1818 : Chain :=
  ⟨⟨4357678198546, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4357678198546 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 461917 (mod 8388608): B = 4359197585170 (mod 79164837199872), clock 43, endpoint 5183977286 + 94143178827 z. -/
def route1819 : Chain :=
  ⟨⟨4359197585170, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4359197585170 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 462114 (mod 8388608): B = 4361056710418 (mod 79164837199872), clock 43, endpoint 1728729389 + 31381059609 z. -/
def route1820 : Chain :=
  ⟨⟨4361056710418, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4361056710418 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 462210 (mod 8388608): B = 4361962680082 (mod 79164837199872), clock 43, endpoint 15561796646 + 282429536481 z. -/
def route1821 : Chain :=
  ⟨⟨4361962680082, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4361962680082 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 462244 (mod 8388608): B = 4362283544338 (mod 79164837199872), clock 43, endpoint 15562941365 + 282429536481 z. -/
def route1822 : Chain :=
  ⟨⟨4362283544338, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4362283544338 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 462496 (mod 8388608): B = 4364661714706 (mod 79164837199872), clock 43, endpoint 1730158418 + 31381059609 z. -/
def route1823 : Chain :=
  ⟨⟨4364661714706, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4364661714706 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 462507 (mod 8388608): B = 4364765523730 (mod 79164837199872), clock 43, endpoint 5190598703 + 94143178827 z. -/
def route1824 : Chain :=
  ⟨⟨4364765523730, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4364765523730 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 462574 (mod 8388608): B = 4365397815058 (mod 79164837199872), clock 43, endpoint 46722155636 + 847288609443 z. -/
def route1825 : Chain :=
  ⟨⟨4365397815058, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4365397815058 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 462592 (mod 8388608): B = 4365567684370 (mod 79164837199872), clock 43, endpoint 15574657907 + 282429536481 z. -/
def route1826 : Chain :=
  ⟨⟨4365567684370, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4365567684370 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 462620 (mod 8388608): B = 4365831925522 (mod 79164837199872), clock 43, endpoint 46726801850 + 847288609443 z. -/
def route1827 : Chain :=
  ⟨⟨4365831925522, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4365831925522 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 462638 (mod 8388608): B = 4366001794834 (mod 79164837199872), clock 43, endpoint 15576206645 + 282429536481 z. -/
def route1828 : Chain :=
  ⟨⟨4366001794834, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4366001794834 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 462812 (mod 8388608): B = 4367643864850 (mod 79164837199872), clock 43, endpoint 15582064916 + 282429536481 z. -/
def route1829 : Chain :=
  ⟨⟨4367643864850, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4367643864850 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 462847 (mod 8388608): B = 4367974166290 (mod 79164837199872), clock 43, endpoint 15583243304 + 282429536481 z. -/
def route1830 : Chain :=
  ⟨⟨4367974166290, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4367974166290 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 462974 (mod 8388608): B = 4369172688658 (mod 79164837199872), clock 43, endpoint 140287672514 + 2541865828329 z. -/
def route1831 : Chain :=
  ⟨⟨4369172688658, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4369172688658 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 463018 (mod 8388608): B = 4369587924754 (mod 79164837199872), clock 43, endpoint 1732111175 + 31381059609 z. -/
def route1832 : Chain :=
  ⟨⟨4369587924754, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4369587924754 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 463044 (mod 8388608): B = 4369833291538 (mod 79164837199872), clock 43, endpoint 15589875944 + 282429536481 z. -/
def route1833 : Chain :=
  ⟨⟨4369833291538, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4369833291538 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 463090 (mod 8388608): B = 4370267402002 (mod 79164837199872), clock 43, endpoint 140322822140 + 2541865828329 z. -/
def route1834 : Chain :=
  ⟨⟨4370267402002, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4370267402002 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 463122 (mod 8388608): B = 4370569391890 (mod 79164837199872), clock 43, endpoint 577500077 + 10460353203 z. -/
def route1835 : Chain :=
  ⟨⟨4370569391890, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4370569391890 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 463636 (mod 8388608): B = 4375420104466 (mod 79164837199872), clock 43, endpoint 15609807533 + 282429536481 z. -/
def route1836 : Chain :=
  ⟨⟨4375420104466, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4375420104466 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 463676 (mod 8388608): B = 4375797591826 (mod 79164837199872), clock 43, endpoint 46833462785 + 847288609443 z. -/
def route1837 : Chain :=
  ⟨⟨4375797591826, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4375797591826 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 463950 (mod 8388608): B = 4378383380242 (mod 79164837199872), clock 43, endpoint 15620379356 + 282429536481 z. -/
def route1838 : Chain :=
  ⟨⟨4378383380242, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4378383380242 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 464029 (mod 8388608): B = 4379128917778 (mod 79164837199872), clock 43, endpoint 578631080 + 10460353203 z. -/
def route1839 : Chain :=
  ⟨⟨4379128917778, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4379128917778 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 464272 (mod 8388608): B = 4381422153490 (mod 79164837199872), clock 43, endpoint 1736802281 + 31381059609 z. -/
def route1840 : Chain :=
  ⟨⟨4381422153490, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4381422153490 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 464682 (mod 8388608): B = 4385291398930 (mod 79164837199872), clock 43, endpoint 15645024497 + 282429536481 z. -/
def route1841 : Chain :=
  ⟨⟨4385291398930, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4385291398930 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 464735 (mod 8388608): B = 4385791569682 (mod 79164837199872), clock 43, endpoint 5215602971 + 94143178827 z. -/
def route1842 : Chain :=
  ⟨⟨4385791569682, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4385791569682 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 464914 (mod 8388608): B = 4387480825618 (mod 79164837199872), clock 43, endpoint 46958506571 + 847288609443 z. -/
def route1843 : Chain :=
  ⟨⟨4387480825618, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4387480825618 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 464960 (mod 8388608): B = 4387914936082 (mod 79164837199872), clock 43, endpoint 15654384263 + 282429536481 z. -/
def route1844 : Chain :=
  ⟨⟨4387914936082, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4387914936082 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 465259 (mod 8388608): B = 4390736654098 (mod 79164837199872), clock 43, endpoint 5221483688 + 94143178827 z. -/
def route1845 : Chain :=
  ⟨⟨4390736654098, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4390736654098 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 465663 (mod 8388608): B = 4394549276434 (mod 79164837199872), clock 43, endpoint 1742005892 + 31381059609 z. -/
def route1846 : Chain :=
  ⟨⟨4394549276434, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4394549276434 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 465731 (mod 8388608): B = 4395191004946 (mod 79164837199872), clock 43, endpoint 47041027388 + 847288609443 z. -/
def route1847 : Chain :=
  ⟨⟨4395191004946, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4395191004946 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 465746 (mod 8388608): B = 4395332562706 (mod 79164837199872), clock 43, endpoint 5226949163 + 94143178827 z. -/
def route1848 : Chain :=
  ⟨⟨4395332562706, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4395332562706 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 465904 (mod 8388608): B = 4396823637778 (mod 79164837199872), clock 43, endpoint 47058501197 + 847288609443 z. -/
def route1849 : Chain :=
  ⟨⟨4396823637778, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4396823637778 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 465918 (mod 8388608): B = 4396955758354 (mod 79164837199872), clock 43, endpoint 5228879474 + 94143178827 z. -/
def route1850 : Chain :=
  ⟨⟨4396955758354, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4396955758354 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 465934 (mod 8388608): B = 4397106753298 (mod 79164837199872), clock 43, endpoint 15687177113 + 282429536481 z. -/
def route1851 : Chain :=
  ⟨⟨4397106753298, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4397106753298 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 466336 (mod 8388608): B = 4400900501266 (mod 79164837199872), clock 43, endpoint 5233570580 + 94143178827 z. -/
def route1852 : Chain :=
  ⟨⟨4400900501266, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4400900501266 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 466465 (mod 8388608): B = 4402117898002 (mod 79164837199872), clock 43, endpoint 47115164819 + 847288609443 z. -/
def route1853 : Chain :=
  ⟨⟨4402117898002, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4402117898002 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 466631 (mod 8388608): B = 4403684470546 (mod 79164837199872), clock 43, endpoint 15710643866 + 282429536481 z. -/
def route1854 : Chain :=
  ⟨⟨4403684470546, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4403684470546 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 466923 (mod 8388608): B = 4406440128274 (mod 79164837199872), clock 43, endpoint 1746719444 + 31381059609 z. -/
def route1855 : Chain :=
  ⟨⟨4406440128274, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4406440128274 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 467695 (mod 8388608): B = 4413725634322 (mod 79164837199872), clock 43, endpoint 583202477 + 10460353203 z. -/
def route1856 : Chain :=
  ⟨⟨4413725634322, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4413725634322 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 467819 (mod 8388608): B = 4414895845138 (mod 79164837199872), clock 43, endpoint 47251925147 + 847288609443 z. -/
def route1857 : Chain :=
  ⟨⟨4414895845138, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4414895845138 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 468114 (mod 8388608): B = 4417679814418 (mod 79164837199872), clock 43, endpoint 5253524615 + 94143178827 z. -/
def route1858 : Chain :=
  ⟨⟨4417679814418, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4417679814418 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 468146 (mod 8388608): B = 4417981804306 (mod 79164837199872), clock 43, endpoint 47284953680 + 847288609443 z. -/
def route1859 : Chain :=
  ⟨⟨4417981804306, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4417981804306 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 468824 (mod 8388608): B = 4424380215058 (mod 79164837199872), clock 43, endpoint 15784478282 + 282429536481 z. -/
def route1860 : Chain :=
  ⟨⟨4424380215058, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4424380215058 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 468903 (mod 8388608): B = 4425125752594 (mod 79164837199872), clock 43, endpoint 1754126453 + 31381059609 z. -/
def route1861 : Chain :=
  ⟨⟨4425125752594, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425125752594 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 468904 (mod 8388608): B = 4425135189778 (mod 79164837199872), clock 43, endpoint 15787171739 + 282429536481 z. -/
def route1862 : Chain :=
  ⟨⟨4425135189778, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425135189778 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 469014 (mod 8388608): B = 4426173280018 (mod 79164837199872), clock 43, endpoint 47372625731 + 847288609443 z. -/
def route1863 : Chain :=
  ⟨⟨4426173280018, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4426173280018 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 469086 (mod 8388608): B = 4426852757266 (mod 79164837199872), clock 43, endpoint 5264433119 + 94143178827 z. -/
def route1864 : Chain :=
  ⟨⟨4426852757266, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4426852757266 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 469380 (mod 8388608): B = 4429627289362 (mod 79164837199872), clock 43, endpoint 15803197814 + 282429536481 z. -/
def route1865 : Chain :=
  ⟨⟨4429627289362, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4429627289362 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 469678 (mod 8388608): B = 4432439570194 (mod 79164837199872), clock 43, endpoint 5271076982 + 94143178827 z. -/
def route1866 : Chain :=
  ⟨⟨4432439570194, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4432439570194 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 469820 (mod 8388608): B = 4433779650322 (mod 79164837199872), clock 43, endpoint 142362106490 + 2541865828329 z. -/
def route1867 : Chain :=
  ⟨⟨4433779650322, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4433779650322 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 470007 (mod 8388608): B = 4435544403730 (mod 79164837199872), clock 43, endpoint 15824307791 + 282429536481 z. -/
def route1868 : Chain :=
  ⟨⟨4435544403730, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4435544403730 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 470159 (mod 8388608): B = 4436978855698 (mod 79164837199872), clock 43, endpoint 586275014 + 10460353203 z. -/
def route1869 : Chain :=
  ⟨⟨4436978855698, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4436978855698 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 470302 (mod 8388608): B = 4438328373010 (mod 79164837199872), clock 43, endpoint 47502719750 + 847288609443 z. -/
def route1870 : Chain :=
  ⟨⟨4438328373010, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4438328373010 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 470746 (mod 8388608): B = 4442518482706 (mod 79164837199872), clock 43, endpoint 1761020957 + 31381059609 z. -/
def route1871 : Chain :=
  ⟨⟨4442518482706, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4442518482706 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 470784 (mod 8388608): B = 4442877095698 (mod 79164837199872), clock 43, endpoint 15850468001 + 282429536481 z. -/
def route1872 : Chain :=
  ⟨⟨4442877095698, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4442877095698 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 471056 (mod 8388608): B = 4445444009746 (mod 79164837199872), clock 43, endpoint 47578877273 + 847288609443 z. -/
def route1873 : Chain :=
  ⟨⟨4445444009746, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4445444009746 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 471211 (mod 8388608): B = 4446906773266 (mod 79164837199872), clock 43, endpoint 5288281445 + 94143178827 z. -/
def route1874 : Chain :=
  ⟨⟨4446906773266, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446906773266 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 471246 (mod 8388608): B = 4447237074706 (mod 79164837199872), clock 43, endpoint 5288674241 + 94143178827 z. -/
def route1875 : Chain :=
  ⟨⟨4447237074706, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447237074706 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 471346 (mod 8388608): B = 4448180793106 (mod 79164837199872), clock 43, endpoint 428473517654 + 7625597484987 z. -/
def route1876 : Chain :=
  ⟨⟨4448180793106, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4448180793106 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 471443 (mod 8388608): B = 4449096199954 (mod 79164837199872), clock 43, endpoint 47617966082 + 847288609443 z. -/
def route1877 : Chain :=
  ⟨⟨4449096199954, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449096199954 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 471491 (mod 8388608): B = 4449549184786 (mod 79164837199872), clock 43, endpoint 142868442917 + 2541865828329 z. -/
def route1878 : Chain :=
  ⟨⟨4449549184786, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449549184786 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 471535 (mod 8388608): B = 4449964420882 (mod 79164837199872), clock 43, endpoint 5291917616 + 94143178827 z. -/
def route1879 : Chain :=
  ⟨⟨4449964420882, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4449964420882 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 471871 (mod 8388608): B = 4453135314706 (mod 79164837199872), clock 43, endpoint 5295688454 + 94143178827 z. -/
def route1880 : Chain :=
  ⟨⟨4453135314706, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4453135314706 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 472287 (mod 8388608): B = 4457061183250 (mod 79164837199872), clock 43, endpoint 47703214028 + 847288609443 z. -/
def route1881 : Chain :=
  ⟨⟨4457061183250, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4457061183250 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 472408 (mod 8388608): B = 4458203082514 (mod 79164837199872), clock 43, endpoint 143146306775 + 2541865828329 z. -/
def route1882 : Chain :=
  ⟨⟨4458203082514, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4458203082514 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 472792 (mod 8388608): B = 4461826961170 (mod 79164837199872), clock 43, endpoint 15918073796 + 282429536481 z. -/
def route1883 : Chain :=
  ⟨⟨4461826961170, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4461826961170 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 473020 (mod 8388608): B = 4463978639122 (mod 79164837199872), clock 43, endpoint 5308583384 + 94143178827 z. -/
def route1884 : Chain :=
  ⟨⟨4463978639122, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4463978639122 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 473711 (mod 8388608): B = 4470499733266 (mod 79164837199872), clock 43, endpoint 590704256 + 10460353203 z. -/
def route1885 : Chain :=
  ⟨⟨4470499733266, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4470499733266 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 474099 (mod 8388608): B = 4474161360658 (mod 79164837199872), clock 43, endpoint 5320692722 + 94143178827 z. -/
def route1886 : Chain :=
  ⟨⟨4474161360658, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4474161360658 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 474126 (mod 8388608): B = 4474416164626 (mod 79164837199872), clock 43, endpoint 15962987207 + 282429536481 z. -/
def route1887 : Chain :=
  ⟨⟨4474416164626, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4474416164626 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 474505 (mod 8388608): B = 4477992857362 (mod 79164837199872), clock 43, endpoint 1775083052 + 31381059609 z. -/
def route1888 : Chain :=
  ⟨⟨4477992857362, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4477992857362 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 474591 (mod 8388608): B = 4478804455186 (mod 79164837199872), clock 43, endpoint 5326214312 + 94143178827 z. -/
def route1889 : Chain :=
  ⟨⟨4478804455186, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4478804455186 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 474857 (mod 8388608): B = 4481314746130 (mod 79164837199872), clock 43, endpoint 592133285 + 10460353203 z. -/
def route1890 : Chain :=
  ⟨⟨4481314746130, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4481314746130 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 475139 (mod 8388608): B = 4483976032018 (mod 79164837199872), clock 43, endpoint 15997093118 + 282429536481 z. -/
def route1891 : Chain :=
  ⟨⟨4483976032018, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4483976032018 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 475280 (mod 8388608): B = 4485306674962 (mod 79164837199872), clock 43, endpoint 48005521013 + 847288609443 z. -/
def route1892 : Chain :=
  ⟨⟨4485306674962, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4485306674962 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 475377 (mod 8388608): B = 4486222081810 (mod 79164837199872), clock 43, endpoint 1778345129 + 31381059609 z. -/
def route1893 : Chain :=
  ⟨⟨4486222081810, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4486222081810 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 475689 (mod 8388608): B = 4489166483218 (mod 79164837199872), clock 43, endpoint 1779512294 + 31381059609 z. -/
def route1894 : Chain :=
  ⟨⟨4489166483218, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4489166483218 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 476065 (mod 8388608): B = 4492714864402 (mod 79164837199872), clock 43, endpoint 16028269895 + 282429536481 z. -/
def route1895 : Chain :=
  ⟨⟨4492714864402, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4492714864402 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 476179 (mod 8388608): B = 4493790703378 (mod 79164837199872), clock 43, endpoint 144288972641 + 2541865828329 z. -/
def route1896 : Chain :=
  ⟨⟨4493790703378, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4493790703378 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 476351 (mod 8388608): B = 4495413899026 (mod 79164837199872), clock 43, endpoint 1781988779 + 31381059609 z. -/
def route1897 : Chain :=
  ⟨⟨4495413899026, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4495413899026 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 476656 (mod 8388608): B = 4498292240146 (mod 79164837199872), clock 43, endpoint 16048167815 + 282429536481 z. -/
def route1898 : Chain :=
  ⟨⟨4498292240146, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4498292240146 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 476733 (mod 8388608): B = 4499018903314 (mod 79164837199872), clock 43, endpoint 1783417808 + 31381059609 z. -/
def route1899 : Chain :=
  ⟨⟨4499018903314, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4499018903314 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 477812 (mod 8388608): B = 4509201624850 (mod 79164837199872), clock 43, endpoint 1787454254 + 31381059609 z. -/
def route1900 : Chain :=
  ⟨⟨4509201624850, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4509201624850 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 477981 (mod 8388608): B = 4510796508946 (mod 79164837199872), clock 43, endpoint 16092778214 + 282429536481 z. -/
def route1901 : Chain :=
  ⟨⟨4510796508946, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4510796508946 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 477998 (mod 8388608): B = 4510956941074 (mod 79164837199872), clock 43, endpoint 5364450191 + 94143178827 z. -/
def route1902 : Chain :=
  ⟨⟨4510956941074, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4510956941074 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 478686 (mod 8388608): B = 4517449723666 (mod 79164837199872), clock 43, endpoint 16116514310 + 282429536481 z. -/
def route1903 : Chain :=
  ⟨⟨4517449723666, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4517449723666 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 478687 (mod 8388608): B = 4517459160850 (mod 79164837199872), clock 43, endpoint 1790727554 + 31381059609 z. -/
def route1904 : Chain :=
  ⟨⟨4517459160850, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4517459160850 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 479058 (mod 8388608): B = 4520960356114 (mod 79164837199872), clock 43, endpoint 16129038890 + 282429536481 z. -/
def route1905 : Chain :=
  ⟨⟨4520960356114, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4520960356114 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 479311 (mod 8388608): B = 4523347963666 (mod 79164837199872), clock 43, endpoint 1793061884 + 31381059609 z. -/
def route1906 : Chain :=
  ⟨⟨4523347963666, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4523347963666 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 479566 (mod 8388608): B = 4525754445586 (mod 79164837199872), clock 43, endpoint 5382047450 + 94143178827 z. -/
def route1907 : Chain :=
  ⟨⟨4525754445586, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4525754445586 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 479963 (mod 8388608): B = 4529501007634 (mod 79164837199872), clock 43, endpoint 16159508633 + 282429536481 z. -/
def route1908 : Chain :=
  ⟨⟨4529501007634, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4529501007634 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 479998 (mod 8388608): B = 4529831309074 (mod 79164837199872), clock 43, endpoint 16160687021 + 282429536481 z. -/
def route1909 : Chain :=
  ⟨⟨4529831309074, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4529831309074 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 480244 (mod 8388608): B = 4532152856338 (mod 79164837199872), clock 43, endpoint 145520724629 + 2541865828329 z. -/
def route1910 : Chain :=
  ⟨⟨4532152856338, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4532152856338 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 481008 (mod 8388608): B = 4539362864914 (mod 79164837199872), clock 43, endpoint 16194691928 + 282429536481 z. -/
def route1911 : Chain :=
  ⟨⟨4539362864914, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539362864914 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 481112 (mod 8388608): B = 4540344332050 (mod 79164837199872), clock 43, endpoint 16198193423 + 282429536481 z. -/
def route1912 : Chain :=
  ⟨⟨4540344332050, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4540344332050 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 481294 (mod 8388608): B = 4542061899538 (mod 79164837199872), clock 43, endpoint 1800480116 + 31381059609 z. -/
def route1913 : Chain :=
  ⟨⟨4542061899538, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4542061899538 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 481377 (mod 8388608): B = 4542845185810 (mod 79164837199872), clock 43, endpoint 5402371835 + 94143178827 z. -/
def route1914 : Chain :=
  ⟨⟨4542845185810, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4542845185810 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 481680 (mod 8388608): B = 4545704652562 (mod 79164837199872), clock 43, endpoint 16217316974 + 282429536481 z. -/
def route1915 : Chain :=
  ⟨⟨4545704652562, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4545704652562 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 482153 (mod 8388608): B = 4550168440594 (mod 79164837199872), clock 43, endpoint 5411080685 + 94143178827 z. -/
def route1916 : Chain :=
  ⟨⟨4550168440594, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4550168440594 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 482679 (mod 8388608): B = 4555132399378 (mod 79164837199872), clock 43, endpoint 16250951531 + 282429536481 z. -/
def route1917 : Chain :=
  ⟨⟨4555132399378, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4555132399378 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 482838 (mod 8388608): B = 4556632911634 (mod 79164837199872), clock 43, endpoint 5418768260 + 94143178827 z. -/
def route1918 : Chain :=
  ⟨⟨4556632911634, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4556632911634 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 483060 (mod 8388608): B = 4558727966482 (mod 79164837199872), clock 43, endpoint 146374012109 + 2541865828329 z. -/
def route1919 : Chain :=
  ⟨⟨4558727966482, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4558727966482 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 483146 (mod 8388608): B = 4559539564306 (mod 79164837199872), clock 43, endpoint 1807408289 + 31381059609 z. -/
def route1920 : Chain :=
  ⟨⟨4559539564306, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4559539564306 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 483522 (mod 8388608): B = 4563087945490 (mod 79164837199872), clock 43, endpoint 1808814872 + 31381059609 z. -/
def route1921 : Chain :=
  ⟨⟨4563087945490, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4563087945490 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 483535 (mod 8388608): B = 4563210628882 (mod 79164837199872), clock 43, endpoint 5426590511 + 94143178827 z. -/
def route1922 : Chain :=
  ⟨⟨4563210628882, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4563210628882 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 483862 (mod 8388608): B = 4566296588050 (mod 79164837199872), clock 43, endpoint 16290781040 + 282429536481 z. -/
def route1923 : Chain :=
  ⟨⟨4566296588050, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4566296588050 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 484604 (mod 8388608): B = 4573298978578 (mod 79164837199872), clock 43, endpoint 16315762862 + 282429536481 z. -/
def route1924 : Chain :=
  ⟨⟨4573298978578, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4573298978578 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 484666 (mod 8388608): B = 4573884083986 (mod 79164837199872), clock 43, endpoint 16317850292 + 282429536481 z. -/
def route1925 : Chain :=
  ⟨⟨4573884083986, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4573884083986 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 484987 (mod 8388608): B = 4576913420050 (mod 79164837199872), clock 43, endpoint 16328657792 + 282429536481 z. -/
def route1926 : Chain :=
  ⟨⟨4576913420050, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4576913420050 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 485138 (mod 8388608): B = 4578338434834 (mod 79164837199872), clock 43, endpoint 16333741694 + 282429536481 z. -/
def route1927 : Chain :=
  ⟨⟨4578338434834, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4578338434834 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 485335 (mod 8388608): B = 4580197560082 (mod 79164837199872), clock 43, endpoint 16340374334 + 282429536481 z. -/
def route1928 : Chain :=
  ⟨⟨4580197560082, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4580197560082 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 485499 (mod 8388608): B = 4581745258258 (mod 79164837199872), clock 43, endpoint 16345895924 + 282429536481 z. -/
def route1929 : Chain :=
  ⟨⟨4581745258258, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4581745258258 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 485538 (mod 8388608): B = 4582113308434 (mod 79164837199872), clock 43, endpoint 49041626951 + 847288609443 z. -/
def route1930 : Chain :=
  ⟨⟨4582113308434, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4582113308434 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 485575 (mod 8388608): B = 4582462484242 (mod 79164837199872), clock 43, endpoint 1816494968 + 31381059609 z. -/
def route1931 : Chain :=
  ⟨⟨4582462484242, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4582462484242 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 485995 (mod 8388608): B = 4586426101522 (mod 79164837199872), clock 43, endpoint 1818066152 + 31381059609 z. -/
def route1932 : Chain :=
  ⟨⟨4586426101522, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4586426101522 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 486907 (mod 8388608): B = 4595032813330 (mod 79164837199872), clock 43, endpoint 49179902348 + 847288609443 z. -/
def route1933 : Chain :=
  ⟨⟨4595032813330, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595032813330 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 487169 (mod 8388608): B = 4597505355538 (mod 79164837199872), clock 43, endpoint 16402121858 + 282429536481 z. -/
def route1934 : Chain :=
  ⟨⟨4597505355538, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4597505355538 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 487851 (mod 8388608): B = 4603941515026 (mod 79164837199872), clock 43, endpoint 5475027863 + 94143178827 z. -/
def route1935 : Chain :=
  ⟨⟨4603941515026, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4603941515026 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 487954 (mod 8388608): B = 4604913544978 (mod 79164837199872), clock 43, endpoint 5476183805 + 94143178827 z. -/
def route1936 : Chain :=
  ⟨⟨4604913544978, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4604913544978 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 487969 (mod 8388608): B = 4605055102738 (mod 79164837199872), clock 43, endpoint 147861507935 + 2541865828329 z. -/
def route1937 : Chain :=
  ⟨⟨4605055102738, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4605055102738 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 488430 (mod 8388608): B = 4609405644562 (mod 79164837199872), clock 43, endpoint 1827175277 + 31381059609 z. -/
def route1938 : Chain :=
  ⟨⟨4609405644562, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4609405644562 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 488809 (mod 8388608): B = 4612982337298 (mod 79164837199872), clock 43, endpoint 16457337749 + 282429536481 z. -/
def route1939 : Chain :=
  ⟨⟨4612982337298, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612982337298 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 489119 (mod 8388608): B = 4615907864338 (mod 79164837199872), clock 43, endpoint 16467774896 + 282429536481 z. -/
def route1940 : Chain :=
  ⟨⟨4615907864338, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4615907864338 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 489304 (mod 8388608): B = 4617653743378 (mod 79164837199872), clock 43, endpoint 16474003517 + 282429536481 z. -/
def route1941 : Chain :=
  ⟨⟨4617653743378, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4617653743378 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 489364 (mod 8388608): B = 4618219974418 (mod 79164837199872), clock 43, endpoint 49428070829 + 847288609443 z. -/
def route1942 : Chain :=
  ⟨⟨4618219974418, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4618219974418 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 489764 (mod 8388608): B = 4621994848018 (mod 79164837199872), clock 43, endpoint 5496496967 + 94143178827 z. -/
def route1943 : Chain :=
  ⟨⟨4621994848018, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4621994848018 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 489897 (mod 8388608): B = 4623249993490 (mod 79164837199872), clock 43, endpoint 1832663198 + 31381059609 z. -/
def route1944 : Chain :=
  ⟨⟨4623249993490, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4623249993490 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 490146 (mod 8388608): B = 4625599852306 (mod 79164837199872), clock 43, endpoint 49507056488 + 847288609443 z. -/
def route1945 : Chain :=
  ⟨⟨4625599852306, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4625599852306 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 490878 (mod 8388608): B = 4632507870994 (mod 79164837199872), clock 43, endpoint 5508999101 + 94143178827 z. -/
def route1946 : Chain :=
  ⟨⟨4632507870994, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4632507870994 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 490998 (mod 8388608): B = 4633640333074 (mod 79164837199872), clock 43, endpoint 16531037489 + 282429536481 z. -/
def route1947 : Chain :=
  ⟨⟨4633640333074, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4633640333074 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 491044 (mod 8388608): B = 4634074443538 (mod 79164837199872), clock 43, endpoint 16532586227 + 282429536481 z. -/
def route1948 : Chain :=
  ⟨⟨4634074443538, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4634074443538 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 491110 (mod 8388608): B = 4634697297682 (mod 79164837199872), clock 43, endpoint 1837200926 + 31381059609 z. -/
def route1949 : Chain :=
  ⟨⟨4634697297682, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4634697297682 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 491119 (mod 8388608): B = 4634782232338 (mod 79164837199872), clock 43, endpoint 1837234595 + 31381059609 z. -/
def route1950 : Chain :=
  ⟨⟨4634782232338, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4634782232338 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 491454 (mod 8388608): B = 4637943688978 (mod 79164837199872), clock 43, endpoint 16546390202 + 282429536481 z. -/
def route1951 : Chain :=
  ⟨⟨4637943688978, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4637943688978 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 491520 (mod 8388608): B = 4638566543122 (mod 79164837199872), clock 43, endpoint 16548612302 + 282429536481 z. -/
def route1952 : Chain :=
  ⟨⟨4638566543122, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4638566543122 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 491920 (mod 8388608): B = 4642341416722 (mod 79164837199872), clock 43, endpoint 49686238775 + 847288609443 z. -/
def route1953 : Chain :=
  ⟨⟨4642341416722, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4642341416722 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 492305 (mod 8388608): B = 4645974732562 (mod 79164837199872), clock 43, endpoint 5525013953 + 94143178827 z. -/
def route1954 : Chain :=
  ⟨⟨4645974732562, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4645974732562 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 492775 (mod 8388608): B = 4650410209042 (mod 79164837199872), clock 43, endpoint 16590865925 + 282429536481 z. -/
def route1955 : Chain :=
  ⟨⟨4650410209042, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4650410209042 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 493144 (mod 8388608): B = 4653892529938 (mod 79164837199872), clock 43, endpoint 5534429834 + 94143178827 z. -/
def route1956 : Chain :=
  ⟨⟨4653892529938, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4653892529938 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 493246 (mod 8388608): B = 4654855122706 (mod 79164837199872), clock 43, endpoint 5535574553 + 94143178827 z. -/
def route1957 : Chain :=
  ⟨⟨4654855122706, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4654855122706 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 494206 (mod 8388608): B = 4663914819346 (mod 79164837199872), clock 43, endpoint 149751406370 + 2541865828329 z. -/
def route1958 : Chain :=
  ⟨⟨4663914819346, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4663914819346 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 494583 (mod 8388608): B = 4667472637714 (mod 79164837199872), clock 43, endpoint 149865642659 + 2541865828329 z. -/
def route1959 : Chain :=
  ⟨⟨4667472637714, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4667472637714 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 494638 (mod 8388608): B = 4667991682834 (mod 79164837199872), clock 43, endpoint 5551196609 + 94143178827 z. -/
def route1960 : Chain :=
  ⟨⟨4667991682834, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4667991682834 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 494817 (mod 8388608): B = 4669680938770 (mod 79164837199872), clock 43, endpoint 49978849313 + 847288609443 z. -/
def route1961 : Chain :=
  ⟨⟨4669680938770, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4669680938770 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 494967 (mod 8388608): B = 4671096516370 (mod 79164837199872), clock 43, endpoint 16664666672 + 282429536481 z. -/
def route1962 : Chain :=
  ⟨⟨4671096516370, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4671096516370 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 495187 (mod 8388608): B = 4673172696850 (mod 79164837199872), clock 43, endpoint 1852452632 + 31381059609 z. -/
def route1963 : Chain :=
  ⟨⟨4673172696850, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673172696850 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 495197 (mod 8388608): B = 4673267068690 (mod 79164837199872), clock 43, endpoint 5557470122 + 94143178827 z. -/
def route1964 : Chain :=
  ⟨⟨4673267068690, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673267068690 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 495227 (mod 8388608): B = 4673550184210 (mod 79164837199872), clock 43, endpoint 50020261229 + 847288609443 z. -/
def route1965 : Chain :=
  ⟨⟨4673550184210, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673550184210 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 495665 (mod 8388608): B = 4677683670802 (mod 79164837199872), clock 43, endpoint 16688167094 + 282429536481 z. -/
def route1966 : Chain :=
  ⟨⟨4677683670802, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4677683670802 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 496583 (mod 8388608): B = 4686347005714 (mod 79164837199872), clock 43, endpoint 16719074522 + 282429536481 z. -/
def route1967 : Chain :=
  ⟨⟨4686347005714, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4686347005714 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 496730 (mod 8388608): B = 4687734271762 (mod 79164837199872), clock 43, endpoint 16724023751 + 282429536481 z. -/
def route1968 : Chain :=
  ⟨⟨4687734271762, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4687734271762 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 496925 (mod 8388608): B = 4689574522642 (mod 79164837199872), clock 43, endpoint 1858954340 + 31381059609 z. -/
def route1969 : Chain :=
  ⟨⟨4689574522642, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4689574522642 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 497482 (mod 8388608): B = 4694831034130 (mod 79164837199872), clock 43, endpoint 1861038029 + 31381059609 z. -/
def route1970 : Chain :=
  ⟨⟨4694831034130, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4694831034130 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 497554 (mod 8388608): B = 4695510511378 (mod 79164837199872), clock 43, endpoint 620435792 + 10460353203 z. -/
def route1971 : Chain :=
  ⟨⟨4695510511378, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4695510511378 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 497804 (mod 8388608): B = 4697869807378 (mod 79164837199872), clock 43, endpoint 50280550274 + 847288609443 z. -/
def route1972 : Chain :=
  ⟨⟨4697869807378, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4697869807378 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 497869 (mod 8388608): B = 4698483224338 (mod 79164837199872), clock 43, endpoint 620828588 + 10460353203 z. -/
def route1973 : Chain :=
  ⟨⟨4698483224338, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4698483224338 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 498030 (mod 8388608): B = 4700002610962 (mod 79164837199872), clock 43, endpoint 16767792443 + 282429536481 z. -/
def route1974 : Chain :=
  ⟨⟨4700002610962, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4700002610962 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 498082 (mod 8388608): B = 4700493344530 (mod 79164837199872), clock 43, endpoint 50308629572 + 847288609443 z. -/
def route1975 : Chain :=
  ⟨⟨4700493344530, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4700493344530 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 498308 (mod 8388608): B = 4702626148114 (mod 79164837199872), clock 43, endpoint 16777152209 + 282429536481 z. -/
def route1976 : Chain :=
  ⟨⟨4702626148114, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702626148114 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 498329 (mod 8388608): B = 4702824328978 (mod 79164837199872), clock 43, endpoint 5592619748 + 94143178827 z. -/
def route1977 : Chain :=
  ⟨⟨4702824328978, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4702824328978 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 499910 (mod 8388608): B = 4717744516882 (mod 79164837199872), clock 43, endpoint 16831088705 + 282429536481 z. -/
def route1978 : Chain :=
  ⟨⟨4717744516882, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4717744516882 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 499997 (mod 8388608): B = 4718565551890 (mod 79164837199872), clock 43, endpoint 50502053522 + 847288609443 z. -/
def route1979 : Chain :=
  ⟨⟨4718565551890, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4718565551890 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 500266 (mod 8388608): B = 4721104154386 (mod 79164837199872), clock 43, endpoint 623817578 + 10460353203 z. -/
def route1980 : Chain :=
  ⟨⟨4721104154386, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4721104154386 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 500525 (mod 8388608): B = 4723548385042 (mod 79164837199872), clock 43, endpoint 5617264889 + 94143178827 z. -/
def route1981 : Chain :=
  ⟨⟨4723548385042, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4723548385042 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 500765 (mod 8388608): B = 4725813309202 (mod 79164837199872), clock 43, endpoint 5619958346 + 94143178827 z. -/
def route1982 : Chain :=
  ⟨⟨4725813309202, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4725813309202 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 501025 (mod 8388608): B = 4728266977042 (mod 79164837199872), clock 43, endpoint 16868628776 + 282429536481 z. -/
def route1983 : Chain :=
  ⟨⟨4728266977042, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4728266977042 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 501168 (mod 8388608): B = 4729616494354 (mod 79164837199872), clock 43, endpoint 50620329992 + 847288609443 z. -/
def route1984 : Chain :=
  ⟨⟨4729616494354, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4729616494354 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 501232 (mod 8388608): B = 4730220474130 (mod 79164837199872), clock 43, endpoint 151880382875 + 2541865828329 z. -/
def route1985 : Chain :=
  ⟨⟨4730220474130, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4730220474130 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 501342 (mod 8388608): B = 4731258564370 (mod 79164837199872), clock 43, endpoint 50637904805 + 847288609443 z. -/
def route1986 : Chain :=
  ⟨⟨4731258564370, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4731258564370 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 501396 (mod 8388608): B = 4731768172306 (mod 79164837199872), clock 43, endpoint 50643359057 + 847288609443 z. -/
def route1987 : Chain :=
  ⟨⟨4731768172306, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4731768172306 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 501563 (mod 8388608): B = 4733344182034 (mod 79164837199872), clock 43, endpoint 50660226839 + 847288609443 z. -/
def route1988 : Chain :=
  ⟨⟨4733344182034, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4733344182034 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 502158 (mod 8388608): B = 4738959306514 (mod 79164837199872), clock 43, endpoint 5635591625 + 94143178827 z. -/
def route1989 : Chain :=
  ⟨⟨4738959306514, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4738959306514 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 502433 (mod 8388608): B = 4741554532114 (mod 79164837199872), clock 43, endpoint 50748100904 + 847288609443 z. -/
def route1990 : Chain :=
  ⟨⟨4741554532114, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741554532114 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 502653 (mod 8388608): B = 4743630712594 (mod 79164837199872), clock 43, endpoint 1880382296 + 31381059609 z. -/
def route1991 : Chain :=
  ⟨⟨4743630712594, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4743630712594 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 502785 (mod 8388608): B = 4744876420882 (mod 79164837199872), clock 43, endpoint 5642628284 + 94143178827 z. -/
def route1992 : Chain :=
  ⟨⟨4744876420882, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4744876420882 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 502877 (mod 8388608): B = 4745744641810 (mod 79164837199872), clock 43, endpoint 1881220259 + 31381059609 z. -/
def route1993 : Chain :=
  ⟨⟨4745744641810, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4745744641810 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 502911 (mod 8388608): B = 4746065506066 (mod 79164837199872), clock 43, endpoint 627115817 + 10460353203 z. -/
def route1994 : Chain :=
  ⟨⟨4746065506066, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4746065506066 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 503159 (mod 8388608): B = 4748405927698 (mod 79164837199872), clock 43, endpoint 16940476766 + 282429536481 z. -/
def route1995 : Chain :=
  ⟨⟨4748405927698, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4748405927698 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 503441 (mod 8388608): B = 4751067213586 (mod 79164837199872), clock 43, endpoint 16949971205 + 282429536481 z. -/
def route1996 : Chain :=
  ⟨⟨4751067213586, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4751067213586 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 503540 (mod 8388608): B = 4752001494802 (mod 79164837199872), clock 43, endpoint 50859913076 + 847288609443 z. -/
def route1997 : Chain :=
  ⟨⟨4752001494802, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4752001494802 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 503547 (mod 8388608): B = 4752067555090 (mod 79164837199872), clock 43, endpoint 50860620110 + 847288609443 z. -/
def route1998 : Chain :=
  ⟨⟨4752067555090, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4752067555090 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 503826 (mod 8388608): B = 4754700529426 (mod 79164837199872), clock 43, endpoint 50888800415 + 847288609443 z. -/
def route1999 : Chain :=
  ⟨⟨4754700529426, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4754700529426 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 504271 (mod 8388608): B = 4758900076306 (mod 79164837199872), clock 43, endpoint 1886435093 + 31381059609 z. -/
def route2000 : Chain :=
  ⟨⟨4758900076306, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4758900076306 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 504344 (mod 8388608): B = 4759588990738 (mod 79164837199872), clock 43, endpoint 1886708180 + 31381059609 z. -/
def route2001 : Chain :=
  ⟨⟨4759588990738, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4759588990738 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 504355 (mod 8388608): B = 4759692799762 (mod 79164837199872), clock 43, endpoint 50942231885 + 847288609443 z. -/
def route2002 : Chain :=
  ⟨⟨4759692799762, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4759692799762 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 504366 (mod 8388608): B = 4759796608786 (mod 79164837199872), clock 43, endpoint 16981114313 + 282429536481 z. -/
def route2003 : Chain :=
  ⟨⟨4759796608786, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4759796608786 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 504507 (mod 8388608): B = 4761127251730 (mod 79164837199872), clock 43, endpoint 16985861534 + 282429536481 z. -/
def route2004 : Chain :=
  ⟨⟨4761127251730, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4761127251730 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 505968 (mod 8388608): B = 4774914977554 (mod 79164837199872), clock 43, endpoint 17035050809 + 282429536481 z. -/
def route2005 : Chain :=
  ⟨⟨4774914977554, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4774914977554 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 506176 (mod 8388608): B = 4776877911826 (mod 79164837199872), clock 43, endpoint 17042053799 + 282429536481 z. -/
def route2006 : Chain :=
  ⟨⟨4776877911826, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4776877911826 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 506195 (mod 8388608): B = 4777057218322 (mod 79164837199872), clock 43, endpoint 5680897832 + 94143178827 z. -/
def route2007 : Chain :=
  ⟨⟨4777057218322, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4777057218322 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 506454 (mod 8388608): B = 4779501448978 (mod 79164837199872), clock 43, endpoint 17051413565 + 282429536481 z. -/
def route2008 : Chain :=
  ⟨⟨4779501448978, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4779501448978 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 506594 (mod 8388608): B = 4780822654738 (mod 79164837199872), clock 43, endpoint 17056127117 + 282429536481 z. -/
def route2009 : Chain :=
  ⟨⟨4780822654738, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4780822654738 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 506686 (mod 8388608): B = 4781690875666 (mod 79164837199872), clock 43, endpoint 17059224593 + 282429536481 z. -/
def route2010 : Chain :=
  ⟨⟨4781690875666, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4781690875666 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 506706 (mod 8388608): B = 4781879619346 (mod 79164837199872), clock 43, endpoint 1895544218 + 31381059609 z. -/
def route2011 : Chain :=
  ⟨⟨4781879619346, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4781879619346 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 506940 (mod 8388608): B = 4784087920402 (mod 79164837199872), clock 43, endpoint 51203328965 + 847288609443 z. -/
def route2012 : Chain :=
  ⟨⟨4784087920402, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4784087920402 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 507370 (mod 8388608): B = 4788145909522 (mod 79164837199872), clock 43, endpoint 632676062 + 10460353203 z. -/
def route2013 : Chain :=
  ⟨⟨4788145909522, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4788145909522 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 507591 (mod 8388608): B = 4790231527186 (mod 79164837199872), clock 43, endpoint 5696564780 + 94143178827 z. -/
def route2014 : Chain :=
  ⟨⟨4790231527186, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4790231527186 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 508587 (mod 8388608): B = 4799630962450 (mod 79164837199872), clock 43, endpoint 51369683663 + 847288609443 z. -/
def route2015 : Chain :=
  ⟨⟨4799630962450, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4799630962450 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 508752 (mod 8388608): B = 4801188097810 (mod 79164837199872), clock 43, endpoint 17128783145 + 282429536481 z. -/
def route2016 : Chain :=
  ⟨⟨4801188097810, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4801188097810 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 508932 (mod 8388608): B = 4802886790930 (mod 79164837199872), clock 43, endpoint 51404530274 + 847288609443 z. -/
def route2017 : Chain :=
  ⟨⟨4802886790930, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4802886790930 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 509170 (mod 8388608): B = 4805132840722 (mod 79164837199872), clock 43, endpoint 17142856463 + 282429536481 z. -/
def route2018 : Chain :=
  ⟨⟨4805132840722, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4805132840722 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 509572 (mod 8388608): B = 4808926588690 (mod 79164837199872), clock 43, endpoint 5718797030 + 94143178827 z. -/
def route2019 : Chain :=
  ⟨⟨4808926588690, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4808926588690 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 510322 (mod 8388608): B = 4816004476690 (mod 79164837199872), clock 43, endpoint 17181642260 + 282429536481 z. -/
def route2020 : Chain :=
  ⟨⟨4816004476690, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4816004476690 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 510651 (mod 8388608): B = 4819109310226 (mod 79164837199872), clock 43, endpoint 5730906368 + 94143178827 z. -/
def route2021 : Chain :=
  ⟨⟨4819109310226, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4819109310226 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 510745 (mod 8388608): B = 4819996405522 (mod 79164837199872), clock 43, endpoint 1910653769 + 31381059609 z. -/
def route2022 : Chain :=
  ⟨⟨4819996405522, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4819996405522 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 510753 (mod 8388608): B = 4820071902994 (mod 79164837199872), clock 43, endpoint 51588459785 + 847288609443 z. -/
def route2023 : Chain :=
  ⟨⟨4820071902994, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4820071902994 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 510852 (mod 8388608): B = 4821006184210 (mod 79164837199872), clock 43, endpoint 17199486416 + 282429536481 z. -/
def route2024 : Chain :=
  ⟨⟨4821006184210, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821006184210 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 510930 (mod 8388608): B = 4821742284562 (mod 79164837199872), clock 43, endpoint 5734037513 + 94143178827 z. -/
def route2025 : Chain :=
  ⟨⟨4821742284562, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821742284562 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 510945 (mod 8388608): B = 4821883842322 (mod 79164837199872), clock 43, endpoint 17202617561 + 282429536481 z. -/
def route2026 : Chain :=
  ⟨⟨4821883842322, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821883842322 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 511133 (mod 8388608): B = 4823658032914 (mod 79164837199872), clock 43, endpoint 1912105244 + 31381059609 z. -/
def route2027 : Chain :=
  ⟨⟨4823658032914, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4823658032914 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 511659 (mod 8388608): B = 4828621991698 (mod 79164837199872), clock 43, endpoint 51679970021 + 847288609443 z. -/
def route2028 : Chain :=
  ⟨⟨4828621991698, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4828621991698 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 511792 (mod 8388608): B = 4829877137170 (mod 79164837199872), clock 43, endpoint 17231134547 + 282429536481 z. -/
def route2029 : Chain :=
  ⟨⟨4829877137170, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4829877137170 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 511837 (mod 8388608): B = 4830301810450 (mod 79164837199872), clock 43, endpoint 5744216540 + 94143178827 z. -/
def route2030 : Chain :=
  ⟨⟨4830301810450, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4830301810450 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 512311 (mod 8388608): B = 4834775035666 (mod 79164837199872), clock 43, endpoint 1916512040 + 31381059609 z. -/
def route2031 : Chain :=
  ⟨⟨4834775035666, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4834775035666 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 512990 (mod 8388608): B = 4841182883602 (mod 79164837199872), clock 43, endpoint 155443221713 + 2541865828329 z. -/
def route2032 : Chain :=
  ⟨⟨4841182883602, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4841182883602 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 514199 (mod 8388608): B = 4852592439058 (mod 79164837199872), clock 43, endpoint 467428696994 + 7625597484987 z. -/
def route2033 : Chain :=
  ⟨⟨4852592439058, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4852592439058 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 514962 (mod 8388608): B = 4859793010450 (mod 79164837199872), clock 43, endpoint 1926429203 + 31381059609 z. -/
def route2034 : Chain :=
  ⟨⟨4859793010450, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859793010450 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 515335 (mod 8388608): B = 4863313080082 (mod 79164837199872), clock 43, endpoint 17350421069 + 282429536481 z. -/
def route2035 : Chain :=
  ⟨⟨4863313080082, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4863313080082 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 515488 (mod 8388608): B = 4864756969234 (mod 79164837199872), clock 43, endpoint 52066716914 + 847288609443 z. -/
def route2036 : Chain :=
  ⟨⟨4864756969234, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4864756969234 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 515644 (mod 8388608): B = 4866229169938 (mod 79164837199872), clock 43, endpoint 17360824547 + 282429536481 z. -/
def route2037 : Chain :=
  ⟨⟨4866229169938, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4866229169938 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 515795 (mod 8388608): B = 4867654184722 (mod 79164837199872), clock 43, endpoint 17365908449 + 282429536481 z. -/
def route2038 : Chain :=
  ⟨⟨4867654184722, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4867654184722 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 515802 (mod 8388608): B = 4867720245010 (mod 79164837199872), clock 43, endpoint 1929571571 + 31381059609 z. -/
def route2039 : Chain :=
  ⟨⟨4867720245010, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4867720245010 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 515835 (mod 8388608): B = 4868031672082 (mod 79164837199872), clock 43, endpoint 468915889799 + 7625597484987 z. -/
def route2040 : Chain :=
  ⟨⟨4868031672082, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4868031672082 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 515838 (mod 8388608): B = 4868059983634 (mod 79164837199872), clock 43, endpoint 5789118728 + 94143178827 z. -/
def route2041 : Chain :=
  ⟨⟨4868059983634, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4868059983634 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 516131 (mod 8388608): B = 4870825078546 (mod 79164837199872), clock 43, endpoint 156394988750 + 2541865828329 z. -/
def route2042 : Chain :=
  ⟨⟨4870825078546, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4870825078546 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 516258 (mod 8388608): B = 4872023600914 (mod 79164837199872), clock 43, endpoint 5793832280 + 94143178827 z. -/
def route2043 : Chain :=
  ⟨⟨4872023600914, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4872023600914 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 516862 (mod 8388608): B = 4877723660050 (mod 79164837199872), clock 43, endpoint 156616491998 + 2541865828329 z. -/
def route2044 : Chain :=
  ⟨⟨4877723660050, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4877723660050 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 517118 (mod 8388608): B = 4880139579154 (mod 79164837199872), clock 43, endpoint 17410451510 + 282429536481 z. -/
def route2045 : Chain :=
  ⟨⟨4880139579154, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4880139579154 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 517126 (mod 8388608): B = 4880215076626 (mod 79164837199872), clock 43, endpoint 5803573619 + 94143178827 z. -/
def route2046 : Chain :=
  ⟨⟨4880215076626, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4880215076626 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 517362 (mod 8388608): B = 4882442252050 (mod 79164837199872), clock 43, endpoint 17418666557 + 282429536481 z. -/
def route2047 : Chain :=
  ⟨⟨4882442252050, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4882442252050 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 517822 (mod 8388608): B = 4886783356690 (mod 79164837199872), clock 43, endpoint 5811384647 + 94143178827 z. -/
def route2048 : Chain :=
  ⟨⟨4886783356690, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4886783356690 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 518798 (mod 8388608): B = 4895994048274 (mod 79164837199872), clock 43, endpoint 5822338043 + 94143178827 z. -/
def route2049 : Chain :=
  ⟨⟨4895994048274, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4895994048274 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 518954 (mod 8388608): B = 4897466248978 (mod 79164837199872), clock 43, endpoint 17472266372 + 282429536481 z. -/
def route2050 : Chain :=
  ⟨⟨4897466248978, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4897466248978 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 519422 (mod 8388608): B = 4901882851090 (mod 79164837199872), clock 43, endpoint 52464069299 + 847288609443 z. -/
def route2051 : Chain :=
  ⟨⟨4901882851090, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4901882851090 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 520227 (mod 8388608): B = 4909479784210 (mod 79164837199872), clock 43, endpoint 157636134173 + 2541865828329 z. -/
def route2052 : Chain :=
  ⟨⟨4909479784210, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4909479784210 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 520379 (mod 8388608): B = 4910914236178 (mod 79164837199872), clock 43, endpoint 17520243590 + 282429536481 z. -/
def route2053 : Chain :=
  ⟨⟨4910914236178, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4910914236178 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 520449 (mod 8388608): B = 4911574839058 (mod 79164837199872), clock 43, endpoint 17522600366 + 282429536481 z. -/
def route2054 : Chain :=
  ⟨⟨4911574839058, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4911574839058 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 520782 (mod 8388608): B = 4914717421330 (mod 79164837199872), clock 43, endpoint 5844603962 + 94143178827 z. -/
def route2055 : Chain :=
  ⟨⟨4914717421330, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4914717421330 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 520790 (mod 8388608): B = 4914792918802 (mod 79164837199872), clock 43, endpoint 52602243689 + 847288609443 z. -/
def route2056 : Chain :=
  ⟨⟨4914792918802, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4914792918802 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 521198 (mod 8388608): B = 4918643289874 (mod 79164837199872), clock 43, endpoint 52643453600 + 847288609443 z. -/
def route2057 : Chain :=
  ⟨⟨4918643289874, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4918643289874 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 521234 (mod 8388608): B = 4918983028498 (mod 79164837199872), clock 43, endpoint 5849676641 + 94143178827 z. -/
def route2058 : Chain :=
  ⟨⟨4918983028498, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4918983028498 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 522078 (mod 8388608): B = 4926948011794 (mod 79164837199872), clock 43, endpoint 52732337708 + 847288609443 z. -/
def route2059 : Chain :=
  ⟨⟨4926948011794, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4926948011794 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 522239 (mod 8388608): B = 4928467398418 (mod 79164837199872), clock 43, endpoint 17582866487 + 282429536481 z. -/
def route2060 : Chain :=
  ⟨⟨4928467398418, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4928467398418 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 522313 (mod 8388608): B = 4929165750034 (mod 79164837199872), clock 43, endpoint 5861785979 + 94143178827 z. -/
def route2061 : Chain :=
  ⟨⟨4929165750034, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4929165750034 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 522364 (mod 8388608): B = 4929647046418 (mod 79164837199872), clock 43, endpoint 52761225044 + 847288609443 z. -/
def route2062 : Chain :=
  ⟨⟨4929647046418, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4929647046418 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 522409 (mod 8388608): B = 4930071719698 (mod 79164837199872), clock 43, endpoint 651429263 + 10460353203 z. -/
def route2063 : Chain :=
  ⟨⟨4930071719698, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4930071719698 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 522591 (mod 8388608): B = 4931789287186 (mod 79164837199872), clock 43, endpoint 1954968635 + 31381059609 z. -/
def route2064 : Chain :=
  ⟨⟨4931789287186, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4931789287186 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 522814 (mod 8388608): B = 4933893779218 (mod 79164837199872), clock 43, endpoint 52806677147 + 847288609443 z. -/
def route2065 : Chain :=
  ⟨⟨4933893779218, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4933893779218 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 522905 (mod 8388608): B = 4934752562962 (mod 79164837199872), clock 43, endpoint 5868429842 + 94143178827 z. -/
def route2066 : Chain :=
  ⟨⟨4934752562962, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4934752562962 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 523392 (mod 8388608): B = 4939348471570 (mod 79164837199872), clock 43, endpoint 5873895317 + 94143178827 z. -/
def route2067 : Chain :=
  ⟨⟨4939348471570, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4939348471570 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 523459 (mod 8388608): B = 4939980762898 (mod 79164837199872), clock 43, endpoint 52871825162 + 847288609443 z. -/
def route2068 : Chain :=
  ⟨⟨4939980762898, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4939980762898 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 523798 (mod 8388608): B = 4943179968274 (mod 79164837199872), clock 43, endpoint 1959483917 + 31381059609 z. -/
def route2069 : Chain :=
  ⟨⟨4943179968274, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4943179968274 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 523984 (mod 8388608): B = 4944935284498 (mod 79164837199872), clock 43, endpoint 5880539180 + 94143178827 z. -/
def route2070 : Chain :=
  ⟨⟨4944935284498, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4944935284498 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 524367 (mod 8388608): B = 4948549725970 (mod 79164837199872), clock 43, endpoint 1961612498 + 31381059609 z. -/
def route2071 : Chain :=
  ⟨⟨4948549725970, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4948549725970 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 524416 (mod 8388608): B = 4949012147986 (mod 79164837199872), clock 43, endpoint 1430149139111 + 22876792454961 z. -/
def route2072 : Chain :=
  ⟨⟨4949012147986, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4949012147986 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 524498 (mod 8388608): B = 4949785997074 (mod 79164837199872), clock 43, endpoint 17658923006 + 282429536481 z. -/
def route2073 : Chain :=
  ⟨⟨4949785997074, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4949785997074 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 525447 (mod 8388608): B = 4958741884690 (mod 79164837199872), clock 43, endpoint 5896958051 + 94143178827 z. -/
def route2074 : Chain :=
  ⟨⟨4958741884690, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4958741884690 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 525587 (mod 8388608): B = 4960063090450 (mod 79164837199872), clock 43, endpoint 5898529235 + 94143178827 z. -/
def route2075 : Chain :=
  ⟨⟨4960063090450, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4960063090450 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 525784 (mod 8388608): B = 4961922215698 (mod 79164837199872), clock 43, endpoint 1966913372 + 31381059609 z. -/
def route2076 : Chain :=
  ⟨⟨4961922215698, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4961922215698 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 525867 (mod 8388608): B = 4962705501970 (mod 79164837199872), clock 43, endpoint 5901671603 + 94143178827 z. -/
def route2077 : Chain :=
  ⟨⟨4962705501970, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4962705501970 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 526074 (mod 8388608): B = 4964658999058 (mod 79164837199872), clock 43, endpoint 5903994710 + 94143178827 z. -/
def route2078 : Chain :=
  ⟨⟨4964658999058, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4964658999058 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 526177 (mod 8388608): B = 4965631029010 (mod 79164837199872), clock 43, endpoint 5905150652 + 94143178827 z. -/
def route2079 : Chain :=
  ⟨⟨4965631029010, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4965631029010 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 526644 (mod 8388608): B = 4970038193938 (mod 79164837199872), clock 43, endpoint 159580575137 + 2541865828329 z. -/
def route2080 : Chain :=
  ⟨⟨4970038193938, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4970038193938 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 527318 (mod 8388608): B = 4976398855954 (mod 79164837199872), clock 43, endpoint 17753867399 + 282429536481 z. -/
def route2081 : Chain :=
  ⟨⟨4976398855954, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4976398855954 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 527471 (mod 8388608): B = 4977842745106 (mod 79164837199872), clock 43, endpoint 5919672881 + 94143178827 z. -/
def route2082 : Chain :=
  ⟨⟨4977842745106, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4977842745106 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 527908 (mod 8388608): B = 4981966794514 (mod 79164837199872), clock 43, endpoint 53321194952 + 847288609443 z. -/
def route2083 : Chain :=
  ⟨⟨4981966794514, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4981966794514 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 527919 (mod 8388608): B = 4982070603538 (mod 79164837199872), clock 43, endpoint 1974900224 + 31381059609 z. -/
def route2084 : Chain :=
  ⟨⟨4982070603538, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4982070603538 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 528142 (mod 8388608): B = 4984175095570 (mod 79164837199872), clock 43, endpoint 17781610016 + 282429536481 z. -/
def route2085 : Chain :=
  ⟨⟨4984175095570, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4984175095570 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 528296 (mod 8388608): B = 4985628421906 (mod 79164837199872), clock 43, endpoint 17786794922 + 282429536481 z. -/
def route2086 : Chain :=
  ⟨⟨4985628421906, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4985628421906 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 528584 (mod 8388608): B = 4988346330898 (mod 79164837199872), clock 43, endpoint 53389474112 + 847288609443 z. -/
def route2087 : Chain :=
  ⟨⟨4988346330898, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4988346330898 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 529022 (mod 8388608): B = 4992479817490 (mod 79164837199872), clock 43, endpoint 53433714158 + 847288609443 z. -/
def route2088 : Chain :=
  ⟨⟨4992479817490, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4992479817490 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 529419 (mod 8388608): B = 4996226379538 (mod 79164837199872), clock 43, endpoint 5941534781 + 94143178827 z. -/
def route2089 : Chain :=
  ⟨⟨4996226379538, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4996226379538 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 529613 (mod 8388608): B = 4998057193234 (mod 79164837199872), clock 43, endpoint 1981237331 + 31381059609 z. -/
def route2090 : Chain :=
  ⟨⟨4998057193234, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4998057193234 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 529779 (mod 8388608): B = 4999623765778 (mod 79164837199872), clock 43, endpoint 17836724900 + 282429536481 z. -/
def route2091 : Chain :=
  ⟨⟨4999623765778, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4999623765778 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 529890 (mod 8388608): B = 5000671293202 (mod 79164837199872), clock 43, endpoint 1982273564 + 31381059609 z. -/
def route2092 : Chain :=
  ⟨⟨5000671293202, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5000671293202 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 530511 (mod 8388608): B = 5006531784466 (mod 79164837199872), clock 43, endpoint 17861370041 + 282429536481 z. -/
def route2093 : Chain :=
  ⟨⟨5006531784466, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006531784466 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 530702 (mod 8388608): B = 5008334286610 (mod 79164837199872), clock 43, endpoint 5955933557 + 94143178827 z. -/
def route2094 : Chain :=
  ⟨⟨5008334286610, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5008334286610 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 530985 (mod 8388608): B = 5011005009682 (mod 79164837199872), clock 43, endpoint 5959109594 + 94143178827 z. -/
def route2095 : Chain :=
  ⟨⟨5011005009682, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5011005009682 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 531067 (mod 8388608): B = 5011778858770 (mod 79164837199872), clock 43, endpoint 53640268715 + 847288609443 z. -/
def route2096 : Chain :=
  ⟨⟨5011778858770, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5011778858770 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 531357 (mod 8388608): B = 5014515642130 (mod 79164837199872), clock 43, endpoint 1987761485 + 31381059609 z. -/
def route2097 : Chain :=
  ⟨⟨5014515642130, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5014515642130 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 531414 (mod 8388608): B = 5015053561618 (mod 79164837199872), clock 43, endpoint 17891772446 + 282429536481 z. -/
def route2098 : Chain :=
  ⟨⟨5015053561618, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5015053561618 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 531611 (mod 8388608): B = 5016912686866 (mod 79164837199872), clock 43, endpoint 17898405086 + 282429536481 z. -/
def route2099 : Chain :=
  ⟨⟨5016912686866, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5016912686866 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 532203 (mod 8388608): B = 5022499499794 (mod 79164837199872), clock 43, endpoint 17918336675 + 282429536481 z. -/
def route2100 : Chain :=
  ⟨⟨5022499499794, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5022499499794 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 532494 (mod 8388608): B = 5025245720338 (mod 79164837199872), clock 43, endpoint 17928134129 + 282429536481 z. -/
def route2101 : Chain :=
  ⟨⟨5025245720338, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5025245720338 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 532573 (mod 8388608): B = 5025991257874 (mod 79164837199872), clock 43, endpoint 1992310436 + 31381059609 z. -/
def route2102 : Chain :=
  ⟨⟨5025991257874, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5025991257874 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 532826 (mod 8388608): B = 5028378865426 (mod 79164837199872), clock 43, endpoint 5979770660 + 94143178827 z. -/
def route2103 : Chain :=
  ⟨⟨5028378865426, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5028378865426 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 533102 (mod 8388608): B = 5030983528210 (mod 79164837199872), clock 43, endpoint 53845813226 + 847288609443 z. -/
def route2104 : Chain :=
  ⟨⟨5030983528210, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5030983528210 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 533348 (mod 8388608): B = 5033305075474 (mod 79164837199872), clock 43, endpoint 5985628931 + 94143178827 z. -/
def route2105 : Chain :=
  ⟨⟨5033305075474, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5033305075474 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 533492 (mod 8388608): B = 5034664029970 (mod 79164837199872), clock 43, endpoint 53885205047 + 847288609443 z. -/
def route2106 : Chain :=
  ⟨⟨5034664029970, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034664029970 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 533515 (mod 8388608): B = 5034881085202 (mod 79164837199872), clock 43, endpoint 1995834377 + 31381059609 z. -/
def route2107 : Chain :=
  ⟨⟨5034881085202, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034881085202 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 533929 (mod 8388608): B = 5038788079378 (mod 79164837199872), clock 43, endpoint 1997383115 + 31381059609 z. -/
def route2108 : Chain :=
  ⟨⟨5038788079378, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5038788079378 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 534173 (mod 8388608): B = 5041090752274 (mod 79164837199872), clock 43, endpoint 666098633 + 10460353203 z. -/
def route2109 : Chain :=
  ⟨⟨5041090752274, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5041090752274 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 534200 (mod 8388608): B = 5041345556242 (mod 79164837199872), clock 43, endpoint 17985572120 + 282429536481 z. -/
def route2110 : Chain :=
  ⟨⟨5041345556242, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5041345556242 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 534203 (mod 8388608): B = 5041373867794 (mod 79164837199872), clock 43, endpoint 17985673127 + 282429536481 z. -/
def route2111 : Chain :=
  ⟨⟨5041373867794, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5041373867794 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 534267 (mod 8388608): B = 5041977847570 (mod 79164837199872), clock 43, endpoint 53963483669 + 847288609443 z. -/
def route2112 : Chain :=
  ⟨⟨5041977847570, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5041977847570 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 534494 (mod 8388608): B = 5044120088338 (mod 79164837199872), clock 43, endpoint 53986411730 + 847288609443 z. -/
def route2113 : Chain :=
  ⟨⟨5044120088338, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5044120088338 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 534810 (mod 8388608): B = 5047102238482 (mod 79164837199872), clock 43, endpoint 6002036579 + 94143178827 z. -/
def route2114 : Chain :=
  ⟨⟨5047102238482, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5047102238482 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 534881 (mod 8388608): B = 5047772278546 (mod 79164837199872), clock 43, endpoint 6002833394 + 94143178827 z. -/
def route2115 : Chain :=
  ⟨⟨5047772278546, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5047772278546 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 535314 (mod 8388608): B = 5051858579218 (mod 79164837199872), clock 43, endpoint 18023078522 + 282429536481 z. -/
def route2116 : Chain :=
  ⟨⟨5051858579218, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5051858579218 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 535364 (mod 8388608): B = 5052330438418 (mod 79164837199872), clock 43, endpoint 486668572157 + 7625597484987 z. -/
def route2117 : Chain :=
  ⟨⟨5052330438418, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5052330438418 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 535975 (mod 8388608): B = 5058096557842 (mod 79164837199872), clock 43, endpoint 18045333218 + 282429536481 z. -/
def route2118 : Chain :=
  ⟨⟨5058096557842, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5058096557842 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 536078 (mod 8388608): B = 5059068587794 (mod 79164837199872), clock 43, endpoint 162439209398 + 2541865828329 z. -/
def route2119 : Chain :=
  ⟨⟨5059068587794, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5059068587794 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 536393 (mod 8388608): B = 5062041300754 (mod 79164837199872), clock 43, endpoint 18059406536 + 282429536481 z. -/
def route2120 : Chain :=
  ⟨⟨5062041300754, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5062041300754 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 536751 (mod 8388608): B = 5065419812626 (mod 79164837199872), clock 43, endpoint 669313325 + 10460353203 z. -/
def route2121 : Chain :=
  ⟨⟨5065419812626, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5065419812626 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 537019 (mod 8388608): B = 5067948977938 (mod 79164837199872), clock 43, endpoint 18080482844 + 282429536481 z. -/
def route2122 : Chain :=
  ⟨⟨5067948977938, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5067948977938 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 537271 (mod 8388608): B = 5070327148306 (mod 79164837199872), clock 43, endpoint 2009885249 + 31381059609 z. -/
def route2123 : Chain :=
  ⟨⟨5070327148306, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5070327148306 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 537850 (mod 8388608): B = 5075791277842 (mod 79164837199872), clock 43, endpoint 6036153716 + 94143178827 z. -/
def route2124 : Chain :=
  ⟨⟨5075791277842, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5075791277842 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 537898 (mod 8388608): B = 5076244262674 (mod 79164837199872), clock 43, endpoint 2012230802 + 31381059609 z. -/
def route2125 : Chain :=
  ⟨⟨5076244262674, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5076244262674 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 538175 (mod 8388608): B = 5078858362642 (mod 79164837199872), clock 43, endpoint 2013267035 + 31381059609 z. -/
def route2126 : Chain :=
  ⟨⟨5078858362642, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5078858362642 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 538314 (mod 8388608): B = 5080170131218 (mod 79164837199872), clock 43, endpoint 223754114 + 3486784401 z. -/
def route2127 : Chain :=
  ⟨⟨5080170131218, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5080170131218 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 538428 (mod 8388608): B = 5081245970194 (mod 79164837199872), clock 43, endpoint 163151292341 + 2541865828329 z. -/
def route2128 : Chain :=
  ⟨⟨5081245970194, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5081245970194 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 539047 (mod 8388608): B = 5087087587090 (mod 79164837199872), clock 43, endpoint 2016529112 + 31381059609 z. -/
def route2129 : Chain :=
  ⟨⟨5087087587090, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5087087587090 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 539081 (mod 8388608): B = 5087408451346 (mod 79164837199872), clock 43, endpoint 672218768 + 10460353203 z. -/
def route2130 : Chain :=
  ⟨⟨5087408451346, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5087408451346 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 539119 (mod 8388608): B = 5087767064338 (mod 79164837199872), clock 43, endpoint 672266153 + 10460353203 z. -/
def route2131 : Chain :=
  ⟨⟨5087767064338, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5087767064338 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 539359 (mod 8388608): B = 5090031988498 (mod 79164837199872), clock 43, endpoint 2017696277 + 31381059609 z. -/
def route2132 : Chain :=
  ⟨⟨5090031988498, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5090031988498 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 539474 (mod 8388608): B = 5091117264658 (mod 79164837199872), clock 43, endpoint 54489415007 + 847288609443 z. -/
def route2133 : Chain :=
  ⟨⟨5091117264658, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5091117264658 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 539531 (mod 8388608): B = 5091655184146 (mod 79164837199872), clock 43, endpoint 18165057428 + 282429536481 z. -/
def route2134 : Chain :=
  ⟨⟨5091655184146, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5091655184146 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 539614 (mod 8388608): B = 5092438470418 (mod 79164837199872), clock 43, endpoint 6055950629 + 94143178827 z. -/
def route2135 : Chain :=
  ⟨⟨5092438470418, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5092438470418 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 539664 (mod 8388608): B = 5092910329618 (mod 79164837199872), clock 43, endpoint 18169535297 + 282429536481 z. -/
def route2136 : Chain :=
  ⟨⟨5092910329618, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5092910329618 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 540381 (mod 8388608): B = 5099676790546 (mod 79164837199872), clock 43, endpoint 54581026250 + 847288609443 z. -/
def route2137 : Chain :=
  ⟨⟨5099676790546, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5099676790546 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 540543 (mod 8388608): B = 5101205614354 (mod 79164837199872), clock 43, endpoint 2022125519 + 31381059609 z. -/
def route2138 : Chain :=
  ⟨⟨5101205614354, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5101205614354 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 540702 (mod 8388608): B = 5102706126610 (mod 79164837199872), clock 43, endpoint 54613448741 + 847288609443 z. -/
def route2139 : Chain :=
  ⟨⟨5102706126610, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5102706126610 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 541007 (mod 8388608): B = 5105584467730 (mod 79164837199872), clock 43, endpoint 6071583908 + 94143178827 z. -/
def route2140 : Chain :=
  ⟨⟨5105584467730, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5105584467730 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 541998 (mod 8388608): B = 5114936717074 (mod 79164837199872), clock 43, endpoint 18248116934 + 282429536481 z. -/
def route2141 : Chain :=
  ⟨⟨5114936717074, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5114936717074 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 542190 (mod 8388608): B = 5116748656402 (mod 79164837199872), clock 43, endpoint 6084860411 + 94143178827 z. -/
def route2142 : Chain :=
  ⟨⟨5116748656402, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5116748656402 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 542452 (mod 8388608): B = 5119221198610 (mod 79164837199872), clock 43, endpoint 164370620756 + 2541865828329 z. -/
def route2143 : Chain :=
  ⟨⟨5119221198610, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5119221198610 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 542959 (mod 8388608): B = 5124005850898 (mod 79164837199872), clock 43, endpoint 6093490700 + 94143178827 z. -/
def route2144 : Chain :=
  ⟨⟨5124005850898, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5124005850898 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 543226 (mod 8388608): B = 5126525579026 (mod 79164837199872), clock 43, endpoint 2032162391 + 31381059609 z. -/
def route2145 : Chain :=
  ⟨⟨5126525579026, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5126525579026 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 543443 (mod 8388608): B = 5128573447954 (mod 79164837199872), clock 43, endpoint 6098922506 + 94143178827 z. -/
def route2146 : Chain :=
  ⟨⟨5128573447954, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5128573447954 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 543492 (mod 8388608): B = 5129035869970 (mod 79164837199872), clock 43, endpoint 54895251779 + 847288609443 z. -/
def route2147 : Chain :=
  ⟨⟨5129035869970, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5129035869970 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 543745 (mod 8388608): B = 5131423477522 (mod 79164837199872), clock 43, endpoint 2034103925 + 31381059609 z. -/
def route2148 : Chain :=
  ⟨⟨5131423477522, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5131423477522 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 544477 (mod 8388608): B = 5138331496210 (mod 79164837199872), clock 43, endpoint 2036842274 + 31381059609 z. -/
def route2149 : Chain :=
  ⟨⟨5138331496210, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5138331496210 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 544686 (mod 8388608): B = 5140303867666 (mod 79164837199872), clock 43, endpoint 679208042 + 10460353203 z. -/
def route2150 : Chain :=
  ⟨⟨5140303867666, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5140303867666 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 544758 (mod 8388608): B = 5140983344914 (mod 79164837199872), clock 43, endpoint 18341041232 + 282429536481 z. -/
def route2151 : Chain :=
  ⟨⟨5140983344914, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5140983344914 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 544780 (mod 8388608): B = 5141190962962 (mod 79164837199872), clock 43, endpoint 55025345798 + 847288609443 z. -/
def route2152 : Chain :=
  ⟨⟨5141190962962, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5141190962962 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 544782 (mod 8388608): B = 5141209837330 (mod 79164837199872), clock 43, endpoint 18341849270 + 282429536481 z. -/
def route2153 : Chain :=
  ⟨⟨5141209837330, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5141209837330 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 545092 (mod 8388608): B = 5144135364370 (mod 79164837199872), clock 43, endpoint 55056859256 + 847288609443 z. -/
def route2154 : Chain :=
  ⟨⟨5144135364370, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5144135364370 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 545315 (mod 8388608): B = 5146239856402 (mod 79164837199872), clock 43, endpoint 18359794433 + 282429536481 z. -/
def route2155 : Chain :=
  ⟨⟨5146239856402, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5146239856402 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 545431 (mod 8388608): B = 5147334569746 (mod 79164837199872), clock 43, endpoint 18363699947 + 282429536481 z. -/
def route2156 : Chain :=
  ⟨⟨5147334569746, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5147334569746 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 545629 (mod 8388608): B = 5149203132178 (mod 79164837199872), clock 43, endpoint 18370366256 + 282429536481 z. -/
def route2157 : Chain :=
  ⟨⟨5149203132178, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5149203132178 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 546151 (mod 8388608): B = 5154129342226 (mod 79164837199872), clock 43, endpoint 227011619 + 3486784401 z. -/
def route2158 : Chain :=
  ⟨⟨5154129342226, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5154129342226 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 546163 (mod 8388608): B = 5154242588434 (mod 79164837199872), clock 43, endpoint 18388345088 + 282429536481 z. -/
def route2159 : Chain :=
  ⟨⟨5154242588434, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5154242588434 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 546511 (mod 8388608): B = 5157526728466 (mod 79164837199872), clock 43, endpoint 6133353878 + 94143178827 z. -/
def route2160 : Chain :=
  ⟨⟨5157526728466, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5157526728466 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 546771 (mod 8388608): B = 5159980396306 (mod 79164837199872), clock 43, endpoint 55226446103 + 847288609443 z. -/
def route2161 : Chain :=
  ⟨⟨5159980396306, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5159980396306 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 547517 (mod 8388608): B = 5167020535570 (mod 79164837199872), clock 43, endpoint 6144643955 + 94143178827 z. -/
def route2162 : Chain :=
  ⟨⟨5167020535570, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5167020535570 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 548284 (mod 8388608): B = 5174258855698 (mod 79164837199872), clock 43, endpoint 6153251798 + 94143178827 z. -/
def route2163 : Chain :=
  ⟨⟨5174258855698, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5174258855698 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 548481 (mod 8388608): B = 5176117980946 (mod 79164837199872), clock 43, endpoint 2051820893 + 31381059609 z. -/
def route2164 : Chain :=
  ⟨⟨5176117980946, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5176117980946 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 548644 (mod 8388608): B = 5177656241938 (mod 79164837199872), clock 43, endpoint 55415627855 + 847288609443 z. -/
def route2165 : Chain :=
  ⟨⟨5177656241938, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5177656241938 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 548666 (mod 8388608): B = 5177863859986 (mod 79164837199872), clock 43, endpoint 6157538885 + 94143178827 z. -/
def route2166 : Chain :=
  ⟨⟨5177863859986, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5177863859986 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 548670 (mod 8388608): B = 5177901608722 (mod 79164837199872), clock 43, endpoint 55418253977 + 847288609443 z. -/
def route2167 : Chain :=
  ⟨⟨5177901608722, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5177901608722 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 548909 (mod 8388608): B = 5180157095698 (mod 79164837199872), clock 43, endpoint 6160266011 + 94143178827 z. -/
def route2168 : Chain :=
  ⟨⟨5180157095698, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5180157095698 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 549064 (mod 8388608): B = 5181619859218 (mod 79164837199872), clock 43, endpoint 18486016607 + 282429536481 z. -/
def route2169 : Chain :=
  ⟨⟨5181619859218, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5181619859218 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 549214 (mod 8388608): B = 5183035436818 (mod 79164837199872), clock 43, endpoint 18491066840 + 282429536481 z. -/
def route2170 : Chain :=
  ⟨⟨5183035436818, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5183035436818 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 549423 (mod 8388608): B = 5185007808274 (mod 79164837199872), clock 43, endpoint 2055344834 + 31381059609 z. -/
def route2171 : Chain :=
  ⟨⟨5185007808274, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5185007808274 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 549455 (mod 8388608): B = 5185309798162 (mod 79164837199872), clock 43, endpoint 2055464543 + 31381059609 z. -/
def route2172 : Chain :=
  ⟨⟨5185309798162, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5185309798162 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 549818 (mod 8388608): B = 5188735495954 (mod 79164837199872), clock 43, endpoint 18511402448 + 282429536481 z. -/
def route2173 : Chain :=
  ⟨⟨5188735495954, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5188735495954 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 550015 (mod 8388608): B = 5190594621202 (mod 79164837199872), clock 43, endpoint 2057559455 + 31381059609 z. -/
def route2174 : Chain :=
  ⟨⟨5190594621202, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5190594621202 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 550093 (mod 8388608): B = 5191330721554 (mod 79164837199872), clock 43, endpoint 6173553737 + 94143178827 z. -/
def route2175 : Chain :=
  ⟨⟨5191330721554, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5191330721554 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 550440 (mod 8388608): B = 5194605424402 (mod 79164837199872), clock 43, endpoint 6177448028 + 94143178827 z. -/
def route2176 : Chain :=
  ⟨⟨5194605424402, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5194605424402 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 550569 (mod 8388608): B = 5195822821138 (mod 79164837199872), clock 43, endpoint 2059631921 + 31381059609 z. -/
def route2177 : Chain :=
  ⟨⟨5195822821138, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5195822821138 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 550584 (mod 8388608): B = 5195964378898 (mod 79164837199872), clock 43, endpoint 18537192308 + 282429536481 z. -/
def route2178 : Chain :=
  ⟨⟨5195964378898, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5195964378898 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 550959 (mod 8388608): B = 5199503322898 (mod 79164837199872), clock 43, endpoint 687030293 + 10460353203 z. -/
def route2179 : Chain :=
  ⟨⟨5199503322898, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5199503322898 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 551137 (mod 8388608): B = 5201183141650 (mod 79164837199872), clock 43, endpoint 6185270279 + 94143178827 z. -/
def route2180 : Chain :=
  ⟨⟨5201183141650, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5201183141650 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 551521 (mod 8388608): B = 5204807020306 (mod 79164837199872), clock 43, endpoint 6189579812 + 94143178827 z. -/
def route2181 : Chain :=
  ⟨⟨5204807020306, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5204807020306 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 551554 (mod 8388608): B = 5205118447378 (mod 79164837199872), clock 43, endpoint 6189950162 + 94143178827 z. -/
def route2182 : Chain :=
  ⟨⟨5205118447378, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5205118447378 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 551790 (mod 8388608): B = 5207345622802 (mod 79164837199872), clock 43, endpoint 18577796186 + 282429536481 z. -/
def route2183 : Chain :=
  ⟨⟨5207345622802, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5207345622802 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 551964 (mod 8388608): B = 5208987692818 (mod 79164837199872), clock 43, endpoint 18583654457 + 282429536481 z. -/
def route2184 : Chain :=
  ⟨⟨5208987692818, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5208987692818 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 551970 (mod 8388608): B = 5209044315922 (mod 79164837199872), clock 43, endpoint 55751569400 + 847288609443 z. -/
def route2185 : Chain :=
  ⟨⟨5209044315922, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5209044315922 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 552320 (mod 8388608): B = 5212347330322 (mod 79164837199872), clock 43, endpoint 6198546782 + 94143178827 z. -/
def route2186 : Chain :=
  ⟨⟨5212347330322, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5212347330322 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 552347 (mod 8388608): B = 5212602134290 (mod 79164837199872), clock 43, endpoint 18596549387 + 282429536481 z. -/
def route2187 : Chain :=
  ⟨⟨5212602134290, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5212602134290 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 552360 (mod 8388608): B = 5212724817682 (mod 79164837199872), clock 43, endpoint 55790961221 + 847288609443 z. -/
def route2188 : Chain :=
  ⟨⟨5212724817682, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5212724817682 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 553091 (mod 8388608): B = 5219623399186 (mod 79164837199872), clock 43, endpoint 55864795637 + 847288609443 z. -/
def route2189 : Chain :=
  ⟨⟨5219623399186, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5219623399186 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 553118 (mod 8388608): B = 5219878203154 (mod 79164837199872), clock 43, endpoint 55867522763 + 847288609443 z. -/
def route2190 : Chain :=
  ⟨⟨5219878203154, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5219878203154 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 553136 (mod 8388608): B = 5220048072466 (mod 79164837199872), clock 43, endpoint 18623113616 + 282429536481 z. -/
def route2191 : Chain :=
  ⟨⟨5220048072466, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5220048072466 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 553214 (mod 8388608): B = 5220784172818 (mod 79164837199872), clock 43, endpoint 2069526638 + 31381059609 z. -/
def route2192 : Chain :=
  ⟨⟨5220784172818, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5220784172818 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 553262 (mod 8388608): B = 5221237157650 (mod 79164837199872), clock 43, endpoint 6209118605 + 94143178827 z. -/
def route2193 : Chain :=
  ⟨⟨5221237157650, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5221237157650 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 553448 (mod 8388608): B = 5222992473874 (mod 79164837199872), clock 43, endpoint 55900854305 + 847288609443 z. -/
def route2194 : Chain :=
  ⟨⟨5222992473874, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5222992473874 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 553567 (mod 8388608): B = 5224115498770 (mod 79164837199872), clock 43, endpoint 2070847181 + 31381059609 z. -/
def route2195 : Chain :=
  ⟨⟨5224115498770, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224115498770 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 553679 (mod 8388608): B = 5225172463378 (mod 79164837199872), clock 43, endpoint 6213798488 + 94143178827 z. -/
def route2196 : Chain :=
  ⟨⟨5225172463378, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5225172463378 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 554052 (mod 8388608): B = 5228692533010 (mod 79164837199872), clock 43, endpoint 167885583383 + 2541865828329 z. -/
def route2197 : Chain :=
  ⟨⟨5228692533010, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5228692533010 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 554116 (mod 8388608): B = 5229296512786 (mod 79164837199872), clock 43, endpoint 55968325427 + 847288609443 z. -/
def route2198 : Chain :=
  ⟨⟨5229296512786, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5229296512786 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 554227 (mod 8388608): B = 5230344040210 (mod 79164837199872), clock 43, endpoint 18659845649 + 282429536481 z. -/
def route2199 : Chain :=
  ⟨⟨5230344040210, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5230344040210 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 554228 (mod 8388608): B = 5230353477394 (mod 79164837199872), clock 43, endpoint 55979637950 + 847288609443 z. -/
def route2200 : Chain :=
  ⟨⟨5230353477394, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5230353477394 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 554914 (mod 8388608): B = 5236827385618 (mod 79164837199872), clock 43, endpoint 18682975721 + 282429536481 z. -/
def route2201 : Chain :=
  ⟨⟨5236827385618, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5236827385618 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 555353 (mod 8388608): B = 5240970309394 (mod 79164837199872), clock 43, endpoint 6232585358 + 94143178827 z. -/
def route2202 : Chain :=
  ⟨⟨5240970309394, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5240970309394 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 556219 (mod 8388608): B = 5249142910738 (mod 79164837199872), clock 43, endpoint 6242304251 + 94143178827 z. -/
def route2203 : Chain :=
  ⟨⟨5249142910738, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5249142910738 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 556220 (mod 8388608): B = 5249152347922 (mod 79164837199872), clock 43, endpoint 56180839259 + 847288609443 z. -/
def route2204 : Chain :=
  ⟨⟨5249152347922, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5249152347922 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 556313 (mod 8388608): B = 5250030006034 (mod 79164837199872), clock 43, endpoint 231235526 + 3486784401 z. -/
def route2205 : Chain :=
  ⟨⟨5250030006034, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5250030006034 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 556445 (mod 8388608): B = 5251275714322 (mod 79164837199872), clock 43, endpoint 18734521772 + 282429536481 z. -/
def route2206 : Chain :=
  ⟨⟨5251275714322, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5251275714322 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 556690 (mod 8388608): B = 5253587824402 (mod 79164837199872), clock 43, endpoint 18742770488 + 282429536481 z. -/
def route2207 : Chain :=
  ⟨⟨5253587824402, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5253587824402 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 556931 (mod 8388608): B = 5255862185746 (mod 79164837199872), clock 43, endpoint 18750884528 + 282429536481 z. -/
def route2208 : Chain :=
  ⟨⟨5255862185746, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5255862185746 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 556964 (mod 8388608): B = 5256173612818 (mod 79164837199872), clock 43, endpoint 56255986736 + 847288609443 z. -/
def route2209 : Chain :=
  ⟨⟨5256173612818, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5256173612818 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 558297 (mod 8388608): B = 5268753379090 (mod 79164837199872), clock 43, endpoint 2088541703 + 31381059609 z. -/
def route2210 : Chain :=
  ⟨⟨5268753379090, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5268753379090 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 559335 (mod 8388608): B = 5278549176082 (mod 79164837199872), clock 43, endpoint 18831822941 + 282429536481 z. -/
def route2211 : Chain :=
  ⟨⟨5278549176082, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5278549176082 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 559379 (mod 8388608): B = 5278964412178 (mod 79164837199872), clock 43, endpoint 18833304341 + 282429536481 z. -/
def route2212 : Chain :=
  ⟨⟨5278964412178, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5278964412178 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 559518 (mod 8388608): B = 5280276180754 (mod 79164837199872), clock 43, endpoint 18837984224 + 282429536481 z. -/
def route2213 : Chain :=
  ⟨⟨5280276180754, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5280276180754 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 559716 (mod 8388608): B = 5282144743186 (mod 79164837199872), clock 43, endpoint 18844650533 + 282429536481 z. -/
def route2214 : Chain :=
  ⟨⟨5282144743186, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5282144743186 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 559773 (mod 8388608): B = 5282682662674 (mod 79164837199872), clock 43, endpoint 2094063293 + 31381059609 z. -/
def route2215 : Chain :=
  ⟨⟨5282682662674, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5282682662674 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 559787 (mod 8388608): B = 5282814783250 (mod 79164837199872), clock 43, endpoint 18847040978 + 282429536481 z. -/
def route2216 : Chain :=
  ⟨⟨5282814783250, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5282814783250 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 559968 (mod 8388608): B = 5284522913554 (mod 79164837199872), clock 43, endpoint 2094792770 + 31381059609 z. -/
def route2217 : Chain :=
  ⟨⟨5284522913554, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5284522913554 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 560317 (mod 8388608): B = 5287816490770 (mod 79164837199872), clock 43, endpoint 698699450 + 10460353203 z. -/
def route2218 : Chain :=
  ⟨⟨5287816490770, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5287816490770 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 560560 (mod 8388608): B = 5290109726482 (mod 79164837199872), clock 43, endpoint 56619199541 + 847288609443 z. -/
def route2219 : Chain :=
  ⟨⟨5290109726482, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5290109726482 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 560626 (mod 8388608): B = 5290732580626 (mod 79164837199872), clock 43, endpoint 56625865850 + 847288609443 z. -/
def route2220 : Chain :=
  ⟨⟨5290732580626, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5290732580626 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 561058 (mod 8388608): B = 5294809444114 (mod 79164837199872), clock 43, endpoint 6296611097 + 94143178827 z. -/
def route2221 : Chain :=
  ⟨⟨5294809444114, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5294809444114 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 561165 (mod 8388608): B = 5295819222802 (mod 79164837199872), clock 43, endpoint 6297811931 + 94143178827 z. -/
def route2222 : Chain :=
  ⟨⟨5295819222802, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5295819222802 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 562079 (mod 8388608): B = 5304444808978 (mod 79164837199872), clock 43, endpoint 6308069516 + 94143178827 z. -/
def route2223 : Chain :=
  ⟨⟨5304444808978, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5304444808978 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 562209 (mod 8388608): B = 5305671642898 (mod 79164837199872), clock 43, endpoint 56785756247 + 847288609443 z. -/
def route2224 : Chain :=
  ⟨⟨5305671642898, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5305671642898 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 562499 (mod 8388608): B = 5308408426258 (mod 79164837199872), clock 43, endpoint 56815047602 + 847288609443 z. -/
def route2225 : Chain :=
  ⟨⟨5308408426258, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5308408426258 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 562674 (mod 8388608): B = 5310059933458 (mod 79164837199872), clock 43, endpoint 170498170262 + 2541865828329 z. -/
def route2226 : Chain :=
  ⟨⟨5310059933458, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5310059933458 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 562721 (mod 8388608): B = 5310503481106 (mod 79164837199872), clock 43, endpoint 18945823547 + 282429536481 z. -/
def route2227 : Chain :=
  ⟨⟨5310503481106, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5310503481106 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 562833 (mod 8388608): B = 5311560445714 (mod 79164837199872), clock 43, endpoint 6316531463 + 94143178827 z. -/
def route2228 : Chain :=
  ⟨⟨5311560445714, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5311560445714 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 562973 (mod 8388608): B = 5312881651474 (mod 79164837199872), clock 43, endpoint 6318102647 + 94143178827 z. -/
def route2229 : Chain :=
  ⟨⟨5312881651474, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5312881651474 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 563024 (mod 8388608): B = 5313362947858 (mod 79164837199872), clock 43, endpoint 18956025020 + 282429536481 z. -/
def route2230 : Chain :=
  ⟨⟨5313362947858, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5313362947858 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 563239 (mod 8388608): B = 5315391942418 (mod 79164837199872), clock 43, endpoint 702343100 + 10460353203 z. -/
def route2231 : Chain :=
  ⟨⟨5315391942418, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5315391942418 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 564185 (mod 8388608): B = 5324319518482 (mod 79164837199872), clock 43, endpoint 2110568204 + 31381059609 z. -/
def route2232 : Chain :=
  ⟨⟨5324319518482, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5324319518482 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 564400 (mod 8388608): B = 5326348513042 (mod 79164837199872), clock 43, endpoint 6334117499 + 94143178827 z. -/
def route2233 : Chain :=
  ⟨⟨5326348513042, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5326348513042 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 564694 (mod 8388608): B = 5329123045138 (mod 79164837199872), clock 43, endpoint 19012250954 + 282429536481 z. -/
def route2234 : Chain :=
  ⟨⟨5329123045138, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5329123045138 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 564887 (mod 8388608): B = 5330944421650 (mod 79164837199872), clock 43, endpoint 6339582974 + 94143178827 z. -/
def route2235 : Chain :=
  ⟨⟨5330944421650, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5330944421650 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 565293 (mod 8388608): B = 5334775918354 (mod 79164837199872), clock 43, endpoint 2114713136 + 31381059609 z. -/
def route2236 : Chain :=
  ⟨⟨5334775918354, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5334775918354 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 565479 (mod 8388608): B = 5336531234578 (mod 79164837199872), clock 43, endpoint 6346226837 + 94143178827 z. -/
def route2237 : Chain :=
  ⟨⟨5336531234578, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5336531234578 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 565680 (mod 8388608): B = 5338428108562 (mod 79164837199872), clock 43, endpoint 19045447823 + 282429536481 z. -/
def route2238 : Chain :=
  ⟨⟨5338428108562, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5338428108562 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 565968 (mod 8388608): B = 5341146017554 (mod 79164837199872), clock 43, endpoint 6351714758 + 94143178827 z. -/
def route2239 : Chain :=
  ⟨⟨5341146017554, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5341146017554 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 566126 (mod 8388608): B = 5342637092626 (mod 79164837199872), clock 43, endpoint 57181391552 + 847288609443 z. -/
def route2240 : Chain :=
  ⟨⟨5342637092626, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5342637092626 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 566455 (mod 8388608): B = 5345741926162 (mod 79164837199872), clock 43, endpoint 6357180233 + 94143178827 z. -/
def route2241 : Chain :=
  ⟨⟨5345741926162, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5345741926162 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 566724 (mod 8388608): B = 5348280528658 (mod 79164837199872), clock 43, endpoint 19080597449 + 282429536481 z. -/
def route2242 : Chain :=
  ⟨⟨5348280528658, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5348280528658 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 566770 (mod 8388608): B = 5348714639122 (mod 79164837199872), clock 43, endpoint 171739315685 + 2541865828329 z. -/
def route2243 : Chain :=
  ⟨⟨5348714639122, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5348714639122 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 566851 (mod 8388608): B = 5349479051026 (mod 79164837199872), clock 43, endpoint 171763859819 + 2541865828329 z. -/
def route2244 : Chain :=
  ⟨⟨5349479051026, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5349479051026 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 567145 (mod 8388608): B = 5352253583122 (mod 79164837199872), clock 43, endpoint 2121641309 + 31381059609 z. -/
def route2245 : Chain :=
  ⟨⟨5352253583122, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5352253583122 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 567254 (mod 8388608): B = 5353282236178 (mod 79164837199872), clock 43, endpoint 6366147203 + 94143178827 z. -/
def route2246 : Chain :=
  ⟨⟨5353282236178, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5353282236178 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 567534 (mod 8388608): B = 5355924647698 (mod 79164837199872), clock 43, endpoint 57323606132 + 847288609443 z. -/
def route2247 : Chain :=
  ⟨⟨5355924647698, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5355924647698 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 568125 (mod 8388608): B = 5361502023442 (mod 79164837199872), clock 43, endpoint 6375922211 + 94143178827 z. -/
def route2248 : Chain :=
  ⟨⟨5361502023442, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5361502023442 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 568128 (mod 8388608): B = 5361530334994 (mod 79164837199872), clock 43, endpoint 19127867636 + 282429536481 z. -/
def route2249 : Chain :=
  ⟨⟨5361530334994, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5361530334994 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 569962 (mod 8388608): B = 5378838130450 (mod 79164837199872), clock 43, endpoint 2132179463 + 31381059609 z. -/
def route2250 : Chain :=
  ⟨⟨5378838130450, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5378838130450 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 570264 (mod 8388608): B = 5381688160018 (mod 79164837199872), clock 43, endpoint 19199782964 + 282429536481 z. -/
def route2251 : Chain :=
  ⟨⟨5381688160018, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5381688160018 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 570354 (mod 8388608): B = 5382537506578 (mod 79164837199872), clock 43, endpoint 6400937702 + 94143178827 z. -/
def route2252 : Chain :=
  ⟨⟨5382537506578, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5382537506578 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 570786 (mod 8388608): B = 5386614370066 (mod 79164837199872), clock 43, endpoint 19217357777 + 282429536481 z. -/
def route2253 : Chain :=
  ⟨⟨5386614370066, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5386614370066 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 570898 (mod 8388608): B = 5387671334674 (mod 79164837199872), clock 43, endpoint 2135680958 + 31381059609 z. -/
def route2254 : Chain :=
  ⟨⟨5387671334674, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5387671334674 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 571796 (mod 8388608): B = 5396145925906 (mod 79164837199872), clock 43, endpoint 19251362684 + 282429536481 z. -/
def route2255 : Chain :=
  ⟨⟨5396145925906, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5396145925906 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 571919 (mod 8388608): B = 5397306699538 (mod 79164837199872), clock 43, endpoint 6418501292 + 94143178827 z. -/
def route2256 : Chain :=
  ⟨⟨5397306699538, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5397306699538 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 571956 (mod 8388608): B = 5397655875346 (mod 79164837199872), clock 43, endpoint 57770248796 + 847288609443 z. -/
def route2257 : Chain :=
  ⟨⟨5397655875346, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5397655875346 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 572097 (mod 8388608): B = 5398986518290 (mod 79164837199872), clock 43, endpoint 19261496819 + 282429536481 z. -/
def route2258 : Chain :=
  ⟨⟨5398986518290, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5398986518290 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 573085 (mod 8388608): B = 5408310456082 (mod 79164837199872), clock 43, endpoint 173652849236 + 2541865828329 z. -/
def route2259 : Chain :=
  ⟨⟨5408310456082, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5408310456082 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 573416 (mod 8388608): B = 5411434163986 (mod 79164837199872), clock 43, endpoint 6435301736 + 94143178827 z. -/
def route2260 : Chain :=
  ⟨⟨5411434163986, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5411434163986 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 573500 (mod 8388608): B = 5412226887442 (mod 79164837199872), clock 43, endpoint 173778600035 + 2541865828329 z. -/
def route2261 : Chain :=
  ⟨⟨5412226887442, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5412226887442 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 573913 (mod 8388608): B = 5416124444434 (mod 79164837199872), clock 43, endpoint 715653272 + 10460353203 z. -/
def route2262 : Chain :=
  ⟨⟨5416124444434, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5416124444434 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 573952 (mod 8388608): B = 5416492494610 (mod 79164837199872), clock 43, endpoint 57971854124 + 847288609443 z. -/
def route2263 : Chain :=
  ⟨⟨5416492494610, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5416492494610 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 574321 (mod 8388608): B = 5419974815506 (mod 79164837199872), clock 43, endpoint 6445458317 + 94143178827 z. -/
def route2264 : Chain :=
  ⟨⟨5419974815506, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5419974815506 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 574336 (mod 8388608): B = 5420116373266 (mod 79164837199872), clock 43, endpoint 174031919759 + 2541865828329 z. -/
def route2265 : Chain :=
  ⟨⟨5420116373266, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5420116373266 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 574615 (mod 8388608): B = 5422749347602 (mod 79164837199872), clock 43, endpoint 19346273408 + 282429536481 z. -/
def route2266 : Chain :=
  ⟨⟨5422749347602, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5422749347602 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 574651 (mod 8388608): B = 5423089086226 (mod 79164837199872), clock 43, endpoint 19347485465 + 282429536481 z. -/
def route2267 : Chain :=
  ⟨⟨5423089086226, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5423089086226 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 574788 (mod 8388608): B = 5424381980434 (mod 79164837199872), clock 43, endpoint 174168882092 + 2541865828329 z. -/
def route2268 : Chain :=
  ⟨⟨5424381980434, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424381980434 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 574810 (mod 8388608): B = 5424589598482 (mod 79164837199872), clock 43, endpoint 6450946238 + 94143178827 z. -/
def route2269 : Chain :=
  ⟨⟨5424589598482, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424589598482 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 574843 (mod 8388608): B = 5424901025554 (mod 79164837199872), clock 43, endpoint 6451316588 + 94143178827 z. -/
def route2270 : Chain :=
  ⟨⟨5424901025554, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424901025554 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 575102 (mod 8388608): B = 5427345256210 (mod 79164837199872), clock 43, endpoint 19362669833 + 282429536481 z. -/
def route2271 : Chain :=
  ⟨⟨5427345256210, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5427345256210 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 575329 (mod 8388608): B = 5429487496978 (mod 79164837199872), clock 43, endpoint 58110937562 + 847288609443 z. -/
def route2272 : Chain :=
  ⟨⟨5429487496978, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5429487496978 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 575402 (mod 8388608): B = 5430176411410 (mod 79164837199872), clock 43, endpoint 6457590101 + 94143178827 z. -/
def route2273 : Chain :=
  ⟨⟨5430176411410, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5430176411410 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 575539 (mod 8388608): B = 5431469305618 (mod 79164837199872), clock 43, endpoint 6459127616 + 94143178827 z. -/
def route2274 : Chain :=
  ⟨⟨5431469305618, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5431469305618 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 576086 (mod 8388608): B = 5436631445266 (mod 79164837199872), clock 43, endpoint 58187398097 + 847288609443 z. -/
def route2275 : Chain :=
  ⟨⟨5436631445266, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5436631445266 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 576274 (mod 8388608): B = 5438405635858 (mod 79164837199872), clock 43, endpoint 6467376332 + 94143178827 z. -/
def route2276 : Chain :=
  ⟨⟨5438405635858, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5438405635858 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 576616 (mod 8388608): B = 5441633152786 (mod 79164837199872), clock 43, endpoint 58240930574 + 847288609443 z. -/
def route2277 : Chain :=
  ⟨⟨5441633152786, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5441633152786 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23A
