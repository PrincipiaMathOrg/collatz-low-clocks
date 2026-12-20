import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 O: 2278 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23O
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 7840335 (mod 8388608): B = 73990685880082 (mod 79164837199872), clock 43, endpoint 87990054914 + 94143178827 z. -/
def route0 : Chain :=
  ⟨⟨73990685880082, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73990685880082 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 7840572 (mod 8388608): B = 73992922492690 (mod 79164837199872), clock 43, endpoint 791934432320 + 847288609443 z. -/
def route1 : Chain :=
  ⟨⟨73992922492690, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73992922492690 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 7841027 (mod 8388608): B = 73997216411410 (mod 79164837199872), clock 43, endpoint 87997821050 + 94143178827 z. -/
def route2 : Chain :=
  ⟨⟨73997216411410, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73997216411410 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 7841054 (mod 8388608): B = 73997471215378 (mod 79164837199872), clock 43, endpoint 263994372191 + 282429536481 z. -/
def route3 : Chain :=
  ⟨⟨73997471215378, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73997471215378 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 7841481 (mod 8388608): B = 74001500892946 (mod 79164837199872), clock 43, endpoint 88002916175 + 94143178827 z. -/
def route4 : Chain :=
  ⟨⟨74001500892946, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74001500892946 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 7841584 (mod 8388608): B = 74002472922898 (mod 79164837199872), clock 43, endpoint 88004072117 + 94143178827 z. -/
def route5 : Chain :=
  ⟨⟨74002472922898, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74002472922898 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 7842768 (mod 8388608): B = 74013646548754 (mod 79164837199872), clock 43, endpoint 88017359843 + 94143178827 z. -/
def route6 : Chain :=
  ⟨⟨74013646548754, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74013646548754 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 7842800 (mod 8388608): B = 74013948538642 (mod 79164837199872), clock 43, endpoint 792159470732 + 847288609443 z. -/
def route7 : Chain :=
  ⟨⟨74013948538642, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74013948538642 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 7842911 (mod 8388608): B = 74014996066066 (mod 79164837199872), clock 43, endpoint 9779884967 + 10460353203 z. -/
def route8 : Chain :=
  ⟨⟨74014996066066, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74014996066066 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 7843044 (mod 8388608): B = 74016251211538 (mod 79164837199872), clock 43, endpoint 792184115873 + 847288609443 z. -/
def route9 : Chain :=
  ⟨⟨74016251211538, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74016251211538 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 7843135 (mod 8388608): B = 74017109995282 (mod 79164837199872), clock 43, endpoint 264064435766 + 282429536481 z. -/
def route10 : Chain :=
  ⟨⟨74017109995282, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74017109995282 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 7843561 (mod 8388608): B = 74021130235666 (mod 79164837199872), clock 43, endpoint 9780695498 + 10460353203 z. -/
def route11 : Chain :=
  ⟨⟨74021130235666, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74021130235666 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 7843874 (mod 8388608): B = 74024084074258 (mod 79164837199872), clock 43, endpoint 264089316584 + 282429536481 z. -/
def route12 : Chain :=
  ⟨⟨74024084074258, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74024084074258 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 7844081 (mod 8388608): B = 74026037571346 (mod 79164837199872), clock 43, endpoint 29344031768 + 31381059609 z. -/
def route13 : Chain :=
  ⟨⟨74026037571346, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74026037571346 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 7844369 (mod 8388608): B = 74028755480338 (mod 79164837199872), clock 43, endpoint 88035327452 + 94143178827 z. -/
def route14 : Chain :=
  ⟨⟨74028755480338, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74028755480338 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 7844715 (mod 8388608): B = 74032020746002 (mod 79164837199872), clock 43, endpoint 792352894682 + 847288609443 z. -/
def route15 : Chain :=
  ⟨⟨74032020746002, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74032020746002 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 7844975 (mod 8388608): B = 74034474413842 (mod 79164837199872), clock 43, endpoint 88042128437 + 94143178827 z. -/
def route16 : Chain :=
  ⟨⟨74034474413842, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74034474413842 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 7845092 (mod 8388608): B = 74035578564370 (mod 79164837199872), clock 43, endpoint 264130324481 + 282429536481 z. -/
def route17 : Chain :=
  ⟨⟨74035578564370, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74035578564370 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 7845307 (mod 8388608): B = 74037607558930 (mod 79164837199872), clock 43, endpoint 792412689449 + 847288609443 z. -/
def route18 : Chain :=
  ⟨⟨74037607558930, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74037607558930 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7845711 (mod 8388608): B = 74041420181266 (mod 79164837199872), clock 43, endpoint 264151165115 + 282429536481 z. -/
def route19 : Chain :=
  ⟨⟨74041420181266, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74041420181266 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7845902 (mod 8388608): B = 74043222683410 (mod 79164837199872), clock 43, endpoint 88052531915 + 94143178827 z. -/
def route20 : Chain :=
  ⟨⟨74043222683410, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74043222683410 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7845956 (mod 8388608): B = 74043732291346 (mod 79164837199872), clock 43, endpoint 792478241480 + 847288609443 z. -/
def route21 : Chain :=
  ⟨⟨74043732291346, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74043732291346 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 7846040 (mod 8388608): B = 74044525014802 (mod 79164837199872), clock 43, endpoint 88054080653 + 94143178827 z. -/
def route22 : Chain :=
  ⟨⟨74044525014802, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74044525014802 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 7846144 (mod 8388608): B = 74045506481938 (mod 79164837199872), clock 43, endpoint 88055247818 + 94143178827 z. -/
def route23 : Chain :=
  ⟨⟨74045506481938, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74045506481938 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7846194 (mod 8388608): B = 74045978341138 (mod 79164837199872), clock 43, endpoint 2377506841778 + 2541865828329 z. -/
def route24 : Chain :=
  ⟨⟨74045978341138, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74045978341138 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7846386 (mod 8388608): B = 74047790280466 (mod 79164837199872), clock 43, endpoint 792521673491 + 847288609443 z. -/
def route25 : Chain :=
  ⟨⟨74047790280466, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74047790280466 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7846493 (mod 8388608): B = 74048800059154 (mod 79164837199872), clock 43, endpoint 29353054853 + 31381059609 z. -/
def route26 : Chain :=
  ⟨⟨74048800059154, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74048800059154 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7846692 (mod 8388608): B = 74050678058770 (mod 79164837199872), clock 43, endpoint 792552580919 + 847288609443 z. -/
def route27 : Chain :=
  ⟨⟨74050678058770, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74050678058770 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7846736 (mod 8388608): B = 74051093294866 (mod 79164837199872), clock 43, endpoint 88061891681 + 94143178827 z. -/
def route28 : Chain :=
  ⟨⟨74051093294866, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74051093294866 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7846753 (mod 8388608): B = 74051253726994 (mod 79164837199872), clock 43, endpoint 792558742205 + 847288609443 z. -/
def route29 : Chain :=
  ⟨⟨74051253726994, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74051253726994 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7846931 (mod 8388608): B = 74052933545746 (mod 79164837199872), clock 43, endpoint 792576721037 + 847288609443 z. -/
def route30 : Chain :=
  ⟨⟨74052933545746, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74052933545746 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7847215 (mod 8388608): B = 74055613706002 (mod 79164837199872), clock 43, endpoint 3261750644 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨74055613706002, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74055613706002 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7847258 (mod 8388608): B = 74056019504914 (mod 79164837199872), clock 43, endpoint 88067749952 + 94143178827 z. -/
def route32 : Chain :=
  ⟨⟨74056019504914, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74056019504914 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7847391 (mod 8388608): B = 74057274650386 (mod 79164837199872), clock 43, endpoint 29356414193 + 31381059609 z. -/
def route33 : Chain :=
  ⟨⟨74057274650386, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74057274650386 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7847483 (mod 8388608): B = 74058142871314 (mod 79164837199872), clock 43, endpoint 264210825206 + 282429536481 z. -/
def route34 : Chain :=
  ⟨⟨74058142871314, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74058142871314 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7847713 (mod 8388608): B = 74060313423634 (mod 79164837199872), clock 43, endpoint 88072856300 + 94143178827 z. -/
def route35 : Chain :=
  ⟨⟨74060313423634, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74060313423634 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7847791 (mod 8388608): B = 74061049523986 (mod 79164837199872), clock 43, endpoint 29357910560 + 31381059609 z. -/
def route36 : Chain :=
  ⟨⟨74061049523986, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74061049523986 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7848063 (mod 8388608): B = 74063616438034 (mod 79164837199872), clock 43, endpoint 264230352776 + 282429536481 z. -/
def route37 : Chain :=
  ⟨⟨74063616438034, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74063616438034 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7848434 (mod 8388608): B = 74067117633298 (mod 79164837199872), clock 43, endpoint 264242843687 + 282429536481 z. -/
def route38 : Chain :=
  ⟨⟨74067117633298, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74067117633298 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 7848649 (mod 8388608): B = 74069146627858 (mod 79164837199872), clock 43, endpoint 792750247067 + 847288609443 z. -/
def route39 : Chain :=
  ⟨⟨74069146627858, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74069146627858 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7849177 (mod 8388608): B = 74074129461010 (mod 79164837199872), clock 43, endpoint 88089286394 + 94143178827 z. -/
def route40 : Chain :=
  ⟨⟨74074129461010, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74074129461010 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7849279 (mod 8388608): B = 74075092053778 (mod 79164837199872), clock 43, endpoint 88090431113 + 94143178827 z. -/
def route41 : Chain :=
  ⟨⟨74075092053778, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74075092053778 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 7849532 (mod 8388608): B = 74077479661330 (mod 79164837199872), clock 43, endpoint 2378518302572 + 2541865828329 z. -/
def route42 : Chain :=
  ⟨⟨74077479661330, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74077479661330 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7849661 (mod 8388608): B = 74078697058066 (mod 79164837199872), clock 43, endpoint 88094718200 + 94143178827 z. -/
def route43 : Chain :=
  ⟨⟨74078697058066, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74078697058066 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7849746 (mod 8388608): B = 74079499218706 (mod 79164837199872), clock 43, endpoint 264287016398 + 282429536481 z. -/
def route44 : Chain :=
  ⟨⟨74079499218706, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74079499218706 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7849939 (mod 8388608): B = 74081320595218 (mod 79164837199872), clock 43, endpoint 88097838122 + 94143178827 z. -/
def route45 : Chain :=
  ⟨⟨74081320595218, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74081320595218 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7850269 (mod 8388608): B = 74084434865938 (mod 79164837199872), clock 43, endpoint 264304624880 + 282429536481 z. -/
def route46 : Chain :=
  ⟨⟨74084434865938, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74084434865938 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7850404 (mod 8388608): B = 74085708885778 (mod 79164837199872), clock 43, endpoint 792927510266 + 847288609443 z. -/
def route47 : Chain :=
  ⟨⟨74085708885778, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74085708885778 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7850555 (mod 8388608): B = 74087133900562 (mod 79164837199872), clock 43, endpoint 29368250444 + 31381059609 z. -/
def route48 : Chain :=
  ⟨⟨74087133900562, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74087133900562 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7850627 (mod 8388608): B = 74087813377810 (mod 79164837199872), clock 43, endpoint 264316678103 + 282429536481 z. -/
def route49 : Chain :=
  ⟨⟨74087813377810, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74087813377810 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7851347 (mod 8388608): B = 74094608150290 (mod 79164837199872), clock 43, endpoint 264340919225 + 282429536481 z. -/
def route50 : Chain :=
  ⟨⟨74094608150290, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74094608150290 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7851373 (mod 8388608): B = 74094853517074 (mod 79164837199872), clock 43, endpoint 88113931535 + 94143178827 z. -/
def route51 : Chain :=
  ⟨⟨74094853517074, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74094853517074 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7851417 (mod 8388608): B = 74095268753170 (mod 79164837199872), clock 43, endpoint 264343276001 + 282429536481 z. -/
def route52 : Chain :=
  ⟨⟨74095268753170, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74095268753170 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 7851593 (mod 8388608): B = 74096929697554 (mod 79164837199872), clock 43, endpoint 264349201610 + 282429536481 z. -/
def route53 : Chain :=
  ⟨⟨74096929697554, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74096929697554 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 7851730 (mod 8388608): B = 74098222591762 (mod 79164837199872), clock 43, endpoint 264353814155 + 282429536481 z. -/
def route54 : Chain :=
  ⟨⟨74098222591762, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74098222591762 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 7851752 (mod 8388608): B = 74098430209810 (mod 79164837199872), clock 43, endpoint 2379190993697 + 2541865828329 z. -/
def route55 : Chain :=
  ⟨⟨74098430209810, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74098430209810 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7851758 (mod 8388608): B = 74098486832914 (mod 79164837199872), clock 43, endpoint 793064270594 + 847288609443 z. -/
def route56 : Chain :=
  ⟨⟨74098486832914, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74098486832914 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7851905 (mod 8388608): B = 74099874098962 (mod 79164837199872), clock 43, endpoint 264359706095 + 282429536481 z. -/
def route57 : Chain :=
  ⟨⟨74099874098962, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74099874098962 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 7851965 (mod 8388608): B = 74100440330002 (mod 79164837199872), clock 43, endpoint 88120575398 + 94143178827 z. -/
def route58 : Chain :=
  ⟨⟨74100440330002, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74100440330002 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 7852127 (mod 8388608): B = 74101969153810 (mod 79164837199872), clock 43, endpoint 29374131161 + 31381059609 z. -/
def route59 : Chain :=
  ⟨⟨74101969153810, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74101969153810 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 7852132 (mod 8388608): B = 74102016339730 (mod 79164837199872), clock 43, endpoint 88122449594 + 94143178827 z. -/
def route60 : Chain :=
  ⟨⟨74102016339730, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74102016339730 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 7852137 (mod 8388608): B = 74102063525650 (mod 79164837199872), clock 43, endpoint 88122505709 + 94143178827 z. -/
def route61 : Chain :=
  ⟨⟨74102063525650, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74102063525650 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 7852365 (mod 8388608): B = 74104215203602 (mod 79164837199872), clock 43, endpoint 9791673833 + 10460353203 z. -/
def route62 : Chain :=
  ⟨⟨74104215203602, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74104215203602 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 7852400 (mod 8388608): B = 74104545505042 (mod 79164837199872), clock 43, endpoint 793129115594 + 847288609443 z. -/
def route63 : Chain :=
  ⟨⟨74104545505042, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74104545505042 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 7853211 (mod 8388608): B = 74112199061266 (mod 79164837199872), clock 43, endpoint 88134558932 + 94143178827 z. -/
def route64 : Chain :=
  ⟨⟨74112199061266, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74112199061266 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 7853385 (mod 8388608): B = 74113841131282 (mod 79164837199872), clock 43, endpoint 88136511689 + 94143178827 z. -/
def route65 : Chain :=
  ⟨⟨74113841131282, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74113841131282 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 7853735 (mod 8388608): B = 74117144145682 (mod 79164837199872), clock 43, endpoint 88140439649 + 94143178827 z. -/
def route66 : Chain :=
  ⟨⟨74117144145682, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74117144145682 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 7853782 (mod 8388608): B = 74117587693330 (mod 79164837199872), clock 43, endpoint 793268704052 + 847288609443 z. -/
def route67 : Chain :=
  ⟨⟨74117587693330, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74117587693330 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 7853803 (mod 8388608): B = 74117785874194 (mod 79164837199872), clock 43, endpoint 88141202795 + 94143178827 z. -/
def route68 : Chain :=
  ⟨⟨74117785874194, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74117785874194 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7853853 (mod 8388608): B = 74118257733394 (mod 79164837199872), clock 43, endpoint 2379827626157 + 2541865828329 z. -/
def route69 : Chain :=
  ⟨⟨74118257733394, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74118257733394 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7853865 (mod 8388608): B = 74118370979602 (mod 79164837199872), clock 43, endpoint 29380632869 + 31381059609 z. -/
def route70 : Chain :=
  ⟨⟨74118370979602, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74118370979602 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7854689 (mod 8388608): B = 74126147219218 (mod 79164837199872), clock 43, endpoint 264453438431 + 282429536481 z. -/
def route71 : Chain :=
  ⟨⟨74126147219218, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74126147219218 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7854779 (mod 8388608): B = 74126996565778 (mod 79164837199872), clock 43, endpoint 88152156191 + 94143178827 z. -/
def route72 : Chain :=
  ⟨⟨74126996565778, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74126996565778 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 7854882 (mod 8388608): B = 74127968595730 (mod 79164837199872), clock 43, endpoint 88153312133 + 94143178827 z. -/
def route73 : Chain :=
  ⟨⟨74127968595730, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74127968595730 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 7855216 (mod 8388608): B = 74131120615186 (mod 79164837199872), clock 43, endpoint 793413544754 + 847288609443 z. -/
def route74 : Chain :=
  ⟨⟨74131120615186, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74131120615186 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 7855282 (mod 8388608): B = 74131743469330 (mod 79164837199872), clock 43, endpoint 264473403689 + 282429536481 z. -/
def route75 : Chain :=
  ⟨⟨74131743469330, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74131743469330 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 7855474 (mod 8388608): B = 74133555408658 (mod 79164837199872), clock 43, endpoint 88159955996 + 94143178827 z. -/
def route76 : Chain :=
  ⟨⟨74133555408658, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74133555408658 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 7855779 (mod 8388608): B = 74136433749778 (mod 79164837199872), clock 43, endpoint 264490136795 + 282429536481 z. -/
def route77 : Chain :=
  ⟨⟨74136433749778, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74136433749778 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 7855810 (mod 8388608): B = 74136726302482 (mod 79164837199872), clock 43, endpoint 29387908946 + 31381059609 z. -/
def route78 : Chain :=
  ⟨⟨74136726302482, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74136726302482 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 7856194 (mod 8388608): B = 74140350181138 (mod 79164837199872), clock 43, endpoint 9796448486 + 10460353203 z. -/
def route79 : Chain :=
  ⟨⟨74140350181138, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74140350181138 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 7856233 (mod 8388608): B = 74140718231314 (mod 79164837199872), clock 43, endpoint 29389491353 + 31381059609 z. -/
def route80 : Chain :=
  ⟨⟨74140718231314, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74140718231314 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 7856329 (mod 8388608): B = 74141624200978 (mod 79164837199872), clock 43, endpoint 264508654322 + 282429536481 z. -/
def route81 : Chain :=
  ⟨⟨74141624200978, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74141624200978 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 7856555 (mod 8388608): B = 74143757004562 (mod 79164837199872), clock 43, endpoint 88172087780 + 94143178827 z. -/
def route82 : Chain :=
  ⟨⟨74143757004562, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74143757004562 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 7856848 (mod 8388608): B = 74146522099474 (mod 79164837199872), clock 43, endpoint 264526128128 + 282429536481 z. -/
def route83 : Chain :=
  ⟨⟨74146522099474, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74146522099474 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 7856897 (mod 8388608): B = 74146984521490 (mod 79164837199872), clock 43, endpoint 264527777870 + 282429536481 z. -/
def route84 : Chain :=
  ⟨⟨74146984521490, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74146984521490 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 7856899 (mod 8388608): B = 74147003395858 (mod 79164837199872), clock 43, endpoint 793583535620 + 847288609443 z. -/
def route85 : Chain :=
  ⟨⟨74147003395858, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74147003395858 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 7857042 (mod 8388608): B = 74148352913170 (mod 79164837199872), clock 43, endpoint 88177553255 + 94143178827 z. -/
def route86 : Chain :=
  ⟨⟨74148352913170, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74148352913170 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 7857134 (mod 8388608): B = 74149221134098 (mod 79164837199872), clock 43, endpoint 29392861916 + 31381059609 z. -/
def route87 : Chain :=
  ⟨⟨74149221134098, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74149221134098 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 7857212 (mod 8388608): B = 74149957234450 (mod 79164837199872), clock 43, endpoint 793615150082 + 847288609443 z. -/
def route88 : Chain :=
  ⟨⟨74149957234450, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74149957234450 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 7857276 (mod 8388608): B = 74150561214226 (mod 79164837199872), clock 43, endpoint 264540538127 + 282429536481 z. -/
def route89 : Chain :=
  ⟨⟨74150561214226, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74150561214226 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 7857428 (mod 8388608): B = 74151995666194 (mod 79164837199872), clock 43, endpoint 793636967090 + 847288609443 z. -/
def route90 : Chain :=
  ⟨⟨74151995666194, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74151995666194 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 7857737 (mod 8388608): B = 74154911756050 (mod 79164837199872), clock 43, endpoint 88185353060 + 94143178827 z. -/
def route91 : Chain :=
  ⟨⟨74154911756050, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74154911756050 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 7857787 (mod 8388608): B = 74155383615250 (mod 79164837199872), clock 43, endpoint 264557742590 + 282429536481 z. -/
def route92 : Chain :=
  ⟨⟨74155383615250, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74155383615250 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 7858007 (mod 8388608): B = 74157459795730 (mod 79164837199872), clock 43, endpoint 264565149599 + 282429536481 z. -/
def route93 : Chain :=
  ⟨⟨74157459795730, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74157459795730 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 7858158 (mod 8388608): B = 74158884810514 (mod 79164837199872), clock 43, endpoint 264570233501 + 282429536481 z. -/
def route94 : Chain :=
  ⟨⟨74158884810514, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74158884810514 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 7858192 (mod 8388608): B = 74159205674770 (mod 79164837199872), clock 43, endpoint 2381142403982 + 2541865828329 z. -/
def route95 : Chain :=
  ⟨⟨74159205674770, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74159205674770 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 7858285 (mod 8388608): B = 74160083332882 (mod 79164837199872), clock 43, endpoint 9799055903 + 10460353203 z. -/
def route96 : Chain :=
  ⟨⟨74160083332882, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74160083332882 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 7858990 (mod 8388608): B = 74166736547602 (mod 79164837199872), clock 43, endpoint 88199415155 + 94143178827 z. -/
def route97 : Chain :=
  ⟨⟨74166736547602, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74166736547602 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 7859059 (mod 8388608): B = 74167387713298 (mod 79164837199872), clock 43, endpoint 88200189524 + 94143178827 z. -/
def route98 : Chain :=
  ⟨⟨74167387713298, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74167387713298 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 7859187 (mod 8388608): B = 74168595672850 (mod 79164837199872), clock 43, endpoint 29400542012 + 31381059609 z. -/
def route99 : Chain :=
  ⟨⟨74168595672850, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74168595672850 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 7859678 (mod 8388608): B = 74173229330194 (mod 79164837199872), clock 43, endpoint 264621409202 + 282429536481 z. -/
def route100 : Chain :=
  ⟨⟨74173229330194, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74173229330194 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 7859682 (mod 8388608): B = 74173267078930 (mod 79164837199872), clock 43, endpoint 264621543875 + 282429536481 z. -/
def route101 : Chain :=
  ⟨⟨74173267078930, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74173267078930 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 7859843 (mod 8388608): B = 74174786465554 (mod 79164837199872), clock 43, endpoint 264626964461 + 282429536481 z. -/
def route102 : Chain :=
  ⟨⟨74174786465554, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74174786465554 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 7859895 (mod 8388608): B = 74175277199122 (mod 79164837199872), clock 43, endpoint 88209571736 + 94143178827 z. -/
def route103 : Chain :=
  ⟨⟨74175277199122, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74175277199122 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 7859922 (mod 8388608): B = 74175532003090 (mod 79164837199872), clock 43, endpoint 264629624249 + 282429536481 z. -/
def route104 : Chain :=
  ⟨⟨74175532003090, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74175532003090 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 7860279 (mod 8388608): B = 74178901077778 (mod 79164837199872), clock 43, endpoint 88213881269 + 94143178827 z. -/
def route105 : Chain :=
  ⟨⟨74178901077778, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74178901077778 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 7860448 (mod 8388608): B = 74180495961874 (mod 79164837199872), clock 43, endpoint 264647333735 + 282429536481 z. -/
def route106 : Chain :=
  ⟨⟨74180495961874, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74180495961874 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 7861140 (mod 8388608): B = 74187026493202 (mod 79164837199872), clock 43, endpoint 264670632146 + 282429536481 z. -/
def route107 : Chain :=
  ⟨⟨74187026493202, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74187026493202 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 7861308 (mod 8388608): B = 74188611940114 (mod 79164837199872), clock 43, endpoint 794028865223 + 847288609443 z. -/
def route108 : Chain :=
  ⟨⟨74188611940114, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74188611940114 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 7861338 (mod 8388608): B = 74188895055634 (mod 79164837199872), clock 43, endpoint 264677298455 + 282429536481 z. -/
def route109 : Chain :=
  ⟨⟨74188895055634, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74188895055634 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 7861636 (mod 8388608): B = 74191707336466 (mod 79164837199872), clock 43, endpoint 88229110529 + 94143178827 z. -/
def route110 : Chain :=
  ⟨⟨74191707336466, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74191707336466 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 7861809 (mod 8388608): B = 74193339969298 (mod 79164837199872), clock 43, endpoint 29410350689 + 31381059609 z. -/
def route111 : Chain :=
  ⟨⟨74193339969298, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74193339969298 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 7861950 (mod 8388608): B = 74194670612242 (mod 79164837199872), clock 43, endpoint 88232634470 + 94143178827 z. -/
def route112 : Chain :=
  ⟨⟨74194670612242, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74194670612242 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 7862088 (mod 8388608): B = 74195972943634 (mod 79164837199872), clock 43, endpoint 88234183208 + 94143178827 z. -/
def route113 : Chain :=
  ⟨⟨74195972943634, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74195972943634 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 7862267 (mod 8388608): B = 74197662199570 (mod 79164837199872), clock 43, endpoint 794125728704 + 847288609443 z. -/
def route114 : Chain :=
  ⟨⟨74197662199570, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74197662199570 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 7862401 (mod 8388608): B = 74198926782226 (mod 79164837199872), clock 43, endpoint 29412565310 + 31381059609 z. -/
def route115 : Chain :=
  ⟨⟨74198926782226, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74198926782226 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 7862579 (mod 8388608): B = 74200606600978 (mod 79164837199872), clock 43, endpoint 264719080721 + 282429536481 z. -/
def route116 : Chain :=
  ⟨⟨74200606600978, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74200606600978 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 7863167 (mod 8388608): B = 74206155665170 (mod 79164837199872), clock 43, endpoint 88246292546 + 94143178827 z. -/
def route117 : Chain :=
  ⟨⟨74206155665170, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74206155665170 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 7863307 (mod 8388608): B = 74207476870930 (mod 79164837199872), clock 43, endpoint 88247863730 + 94143178827 z. -/
def route118 : Chain :=
  ⟨⟨74207476870930, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74207476870930 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 7863531 (mod 8388608): B = 74209590800146 (mod 79164837199872), clock 43, endpoint 264751132871 + 282429536481 z. -/
def route119 : Chain :=
  ⟨⟨74209590800146, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74209590800146 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 7863613 (mod 8388608): B = 74210364649234 (mod 79164837199872), clock 43, endpoint 264753893666 + 282429536481 z. -/
def route120 : Chain :=
  ⟨⟨74210364649234, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74210364649234 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 7863794 (mod 8388608): B = 74212072779538 (mod 79164837199872), clock 43, endpoint 88253329205 + 94143178827 z. -/
def route121 : Chain :=
  ⟨⟨74212072779538, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74212072779538 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 7864103 (mod 8388608): B = 74214988869394 (mod 79164837199872), clock 43, endpoint 264770391095 + 282429536481 z. -/
def route122 : Chain :=
  ⟨⟨74214988869394, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74214988869394 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 7864134 (mod 8388608): B = 74215281422098 (mod 79164837199872), clock 43, endpoint 264771434810 + 282429536481 z. -/
def route123 : Chain :=
  ⟨⟨74215281422098, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74215281422098 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 7864167 (mod 8388608): B = 74215592849170 (mod 79164837199872), clock 43, endpoint 9806390588 + 10460353203 z. -/
def route124 : Chain :=
  ⟨⟨74215592849170, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74215592849170 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 7864209 (mod 8388608): B = 74215989210898 (mod 79164837199872), clock 43, endpoint 794321879780 + 847288609443 z. -/
def route125 : Chain :=
  ⟨⟨74215989210898, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74215989210898 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 7864318 (mod 8388608): B = 74217017863954 (mod 79164837199872), clock 43, endpoint 88259209922 + 94143178827 z. -/
def route126 : Chain :=
  ⟨⟨74217017863954, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74217017863954 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 7864792 (mod 8388608): B = 74221491089170 (mod 79164837199872), clock 43, endpoint 29421509834 + 31381059609 z. -/
def route127 : Chain :=
  ⟨⟨74221491089170, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74221491089170 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 7865362 (mod 8388608): B = 74226870284050 (mod 79164837199872), clock 43, endpoint 88270926464 + 94143178827 z. -/
def route128 : Chain :=
  ⟨⟨74226870284050, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74226870284050 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 7865569 (mod 8388608): B = 74228823781138 (mod 79164837199872), clock 43, endpoint 88273249571 + 94143178827 z. -/
def route129 : Chain :=
  ⟨⟨74228823781138, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74228823781138 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 7865594 (mod 8388608): B = 74229059710738 (mod 79164837199872), clock 43, endpoint 29424510047 + 31381059609 z. -/
def route130 : Chain :=
  ⟨⟨74229059710738, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74229059710738 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 7865690 (mod 8388608): B = 74229965680402 (mod 79164837199872), clock 43, endpoint 264823822568 + 282429536481 z. -/
def route131 : Chain :=
  ⟨⟨74229965680402, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74229965680402 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 7866002 (mod 8388608): B = 74232910081810 (mod 79164837199872), clock 43, endpoint 21451580491313 + 22876792454961 z. -/
def route132 : Chain :=
  ⟨⟨74232910081810, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74232910081810 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 7866057 (mod 8388608): B = 74233429126930 (mod 79164837199872), clock 43, endpoint 88278726269 + 94143178827 z. -/
def route133 : Chain :=
  ⟨⟨74233429126930, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74233429126930 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 7866186 (mod 8388608): B = 74234646523666 (mod 79164837199872), clock 43, endpoint 29426724668 + 31381059609 z. -/
def route134 : Chain :=
  ⟨⟨74234646523666, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74234646523666 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 7866282 (mod 8388608): B = 74235552493330 (mod 79164837199872), clock 43, endpoint 264843754157 + 282429536481 z. -/
def route135 : Chain :=
  ⟨⟨74235552493330, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74235552493330 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 7866327 (mod 8388608): B = 74235977166610 (mod 79164837199872), clock 43, endpoint 264845269226 + 282429536481 z. -/
def route136 : Chain :=
  ⟨⟨74235977166610, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74235977166610 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 7866370 (mod 8388608): B = 74236382965522 (mod 79164837199872), clock 43, endpoint 88282238987 + 94143178827 z. -/
def route137 : Chain :=
  ⟨⟨74236382965522, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74236382965522 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 7866513 (mod 8388608): B = 74237732482834 (mod 79164837199872), clock 43, endpoint 264851531516 + 282429536481 z. -/
def route138 : Chain :=
  ⟨⟨74237732482834, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74237732482834 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 7866573 (mod 8388608): B = 74238298713874 (mod 79164837199872), clock 43, endpoint 9809390801 + 10460353203 z. -/
def route139 : Chain :=
  ⟨⟨74238298713874, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74238298713874 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 7866602 (mod 8388608): B = 74238572392210 (mod 79164837199872), clock 43, endpoint 9809426963 + 10460353203 z. -/
def route140 : Chain :=
  ⟨⟨74238572392210, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74238572392210 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 7867090 (mod 8388608): B = 74243177738002 (mod 79164837199872), clock 43, endpoint 29430106454 + 31381059609 z. -/
def route141 : Chain :=
  ⟨⟨74243177738002, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74243177738002 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 7867450 (mod 8388608): B = 74246575124242 (mod 79164837199872), clock 43, endpoint 88294359548 + 94143178827 z. -/
def route142 : Chain :=
  ⟨⟨74246575124242, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74246575124242 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 7867760 (mod 8388608): B = 74249500651282 (mod 79164837199872), clock 43, endpoint 794680547375 + 847288609443 z. -/
def route143 : Chain :=
  ⟨⟨74249500651282, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74249500651282 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 7868004 (mod 8388608): B = 74251803324178 (mod 79164837199872), clock 43, endpoint 794705192516 + 847288609443 z. -/
def route144 : Chain :=
  ⟨⟨74251803324178, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74251803324178 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 7868064 (mod 8388608): B = 74252369555218 (mod 79164837199872), clock 43, endpoint 29433750104 + 31381059609 z. -/
def route145 : Chain :=
  ⟨⟨74252369555218, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74252369555218 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 7868132 (mod 8388608): B = 74253011283730 (mod 79164837199872), clock 43, endpoint 794718121112 + 847288609443 z. -/
def route146 : Chain :=
  ⟨⟨74253011283730, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74253011283730 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 7868289 (mod 8388608): B = 74254492921618 (mod 79164837199872), clock 43, endpoint 264911326283 + 282429536481 z. -/
def route147 : Chain :=
  ⟨⟨74254492921618, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74254492921618 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 7868637 (mod 8388608): B = 74257777061650 (mod 79164837199872), clock 43, endpoint 88307680943 + 94143178827 z. -/
def route148 : Chain :=
  ⟨⟨74257777061650, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74257777061650 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 7868752 (mod 8388608): B = 74258862337810 (mod 79164837199872), clock 43, endpoint 2384342232032 + 2541865828329 z. -/
def route149 : Chain :=
  ⟨⟨74258862337810, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74258862337810 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 7869147 (mod 8388608): B = 74262590025490 (mod 79164837199872), clock 43, endpoint 264940213619 + 282429536481 z. -/
def route150 : Chain :=
  ⟨⟨74262590025490, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74262590025490 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 7869226 (mod 8388608): B = 74263335563026 (mod 79164837199872), clock 43, endpoint 88314291137 + 94143178827 z. -/
def route151 : Chain :=
  ⟨⟨74263335563026, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74263335563026 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 7869805 (mod 8388608): B = 74268799692562 (mod 79164837199872), clock 43, endpoint 29440263035 + 31381059609 z. -/
def route152 : Chain :=
  ⟨⟨74268799692562, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74268799692562 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 7869921 (mod 8388608): B = 74269894405906 (mod 79164837199872), clock 43, endpoint 88322090942 + 94143178827 z. -/
def route153 : Chain :=
  ⟨⟨74269894405906, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74269894405906 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 7870204 (mod 8388608): B = 74272565128978 (mod 79164837199872), clock 43, endpoint 794927402795 + 847288609443 z. -/
def route154 : Chain :=
  ⟨⟨74272565128978, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74272565128978 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 7870338 (mod 8388608): B = 74273829711634 (mod 79164837199872), clock 43, endpoint 88326770825 + 94143178827 z. -/
def route155 : Chain :=
  ⟨⟨74273829711634, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74273829711634 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 7870478 (mod 8388608): B = 74275150917394 (mod 79164837199872), clock 43, endpoint 88328342009 + 94143178827 z. -/
def route156 : Chain :=
  ⟨⟨74275150917394, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74275150917394 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 7871271 (mod 8388608): B = 74282634604306 (mod 79164837199872), clock 43, endpoint 265011724928 + 282429536481 z. -/
def route157 : Chain :=
  ⟨⟨74282634604306, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74282634604306 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 7871581 (mod 8388608): B = 74285560131346 (mod 79164837199872), clock 43, endpoint 29446906898 + 31381059609 z. -/
def route158 : Chain :=
  ⟨⟨74285560131346, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74285560131346 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 7872027 (mod 8388608): B = 74289769115410 (mod 79164837199872), clock 43, endpoint 265037178107 + 282429536481 z. -/
def route159 : Chain :=
  ⟨⟨74289769115410, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74289769115410 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 7872079 (mod 8388608): B = 74290259848978 (mod 79164837199872), clock 43, endpoint 88346309618 + 94143178827 z. -/
def route160 : Chain :=
  ⟨⟨74290259848978, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74290259848978 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 7873287 (mod 8388608): B = 74301659967250 (mod 79164837199872), clock 43, endpoint 29453288897 + 31381059609 z. -/
def route161 : Chain :=
  ⟨⟨74301659967250, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74301659967250 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 7873325 (mod 8388608): B = 74302018580242 (mod 79164837199872), clock 43, endpoint 29453431052 + 31381059609 z. -/
def route162 : Chain :=
  ⟨⟨74302018580242, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74302018580242 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 7873330 (mod 8388608): B = 74302065766162 (mod 79164837199872), clock 43, endpoint 795243143405 + 847288609443 z. -/
def route163 : Chain :=
  ⟨⟨74302065766162, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74302065766162 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 7873419 (mod 8388608): B = 74302905675538 (mod 79164837199872), clock 43, endpoint 265084044275 + 282429536481 z. -/
def route164 : Chain :=
  ⟨⟨74302905675538, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74302905675538 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 7873488 (mod 8388608): B = 74303556841234 (mod 79164837199872), clock 43, endpoint 265086367382 + 282429536481 z. -/
def route165 : Chain :=
  ⟨⟨74303556841234, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74303556841234 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 7874099 (mod 8388608): B = 74309322960658 (mod 79164837199872), clock 43, endpoint 88368979556 + 94143178827 z. -/
def route166 : Chain :=
  ⟨⟨74309322960658, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74309322960658 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 7874134 (mod 8388608): B = 74309653262098 (mod 79164837199872), clock 43, endpoint 795324351161 + 847288609443 z. -/
def route167 : Chain :=
  ⟨⟨74309653262098, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74309653262098 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 7874713 (mod 8388608): B = 74315117391634 (mod 79164837199872), clock 43, endpoint 29458623440 + 31381059609 z. -/
def route168 : Chain :=
  ⟨⟨74315117391634, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74315117391634 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 7874758 (mod 8388608): B = 74315542064914 (mod 79164837199872), clock 43, endpoint 795387378080 + 847288609443 z. -/
def route169 : Chain :=
  ⟨⟨74315542064914, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74315542064914 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 7875351 (mod 8388608): B = 74321138315026 (mod 79164837199872), clock 43, endpoint 88383030428 + 94143178827 z. -/
def route170 : Chain :=
  ⟨⟨74321138315026, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74321138315026 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 7876987 (mod 8388608): B = 74336577548050 (mod 79164837199872), clock 43, endpoint 88401390833 + 94143178827 z. -/
def route171 : Chain :=
  ⟨⟨74336577548050, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74336577548050 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 7877508 (mod 8388608): B = 74341494320914 (mod 79164837199872), clock 43, endpoint 795665140931 + 847288609443 z. -/
def route172 : Chain :=
  ⟨⟨74341494320914, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74341494320914 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 7877673 (mod 8388608): B = 74343051456274 (mod 79164837199872), clock 43, endpoint 29469696545 + 31381059609 z. -/
def route173 : Chain :=
  ⟨⟨74343051456274, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74343051456274 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 7877950 (mod 8388608): B = 74345665556242 (mod 79164837199872), clock 43, endpoint 29470732778 + 31381059609 z. -/
def route174 : Chain :=
  ⟨⟨74345665556242, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74345665556242 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 7878055 (mod 8388608): B = 74346656460562 (mod 79164837199872), clock 43, endpoint 29471125574 + 31381059609 z. -/
def route175 : Chain :=
  ⟨⟨74346656460562, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74346656460562 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 7878625 (mod 8388608): B = 74352035655442 (mod 79164837199872), clock 43, endpoint 88419773684 + 94143178827 z. -/
def route176 : Chain :=
  ⟨⟨74352035655442, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74352035655442 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 7878627 (mod 8388608): B = 74352054529810 (mod 79164837199872), clock 43, endpoint 265259388386 + 282429536481 z. -/
def route177 : Chain :=
  ⟨⟨74352054529810, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74352054529810 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 7879344 (mod 8388608): B = 74358820990738 (mod 79164837199872), clock 43, endpoint 795850585508 + 847288609443 z. -/
def route178 : Chain :=
  ⟨⟨74358820990738, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74358820990738 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 7879449 (mod 8388608): B = 74359811895058 (mod 79164837199872), clock 43, endpoint 29476340408 + 31381059609 z. -/
def route179 : Chain :=
  ⟨⟨74359811895058, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74359811895058 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 7879842 (mod 8388608): B = 74363520708370 (mod 79164837199872), clock 43, endpoint 88433431760 + 94143178827 z. -/
def route180 : Chain :=
  ⟨⟨74363520708370, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74363520708370 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 7880423 (mod 8388608): B = 74369003712274 (mod 79164837199872), clock 43, endpoint 29479984058 + 31381059609 z. -/
def route181 : Chain :=
  ⟨⟨74369003712274, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74369003712274 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 7880434 (mod 8388608): B = 74369107521298 (mod 79164837199872), clock 43, endpoint 88440075623 + 94143178827 z. -/
def route182 : Chain :=
  ⟨⟨74369107521298, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74369107521298 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 7880855 (mod 8388608): B = 74373080575762 (mod 79164837199872), clock 43, endpoint 265334401190 + 282429536481 z. -/
def route183 : Chain :=
  ⟨⟨74373080575762, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74373080575762 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 7881046 (mod 8388608): B = 74374883077906 (mod 79164837199872), clock 43, endpoint 796022495462 + 847288609443 z. -/
def route184 : Chain :=
  ⟨⟨74374883077906, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74374883077906 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 7881278 (mod 8388608): B = 74377072504594 (mod 79164837199872), clock 43, endpoint 796045928546 + 847288609443 z. -/
def route185 : Chain :=
  ⟨⟨74377072504594, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74377072504594 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 7881808 (mod 8388608): B = 74382074212114 (mod 79164837199872), clock 43, endpoint 265366487009 + 282429536481 z. -/
def route186 : Chain :=
  ⟨⟨74382074212114, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74382074212114 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 7881980 (mod 8388608): B = 74383697407762 (mod 79164837199872), clock 43, endpoint 2388350501480 + 2541865828329 z. -/
def route187 : Chain :=
  ⟨⟨74383697407762, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74383697407762 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 7882070 (mod 8388608): B = 74384546754322 (mod 79164837199872), clock 43, endpoint 88458436028 + 94143178827 z. -/
def route188 : Chain :=
  ⟨⟨74384546754322, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74384546754322 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 7882594 (mod 8388608): B = 74389491838738 (mod 79164837199872), clock 43, endpoint 88464316745 + 94143178827 z. -/
def route189 : Chain :=
  ⟨⟨74389491838738, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74389491838738 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 7882863 (mod 8388608): B = 74392030441234 (mod 79164837199872), clock 43, endpoint 9829703963 + 10460353203 z. -/
def route190 : Chain :=
  ⟨⟨74392030441234, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74392030441234 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 7883286 (mod 8388608): B = 74396022370066 (mod 79164837199872), clock 43, endpoint 796248745931 + 847288609443 z. -/
def route191 : Chain :=
  ⟨⟨74396022370066, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74396022370066 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 7883350 (mod 8388608): B = 74396626349842 (mod 79164837199872), clock 43, endpoint 265418403410 + 282429536481 z. -/
def route192 : Chain :=
  ⟨⟨74396626349842, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74396626349842 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 7883463 (mod 8388608): B = 74397692751634 (mod 79164837199872), clock 43, endpoint 88474069307 + 94143178827 z. -/
def route193 : Chain :=
  ⟨⟨74397692751634, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74397692751634 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 7883600 (mod 8388608): B = 74398985645842 (mod 79164837199872), clock 43, endpoint 796280461400 + 847288609443 z. -/
def route194 : Chain :=
  ⟨⟨74398985645842, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74398985645842 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 7883950 (mod 8388608): B = 74402288660242 (mod 79164837199872), clock 43, endpoint 88479534782 + 94143178827 z. -/
def route195 : Chain :=
  ⟨⟨74402288660242, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74402288660242 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 7883966 (mod 8388608): B = 74402439655186 (mod 79164837199872), clock 43, endpoint 265439143037 + 282429536481 z. -/
def route196 : Chain :=
  ⟨⟨74402439655186, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74402439655186 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 7884142 (mod 8388608): B = 74404100599570 (mod 79164837199872), clock 43, endpoint 2389005617789 + 2541865828329 z. -/
def route197 : Chain :=
  ⟨⟨74404100599570, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74404100599570 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 7884506 (mod 8388608): B = 74407535734546 (mod 79164837199872), clock 43, endpoint 29495258210 + 31381059609 z. -/
def route198 : Chain :=
  ⟨⟨74407535734546, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74407535734546 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 7884592 (mod 8388608): B = 74408347332370 (mod 79164837199872), clock 43, endpoint 265460219345 + 282429536481 z. -/
def route199 : Chain :=
  ⟨⟨74408347332370, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74408347332370 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 7884603 (mod 8388608): B = 74408451141394 (mod 79164837199872), clock 43, endpoint 265460589695 + 282429536481 z. -/
def route200 : Chain :=
  ⟨⟨74408451141394, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74408451141394 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 7884609 (mod 8388608): B = 74408507764498 (mod 79164837199872), clock 43, endpoint 796382375114 + 847288609443 z. -/
def route201 : Chain :=
  ⟨⟨74408507764498, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74408507764498 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 7884879 (mod 8388608): B = 74411055804178 (mod 79164837199872), clock 43, endpoint 29496653570 + 31381059609 z. -/
def route202 : Chain :=
  ⟨⟨74411055804178, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74411055804178 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 7885156 (mod 8388608): B = 74413669904146 (mod 79164837199872), clock 43, endpoint 29497689803 + 31381059609 z. -/
def route203 : Chain :=
  ⟨⟨74413669904146, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74413669904146 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 7885160 (mod 8388608): B = 74413707652882 (mod 79164837199872), clock 43, endpoint 265479342896 + 282429536481 z. -/
def route204 : Chain :=
  ⟨⟨74413707652882, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74413707652882 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 7886410 (mod 8388608): B = 74425504132882 (mod 79164837199872), clock 43, endpoint 29502380909 + 31381059609 z. -/
def route205 : Chain :=
  ⟨⟨74425504132882, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74425504132882 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 7886503 (mod 8388608): B = 74426381790994 (mod 79164837199872), clock 43, endpoint 88508186441 + 94143178827 z. -/
def route206 : Chain :=
  ⟨⟨74426381790994, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74426381790994 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 7887080 (mod 8388608): B = 74431827046162 (mod 79164837199872), clock 43, endpoint 796631957660 + 847288609443 z. -/
def route207 : Chain :=
  ⟨⟨74431827046162, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74431827046162 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 7887502 (mod 8388608): B = 74435809537810 (mod 79164837199872), clock 43, endpoint 88519397960 + 94143178827 z. -/
def route208 : Chain :=
  ⟨⟨74435809537810, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74435809537810 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 7887744 (mod 8388608): B = 74438093336338 (mod 79164837199872), clock 43, endpoint 88522113863 + 94143178827 z. -/
def route209 : Chain :=
  ⟨⟨74438093336338, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74438093336338 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 7887905 (mod 8388608): B = 74439612722962 (mod 79164837199872), clock 43, endpoint 796715286515 + 847288609443 z. -/
def route210 : Chain :=
  ⟨⟨74439612722962, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74439612722962 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 7887954 (mod 8388608): B = 74440075144978 (mod 79164837199872), clock 43, endpoint 88524470639 + 94143178827 z. -/
def route211 : Chain :=
  ⟨⟨74440075144978, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74440075144978 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 7888059 (mod 8388608): B = 74441066049298 (mod 79164837199872), clock 43, endpoint 88525649027 + 94143178827 z. -/
def route212 : Chain :=
  ⟨⟨74441066049298, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74441066049298 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 7889206 (mod 8388608): B = 74451890499346 (mod 79164837199872), clock 43, endpoint 88538521511 + 94143178827 z. -/
def route213 : Chain :=
  ⟨⟨74451890499346, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74451890499346 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 7889386 (mod 8388608): B = 74453589192466 (mod 79164837199872), clock 43, endpoint 88540541606 + 94143178827 z. -/
def route214 : Chain :=
  ⟨⟨74453589192466, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74453589192466 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 7889918 (mod 8388608): B = 74458609774354 (mod 79164837199872), clock 43, endpoint 265639536308 + 282429536481 z. -/
def route215 : Chain :=
  ⟨⟨74458609774354, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74458609774354 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 7890162 (mod 8388608): B = 74460912447250 (mod 79164837199872), clock 43, endpoint 265647751355 + 282429536481 z. -/
def route216 : Chain :=
  ⟨⟨74460912447250, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74460912447250 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 7890459 (mod 8388608): B = 74463715290898 (mod 79164837199872), clock 43, endpoint 88552583606 + 94143178827 z. -/
def route217 : Chain :=
  ⟨⟨74463715290898, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74463715290898 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 7890811 (mod 8388608): B = 74467037179666 (mod 79164837199872), clock 43, endpoint 265669602032 + 282429536481 z. -/
def route218 : Chain :=
  ⟨⟨74467037179666, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74467037179666 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 7890838 (mod 8388608): B = 74467291983634 (mod 79164837199872), clock 43, endpoint 265670511074 + 282429536481 z. -/
def route219 : Chain :=
  ⟨⟨74467291983634, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74467291983634 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 7891162 (mod 8388608): B = 74470349631250 (mod 79164837199872), clock 43, endpoint 88560473195 + 94143178827 z. -/
def route220 : Chain :=
  ⟨⟨74470349631250, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74470349631250 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 7891600 (mod 8388608): B = 74474483117842 (mod 79164837199872), clock 43, endpoint 265696166261 + 282429536481 z. -/
def route221 : Chain :=
  ⟨⟨74474483117842, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74474483117842 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 7891809 (mod 8388608): B = 74476455489298 (mod 79164837199872), clock 43, endpoint 265703202920 + 282429536481 z. -/
def route222 : Chain :=
  ⟨⟨74476455489298, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74476455489298 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 7892375 (mod 8388608): B = 74481796935442 (mod 79164837199872), clock 43, endpoint 88574086379 + 94143178827 z. -/
def route223 : Chain :=
  ⟨⟨74481796935442, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74481796935442 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 7892513 (mod 8388608): B = 74483099266834 (mod 79164837199872), clock 43, endpoint 88575635117 + 94143178827 z. -/
def route224 : Chain :=
  ⟨⟨74483099266834, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74483099266834 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 7892808 (mod 8388608): B = 74485883236114 (mod 79164837199872), clock 43, endpoint 265736837477 + 282429536481 z. -/
def route225 : Chain :=
  ⟨⟨74485883236114, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74485883236114 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 7893764 (mod 8388608): B = 74494905184018 (mod 79164837199872), clock 43, endpoint 797307072896 + 847288609443 z. -/
def route226 : Chain :=
  ⟨⟨74494905184018, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74494905184018 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 7894019 (mod 8388608): B = 74497311665938 (mod 79164837199872), clock 43, endpoint 797332829087 + 847288609443 z. -/
def route227 : Chain :=
  ⟨⟨74497311665938, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74497311665938 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 7894080 (mod 8388608): B = 74497887334162 (mod 79164837199872), clock 43, endpoint 88593221153 + 94143178827 z. -/
def route228 : Chain :=
  ⟨⟨74497887334162, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74497887334162 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 7894207 (mod 8388608): B = 74499085856530 (mod 79164837199872), clock 43, endpoint 9843849605 + 10460353203 z. -/
def route229 : Chain :=
  ⟨⟨74499085856530, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74499085856530 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 7894488 (mod 8388608): B = 74501737705234 (mod 79164837199872), clock 43, endpoint 29532600011 + 31381059609 z. -/
def route230 : Chain :=
  ⟨⟨74501737705234, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74501737705234 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 7894870 (mod 8388608): B = 74505342709522 (mod 79164837199872), clock 43, endpoint 797418784064 + 847288609443 z. -/
def route231 : Chain :=
  ⟨⟨74505342709522, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74505342709522 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 7894924 (mod 8388608): B = 74505852317458 (mod 79164837199872), clock 43, endpoint 797424238316 + 847288609443 z. -/
def route232 : Chain :=
  ⟨⟨74505852317458, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74505852317458 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 7895302 (mod 8388608): B = 74509419573010 (mod 79164837199872), clock 43, endpoint 265820806028 + 282429536481 z. -/
def route233 : Chain :=
  ⟨⟨74509419573010, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74509419573010 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 7895507 (mod 8388608): B = 74511354195730 (mod 79164837199872), clock 43, endpoint 88609236005 + 94143178827 z. -/
def route234 : Chain :=
  ⟨⟨74511354195730, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74511354195730 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 7895960 (mod 8388608): B = 74515629240082 (mod 79164837199872), clock 43, endpoint 88614319907 + 94143178827 z. -/
def route235 : Chain :=
  ⟨⟨74515629240082, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74515629240082 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 7896115 (mod 8388608): B = 74517092003602 (mod 79164837199872), clock 43, endpoint 265848178295 + 282429536481 z. -/
def route236 : Chain :=
  ⟨⟨74517092003602, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74517092003602 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 7896207 (mod 8388608): B = 74517960224530 (mod 79164837199872), clock 43, endpoint 88617091925 + 94143178827 z. -/
def route237 : Chain :=
  ⟨⟨74517960224530, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74517960224530 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 7896554 (mod 8388608): B = 74521234927378 (mod 79164837199872), clock 43, endpoint 88620986216 + 94143178827 z. -/
def route238 : Chain :=
  ⟨⟨74521234927378, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74521234927378 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 7896666 (mod 8388608): B = 74522291891986 (mod 79164837199872), clock 43, endpoint 797600188457 + 847288609443 z. -/
def route239 : Chain :=
  ⟨⟨74522291891986, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74522291891986 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 7897101 (mod 8388608): B = 74526397067026 (mod 79164837199872), clock 43, endpoint 29542375019 + 31381059609 z. -/
def route240 : Chain :=
  ⟨⟨74526397067026, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74526397067026 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 7897133 (mod 8388608): B = 74526699056914 (mod 79164837199872), clock 43, endpoint 29542494728 + 31381059609 z. -/
def route241 : Chain :=
  ⟨⟨74526699056914, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74526699056914 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 7897177 (mod 8388608): B = 74527114293010 (mod 79164837199872), clock 43, endpoint 29542659329 + 31381059609 z. -/
def route242 : Chain :=
  ⟨⟨74527114293010, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74527114293010 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 7897380 (mod 8388608): B = 74529030041362 (mod 79164837199872), clock 43, endpoint 797672305793 + 847288609443 z. -/
def route243 : Chain :=
  ⟨⟨74529030041362, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74529030041362 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 7897732 (mod 8388608): B = 74532351930130 (mod 79164837199872), clock 43, endpoint 7179370734944 + 7625597484987 z. -/
def route244 : Chain :=
  ⟨⟨74532351930130, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74532351930130 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 7897808 (mod 8388608): B = 74533069156114 (mod 79164837199872), clock 43, endpoint 88635059534 + 94143178827 z. -/
def route245 : Chain :=
  ⟨⟨74533069156114, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74533069156114 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 7897860 (mod 8388608): B = 74533559889682 (mod 79164837199872), clock 43, endpoint 797720788037 + 847288609443 z. -/
def route246 : Chain :=
  ⟨⟨74533559889682, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74533559889682 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 7897890 (mod 8388608): B = 74533843005202 (mod 79164837199872), clock 43, endpoint 265907939393 + 282429536481 z. -/
def route247 : Chain :=
  ⟨⟨74533843005202, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74533843005202 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 7898110 (mod 8388608): B = 74535919185682 (mod 79164837199872), clock 43, endpoint 265915346402 + 282429536481 z. -/
def route248 : Chain :=
  ⟨⟨74535919185682, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74535919185682 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 7898113 (mod 8388608): B = 74535947497234 (mod 79164837199872), clock 43, endpoint 29546160824 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨74535947497234, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74535947497234 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 7898675 (mod 8388608): B = 74541251194642 (mod 79164837199872), clock 43, endpoint 88644789650 + 94143178827 z. -/
def route250 : Chain :=
  ⟨⟨74541251194642, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74541251194642 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 7899171 (mod 8388608): B = 74545932037906 (mod 79164837199872), clock 43, endpoint 797853205163 + 847288609443 z. -/
def route251 : Chain :=
  ⟨⟨74545932037906, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74545932037906 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 7899259 (mod 8388608): B = 74546762510098 (mod 79164837199872), clock 43, endpoint 265954031192 + 282429536481 z. -/
def route252 : Chain :=
  ⟨⟨74546762510098, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74546762510098 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 7899727 (mod 8388608): B = 74551179112210 (mod 79164837199872), clock 43, endpoint 88656595976 + 94143178827 z. -/
def route253 : Chain :=
  ⟨⟨74551179112210, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74551179112210 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 7899920 (mod 8388608): B = 74553000488722 (mod 79164837199872), clock 43, endpoint 265976285888 + 282429536481 z. -/
def route254 : Chain :=
  ⟨⟨74553000488722, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74553000488722 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 7900329 (mod 8388608): B = 74556860296978 (mod 79164837199872), clock 43, endpoint 265990056194 + 282429536481 z. -/
def route255 : Chain :=
  ⟨⟨74556860296978, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74556860296978 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 7900930 (mod 8388608): B = 74562532044562 (mod 79164837199872), clock 43, endpoint 29556698978 + 31381059609 z. -/
def route256 : Chain :=
  ⟨⟨74562532044562, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74562532044562 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 7900962 (mod 8388608): B = 74562834034450 (mod 79164837199872), clock 43, endpoint 29556818687 + 31381059609 z. -/
def route257 : Chain :=
  ⟨⟨74562834034450, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74562834034450 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 7901146 (mod 8388608): B = 74564570476306 (mod 79164837199872), clock 43, endpoint 88672521044 + 94143178827 z. -/
def route258 : Chain :=
  ⟨⟨74564570476306, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74564570476306 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 7901284 (mod 8388608): B = 74565872807698 (mod 79164837199872), clock 43, endpoint 798066628040 + 847288609443 z. -/
def route259 : Chain :=
  ⟨⟨74565872807698, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74565872807698 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 7901492 (mod 8388608): B = 74567835741970 (mod 79164837199872), clock 43, endpoint 798087637010 + 847288609443 z. -/
def route260 : Chain :=
  ⟨⟨74567835741970, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74567835741970 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 7901831 (mod 8388608): B = 74571034947346 (mod 79164837199872), clock 43, endpoint 29560069541 + 31381059609 z. -/
def route261 : Chain :=
  ⟨⟨74571034947346, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74571034947346 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 7902219 (mod 8388608): B = 74574696574738 (mod 79164837199872), clock 43, endpoint 29561521016 + 31381059609 z. -/
def route262 : Chain :=
  ⟨⟨74574696574738, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74574696574738 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 7902258 (mod 8388608): B = 74575064624914 (mod 79164837199872), clock 43, endpoint 7183485059312 + 7625597484987 z. -/
def route263 : Chain :=
  ⟨⟨74575064624914, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74575064624914 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 7902411 (mod 8388608): B = 74576508514066 (mod 79164837199872), clock 43, endpoint 88686717812 + 94143178827 z. -/
def route264 : Chain :=
  ⟨⟨74576508514066, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74576508514066 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 7902697 (mod 8388608): B = 74579207548690 (mod 79164837199872), clock 43, endpoint 266069782550 + 282429536481 z. -/
def route265 : Chain :=
  ⟨⟨74579207548690, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74579207548690 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 7902718 (mod 8388608): B = 74579405729554 (mod 79164837199872), clock 43, endpoint 798211468739 + 847288609443 z. -/
def route266 : Chain :=
  ⟨⟨74579405729554, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74579405729554 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 7902877 (mod 8388608): B = 74580906241810 (mod 79164837199872), clock 43, endpoint 9854660846 + 10460353203 z. -/
def route267 : Chain :=
  ⟨⟨74580906241810, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74580906241810 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 7903163 (mod 8388608): B = 74583605276434 (mod 79164837199872), clock 43, endpoint 798256415819 + 847288609443 z. -/
def route268 : Chain :=
  ⟨⟨74583605276434, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74583605276434 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 7903201 (mod 8388608): B = 74583963889426 (mod 79164837199872), clock 43, endpoint 88695583778 + 94143178827 z. -/
def route269 : Chain :=
  ⟨⟨74583963889426, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74583963889426 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 7903355 (mod 8388608): B = 74585417215762 (mod 79164837199872), clock 43, endpoint 266091936239 + 282429536481 z. -/
def route270 : Chain :=
  ⟨⟨74585417215762, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74585417215762 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 7903402 (mod 8388608): B = 74585860763410 (mod 79164837199872), clock 43, endpoint 266093518646 + 282429536481 z. -/
def route271 : Chain :=
  ⟨⟨74585860763410, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74585860763410 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 7903566 (mod 8388608): B = 74587408461586 (mod 79164837199872), clock 43, endpoint 266099040236 + 282429536481 z. -/
def route272 : Chain :=
  ⟨⟨74587408461586, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74587408461586 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 7903618 (mod 8388608): B = 74587899195154 (mod 79164837199872), clock 43, endpoint 88700263661 + 94143178827 z. -/
def route273 : Chain :=
  ⟨⟨74587899195154, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74587899195154 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 7903890 (mod 8388608): B = 74590466109202 (mod 79164837199872), clock 43, endpoint 29567772083 + 31381059609 z. -/
def route274 : Chain :=
  ⟨⟨74590466109202, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74590466109202 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 7903964 (mod 8388608): B = 74591164460818 (mod 79164837199872), clock 43, endpoint 798337320563 + 847288609443 z. -/
def route275 : Chain :=
  ⟨⟨74591164460818, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74591164460818 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 7904107 (mod 8388608): B = 74592513978130 (mod 79164837199872), clock 43, endpoint 88705751582 + 94143178827 z. -/
def route276 : Chain :=
  ⟨⟨74592513978130, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74592513978130 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 7904155 (mod 8388608): B = 74592966962962 (mod 79164837199872), clock 43, endpoint 2395069837364 + 2541865828329 z. -/
def route277 : Chain :=
  ⟨⟨74592966962962, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74592966962962 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 7904210 (mod 8388608): B = 74593486008082 (mod 79164837199872), clock 43, endpoint 88706907524 + 94143178827 z. -/
def route278 : Chain :=
  ⟨⟨74593486008082, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74593486008082 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 7904269 (mod 8388608): B = 74594042801938 (mod 79164837199872), clock 43, endpoint 29569189889 + 31381059609 z. -/
def route279 : Chain :=
  ⟨⟨74594042801938, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74594042801938 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 7904349 (mod 8388608): B = 74594797776658 (mod 79164837199872), clock 43, endpoint 798376207367 + 847288609443 z. -/
def route280 : Chain :=
  ⟨⟨74594797776658, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74594797776658 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 7904594 (mod 8388608): B = 74597109886738 (mod 79164837199872), clock 43, endpoint 88711217057 + 94143178827 z. -/
def route281 : Chain :=
  ⟨⟨74597109886738, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74597109886738 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 7905078 (mod 8388608): B = 74601677483794 (mod 79164837199872), clock 43, endpoint 798449839769 + 847288609443 z. -/
def route282 : Chain :=
  ⟨⟨74601677483794, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74601677483794 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 7905151 (mod 8388608): B = 74602366398226 (mod 79164837199872), clock 43, endpoint 88717468124 + 94143178827 z. -/
def route283 : Chain :=
  ⟨⟨74602366398226, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74602366398226 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 7905186 (mod 8388608): B = 74602696699666 (mod 79164837199872), clock 43, endpoint 88717860920 + 94143178827 z. -/
def route284 : Chain :=
  ⟨⟨74602696699666, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74602696699666 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 7905223 (mod 8388608): B = 74603045875474 (mod 79164837199872), clock 43, endpoint 266154828482 + 282429536481 z. -/
def route285 : Chain :=
  ⟨⟨74603045875474, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74603045875474 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 7905291 (mod 8388608): B = 74603687603986 (mod 79164837199872), clock 43, endpoint 88719039308 + 94143178827 z. -/
def route286 : Chain :=
  ⟨⟨74603687603986, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74603687603986 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 7905383 (mod 8388608): B = 74604555824914 (mod 79164837199872), clock 43, endpoint 29573357267 + 31381059609 z. -/
def route287 : Chain :=
  ⟨⟨74604555824914, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74604555824914 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 7905455 (mod 8388608): B = 74605235302162 (mod 79164837199872), clock 43, endpoint 9857875538 + 10460353203 z. -/
def route288 : Chain :=
  ⟨⟨74605235302162, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74605235302162 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 7905770 (mod 8388608): B = 74608208015122 (mod 79164837199872), clock 43, endpoint 9858268334 + 10460353203 z. -/
def route289 : Chain :=
  ⟨⟨74608208015122, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74608208015122 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 7906009 (mod 8388608): B = 74610463502098 (mod 79164837199872), clock 43, endpoint 9858566360 + 10460353203 z. -/
def route290 : Chain :=
  ⟨⟨74610463502098, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74610463502098 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 7906430 (mod 8388608): B = 74614436556562 (mod 79164837199872), clock 43, endpoint 266195466029 + 282429536481 z. -/
def route291 : Chain :=
  ⟨⟨74614436556562, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74614436556562 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 7906578 (mod 8388608): B = 74615833259794 (mod 79164837199872), clock 43, endpoint 88733482976 + 94143178827 z. -/
def route292 : Chain :=
  ⟨⟨74615833259794, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74615833259794 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 7906601 (mod 8388608): B = 74616050315026 (mod 79164837199872), clock 43, endpoint 9859304567 + 10460353203 z. -/
def route293 : Chain :=
  ⟨⟨74616050315026, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74616050315026 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 7906650 (mod 8388608): B = 74616512737042 (mod 79164837199872), clock 43, endpoint 88734291014 + 94143178827 z. -/
def route294 : Chain :=
  ⟨⟨74616512737042, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74616512737042 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 7906679 (mod 8388608): B = 74616786415378 (mod 79164837199872), clock 43, endpoint 7187503934252 + 7625597484987 z. -/
def route295 : Chain :=
  ⟨⟨74616786415378, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74616786415378 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 7907054 (mod 8388608): B = 74620325359378 (mod 79164837199872), clock 43, endpoint 798649425002 + 847288609443 z. -/
def route296 : Chain :=
  ⟨⟨74620325359378, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74620325359378 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 7907544 (mod 8388608): B = 74624949579538 (mod 79164837199872), clock 43, endpoint 266232972431 + 282429536481 z. -/
def route297 : Chain :=
  ⟨⟨74624949579538, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74624949579538 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 7907776 (mod 8388608): B = 74627139006226 (mod 79164837199872), clock 43, endpoint 266240783459 + 282429536481 z. -/
def route298 : Chain :=
  ⟨⟨74627139006226, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74627139006226 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 7907834 (mod 8388608): B = 74627686362898 (mod 79164837199872), clock 43, endpoint 88747578740 + 94143178827 z. -/
def route299 : Chain :=
  ⟨⟨74627686362898, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74627686362898 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 7908039 (mod 8388608): B = 74629620985618 (mod 79164837199872), clock 43, endpoint 88749879401 + 94143178827 z. -/
def route300 : Chain :=
  ⟨⟨74629620985618, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74629620985618 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 7908251 (mod 8388608): B = 74631621668626 (mod 79164837199872), clock 43, endpoint 2396310982787 + 2541865828329 z. -/
def route301 : Chain :=
  ⟨⟨74631621668626, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74631621668626 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 7908416 (mod 8388608): B = 74633178803986 (mod 79164837199872), clock 43, endpoint 29584703459 + 31381059609 z. -/
def route302 : Chain :=
  ⟨⟨74633178803986, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74633178803986 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 7908658 (mod 8388608): B = 74635462602514 (mod 79164837199872), clock 43, endpoint 266270478833 + 282429536481 z. -/
def route303 : Chain :=
  ⟨⟨74635462602514, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74635462602514 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 7908735 (mod 8388608): B = 74636189265682 (mod 79164837199872), clock 43, endpoint 88757690429 + 94143178827 z. -/
def route304 : Chain :=
  ⟨⟨74636189265682, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74636189265682 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 7908909 (mod 8388608): B = 74637831335698 (mod 79164837199872), clock 43, endpoint 88759643186 + 94143178827 z. -/
def route305 : Chain :=
  ⟨⟨74637831335698, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74637831335698 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 7909015 (mod 8388608): B = 74638831677202 (mod 79164837199872), clock 43, endpoint 88760832797 + 94143178827 z. -/
def route306 : Chain :=
  ⟨⟨74638831677202, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74638831677202 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 7909607 (mod 8388608): B = 74644418490130 (mod 79164837199872), clock 43, endpoint 88767476660 + 94143178827 z. -/
def route307 : Chain :=
  ⟨⟨74644418490130, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74644418490130 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 7909662 (mod 8388608): B = 74644937535250 (mod 79164837199872), clock 43, endpoint 798912845189 + 847288609443 z. -/
def route308 : Chain :=
  ⟨⟨74644937535250, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74644937535250 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 7909710 (mod 8388608): B = 74645390520082 (mod 79164837199872), clock 43, endpoint 88768632602 + 94143178827 z. -/
def route309 : Chain :=
  ⟨⟨74645390520082, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74645390520082 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 7910089 (mod 8388608): B = 74648967212818 (mod 79164837199872), clock 43, endpoint 266318658062 + 282429536481 z. -/
def route310 : Chain :=
  ⟨⟨74648967212818, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74648967212818 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 7910267 (mod 8388608): B = 74650647031570 (mod 79164837199872), clock 43, endpoint 88774883669 + 94143178827 z. -/
def route311 : Chain :=
  ⟨⟨74650647031570, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74650647031570 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 7910673 (mod 8388608): B = 74654478528274 (mod 79164837199872), clock 43, endpoint 29593146701 + 31381059609 z. -/
def route312 : Chain :=
  ⟨⟨74654478528274, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74654478528274 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 7910926 (mod 8388608): B = 74656866135826 (mod 79164837199872), clock 43, endpoint 799040515097 + 847288609443 z. -/
def route313 : Chain :=
  ⟨⟨74656866135826, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74656866135826 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 7911164 (mod 8388608): B = 74659112185618 (mod 79164837199872), clock 43, endpoint 266354851403 + 282429536481 z. -/
def route314 : Chain :=
  ⟨⟨74659112185618, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74659112185618 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 7911555 (mod 8388608): B = 74662802124562 (mod 79164837199872), clock 43, endpoint 88789338560 + 94143178827 z. -/
def route315 : Chain :=
  ⟨⟨74662802124562, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74662802124562 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 7911710 (mod 8388608): B = 74664264888082 (mod 79164837199872), clock 43, endpoint 266373234254 + 282429536481 z. -/
def route316 : Chain :=
  ⟨⟨74664264888082, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74664264888082 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 7911757 (mod 8388608): B = 74664708435730 (mod 79164837199872), clock 43, endpoint 9865733951 + 10460353203 z. -/
def route317 : Chain :=
  ⟨⟨74664708435730, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74664708435730 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 7911895 (mod 8388608): B = 74666010767122 (mod 79164837199872), clock 43, endpoint 266379462875 + 282429536481 z. -/
def route318 : Chain :=
  ⟨⟨74666010767122, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74666010767122 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 7911962 (mod 8388608): B = 74666643058450 (mod 79164837199872), clock 43, endpoint 29597968739 + 31381059609 z. -/
def route319 : Chain :=
  ⟨⟨74666643058450, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74666643058450 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 7912764 (mod 8388608): B = 74674211680018 (mod 79164837199872), clock 43, endpoint 799226161685 + 847288609443 z. -/
def route320 : Chain :=
  ⟨⟨74674211680018, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74674211680018 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 7912835 (mod 8388608): B = 74674881720082 (mod 79164837199872), clock 43, endpoint 266411111006 + 282429536481 z. -/
def route321 : Chain :=
  ⟨⟨74674881720082, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74674881720082 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 7912847 (mod 8388608): B = 74674994966290 (mod 79164837199872), clock 43, endpoint 88803838343 + 94143178827 z. -/
def route322 : Chain :=
  ⟨⟨74674994966290, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74674994966290 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 7913087 (mod 8388608): B = 74677259890450 (mod 79164837199872), clock 43, endpoint 88806531800 + 94143178827 z. -/
def route323 : Chain :=
  ⟨⟨74677259890450, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74677259890450 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 7913270 (mod 8388608): B = 74678986895122 (mod 79164837199872), clock 43, endpoint 799277270051 + 847288609443 z. -/
def route324 : Chain :=
  ⟨⟨74678986895122, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74678986895122 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 7913938 (mod 8388608): B = 74685290934034 (mod 79164837199872), clock 43, endpoint 266448247058 + 282429536481 z. -/
def route325 : Chain :=
  ⟨⟨74685290934034, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74685290934034 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 7914015 (mod 8388608): B = 74686017597202 (mod 79164837199872), clock 43, endpoint 29605648835 + 31381059609 z. -/
def route326 : Chain :=
  ⟨⟨74686017597202, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74686017597202 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 7914031 (mod 8388608): B = 74686168592146 (mod 79164837199872), clock 43, endpoint 88817126069 + 94143178827 z. -/
def route327 : Chain :=
  ⟨⟨74686168592146, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74686168592146 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 7914286 (mod 8388608): B = 74688575074066 (mod 79164837199872), clock 43, endpoint 266459963600 + 282429536481 z. -/
def route328 : Chain :=
  ⟨⟨74688575074066, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74688575074066 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 7914426 (mod 8388608): B = 74689896279826 (mod 79164837199872), clock 43, endpoint 266464677152 + 282429536481 z. -/
def route329 : Chain :=
  ⟨⟨74689896279826, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74689896279826 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 7915028 (mod 8388608): B = 74695577464594 (mod 79164837199872), clock 43, endpoint 266484945422 + 282429536481 z. -/
def route330 : Chain :=
  ⟨⟨74695577464594, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74695577464594 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 7915177 (mod 8388608): B = 74696983605010 (mod 79164837199872), clock 43, endpoint 88829987330 + 94143178827 z. -/
def route331 : Chain :=
  ⟨⟨74696983605010, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74696983605010 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 7915215 (mod 8388608): B = 74697342218002 (mod 79164837199872), clock 43, endpoint 88830413795 + 94143178827 z. -/
def route332 : Chain :=
  ⟨⟨74697342218002, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74697342218002 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 7915263 (mod 8388608): B = 74697795202834 (mod 79164837199872), clock 43, endpoint 266492857457 + 282429536481 z. -/
def route333 : Chain :=
  ⟨⟨74697795202834, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74697795202834 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 7915481 (mod 8388608): B = 74699852508946 (mod 79164837199872), clock 43, endpoint 9870377672 + 10460353203 z. -/
def route334 : Chain :=
  ⟨⟨74699852508946, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74699852508946 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 7916097 (mod 8388608): B = 74705665814290 (mod 79164837199872), clock 43, endpoint 266520936755 + 282429536481 z. -/
def route335 : Chain :=
  ⟨⟨74705665814290, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74705665814290 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 7916185 (mod 8388608): B = 74706496286482 (mod 79164837199872), clock 43, endpoint 88841299853 + 94143178827 z. -/
def route336 : Chain :=
  ⟨⟨74706496286482, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74706496286482 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 7916359 (mod 8388608): B = 74708138356498 (mod 79164837199872), clock 43, endpoint 88843252610 + 94143178827 z. -/
def route337 : Chain :=
  ⟨⟨74708138356498, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74708138356498 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 7916544 (mod 8388608): B = 74709884235538 (mod 79164837199872), clock 43, endpoint 2398823878049 + 2541865828329 z. -/
def route338 : Chain :=
  ⟨⟨74709884235538, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74709884235538 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 7916560 (mod 8388608): B = 74710035230482 (mod 79164837199872), clock 43, endpoint 266536525142 + 282429536481 z. -/
def route339 : Chain :=
  ⟨⟨74710035230482, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74710035230482 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 7916769 (mod 8388608): B = 74712007601938 (mod 79164837199872), clock 43, endpoint 266543561801 + 282429536481 z. -/
def route340 : Chain :=
  ⟨⟨74712007601938, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74712007601938 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 7917055 (mod 8388608): B = 74714706636562 (mod 79164837199872), clock 43, endpoint 88851063638 + 94143178827 z. -/
def route341 : Chain :=
  ⟨⟨74714706636562, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74714706636562 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 7917161 (mod 8388608): B = 74715706978066 (mod 79164837199872), clock 43, endpoint 9872472584 + 10460353203 z. -/
def route342 : Chain :=
  ⟨⟨74715706978066, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74715706978066 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 7917452 (mod 8388608): B = 74718453198610 (mod 79164837199872), clock 43, endpoint 799699671593 + 847288609443 z. -/
def route343 : Chain :=
  ⟨⟨74718453198610, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74718453198610 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 7917462 (mod 8388608): B = 74718547570450 (mod 79164837199872), clock 43, endpoint 29618543765 + 31381059609 z. -/
def route344 : Chain :=
  ⟨⟨74718547570450, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74718547570450 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 7917473 (mod 8388608): B = 74718651379474 (mod 79164837199872), clock 43, endpoint 88855754744 + 94143178827 z. -/
def route345 : Chain :=
  ⟨⟨74718651379474, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74718651379474 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 7917535 (mod 8388608): B = 74719236484882 (mod 79164837199872), clock 43, endpoint 29618816852 + 31381059609 z. -/
def route346 : Chain :=
  ⟨⟨74719236484882, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74719236484882 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 7918159 (mod 8388608): B = 74725125287698 (mod 79164837199872), clock 43, endpoint 29621151182 + 31381059609 z. -/
def route347 : Chain :=
  ⟨⟨74725125287698, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74725125287698 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 7918290 (mod 8388608): B = 74726361558802 (mod 79164837199872), clock 43, endpoint 266594771171 + 282429536481 z. -/
def route348 : Chain :=
  ⟨⟨74726361558802, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74726361558802 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 7918359 (mod 8388608): B = 74727012724498 (mod 79164837199872), clock 43, endpoint 266597094278 + 282429536481 z. -/
def route349 : Chain :=
  ⟨⟨74727012724498, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74727012724498 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 7918414 (mod 8388608): B = 74727531769618 (mod 79164837199872), clock 43, endpoint 88866315344 + 94143178827 z. -/
def route350 : Chain :=
  ⟨⟨74727531769618, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74727531769618 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 7918429 (mod 8388608): B = 74727673327378 (mod 79164837199872), clock 43, endpoint 266599451054 + 282429536481 z. -/
def route351 : Chain :=
  ⟨⟨74727673327378, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74727673327378 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 7918436 (mod 8388608): B = 74727739387666 (mod 79164837199872), clock 43, endpoint 29622187415 + 31381059609 z. -/
def route352 : Chain :=
  ⟨⟨74727739387666, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74727739387666 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 7918480 (mod 8388608): B = 74728154623762 (mod 79164837199872), clock 43, endpoint 799803504398 + 847288609443 z. -/
def route353 : Chain :=
  ⟨⟨74728154623762, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74728154623762 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 7918552 (mod 8388608): B = 74728834101010 (mod 79164837199872), clock 43, endpoint 88867864082 + 94143178827 z. -/
def route354 : Chain :=
  ⟨⟨74728834101010, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74728834101010 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 7918740 (mod 8388608): B = 74730608291602 (mod 79164837199872), clock 43, endpoint 799829765612 + 847288609443 z. -/
def route355 : Chain :=
  ⟨⟨74730608291602, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74730608291602 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 7918753 (mod 8388608): B = 74730730974994 (mod 79164837199872), clock 43, endpoint 266610359558 + 282429536481 z. -/
def route356 : Chain :=
  ⟨⟨74730730974994, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74730730974994 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 7918762 (mod 8388608): B = 74730815909650 (mod 79164837199872), clock 43, endpoint 88870220858 + 94143178827 z. -/
def route357 : Chain :=
  ⟨⟨74730815909650, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74730815909650 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 7918797 (mod 8388608): B = 74731146211090 (mod 79164837199872), clock 43, endpoint 88870613654 + 94143178827 z. -/
def route358 : Chain :=
  ⟨⟨74731146211090, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74731146211090 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 7918846 (mod 8388608): B = 74731608633106 (mod 79164837199872), clock 43, endpoint 266613490703 + 282429536481 z. -/
def route359 : Chain :=
  ⟨⟨74731608633106, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74731608633106 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 7918898 (mod 8388608): B = 74732099366674 (mod 79164837199872), clock 43, endpoint 799845724352 + 847288609443 z. -/
def route360 : Chain :=
  ⟨⟨74732099366674, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74732099366674 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 7919118 (mod 8388608): B = 74734175547154 (mod 79164837199872), clock 43, endpoint 799867945379 + 847288609443 z. -/
def route361 : Chain :=
  ⟨⟨74734175547154, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74734175547154 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 7919226 (mod 8388608): B = 74735194763026 (mod 79164837199872), clock 43, endpoint 88875428210 + 94143178827 z. -/
def route362 : Chain :=
  ⟨⟨74735194763026, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74735194763026 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 7919273 (mod 8388608): B = 74735638310674 (mod 79164837199872), clock 43, endpoint 29625318560 + 31381059609 z. -/
def route363 : Chain :=
  ⟨⟨74735638310674, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74735638310674 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 7919311 (mod 8388608): B = 74735996923666 (mod 79164837199872), clock 43, endpoint 29625460715 + 31381059609 z. -/
def route364 : Chain :=
  ⟨⟨74735996923666, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74735996923666 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 7919426 (mod 8388608): B = 74737082199826 (mod 79164837199872), clock 43, endpoint 88877672759 + 94143178827 z. -/
def route365 : Chain :=
  ⟨⟨74737082199826, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74737082199826 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 7919625 (mod 8388608): B = 74738960199442 (mod 79164837199872), clock 43, endpoint 9875545121 + 10460353203 z. -/
def route366 : Chain :=
  ⟨⟨74738960199442, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74738960199442 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 7919633 (mod 8388608): B = 74739035696914 (mod 79164837199872), clock 43, endpoint 88879995866 + 94143178827 z. -/
def route367 : Chain :=
  ⟨⟨74739035696914, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74739035696914 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 7919663 (mod 8388608): B = 74739318812434 (mod 79164837199872), clock 43, endpoint 9875592506 + 10460353203 z. -/
def route368 : Chain :=
  ⟨⟨74739318812434, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74739318812434 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 7920107 (mod 8388608): B = 74743508922130 (mod 79164837199872), clock 43, endpoint 29628438482 + 31381059609 z. -/
def route369 : Chain :=
  ⟨⟨74743508922130, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74743508922130 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 7920611 (mod 8388608): B = 74748265262866 (mod 79164837199872), clock 43, endpoint 800018745356 + 847288609443 z. -/
def route370 : Chain :=
  ⟨⟨74748265262866, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74748265262866 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 7920712 (mod 8388608): B = 74749218418450 (mod 79164837199872), clock 43, endpoint 88892105204 + 94143178827 z. -/
def route371 : Chain :=
  ⟨⟨74749218418450, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74749218418450 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 7921001 (mod 8388608): B = 74751945764626 (mod 79164837199872), clock 43, endpoint 88895348579 + 94143178827 z. -/
def route372 : Chain :=
  ⟨⟨74751945764626, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74751945764626 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 7921302 (mod 8388608): B = 74754786357010 (mod 79164837199872), clock 43, endpoint 88898726621 + 94143178827 z. -/
def route373 : Chain :=
  ⟨⟨74754786357010, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74754786357010 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 7921407 (mod 8388608): B = 74755777261330 (mod 79164837199872), clock 43, endpoint 88899905009 + 94143178827 z. -/
def route374 : Chain :=
  ⟨⟨74755777261330, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74755777261330 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 7921828 (mod 8388608): B = 74759750315794 (mod 79164837199872), clock 43, endpoint 266713889348 + 282429536481 z. -/
def route375 : Chain :=
  ⟨⟨74759750315794, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74759750315794 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 7921874 (mod 8388608): B = 74760184426258 (mod 79164837199872), clock 43, endpoint 2400438942776 + 2541865828329 z. -/
def route376 : Chain :=
  ⟨⟨74760184426258, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74760184426258 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 7922188 (mod 8388608): B = 74763147702034 (mod 79164837199872), clock 43, endpoint 266726009909 + 282429536481 z. -/
def route377 : Chain :=
  ⟨⟨74763147702034, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74763147702034 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 7922478 (mod 8388608): B = 74765884485394 (mod 79164837199872), clock 43, endpoint 266735773694 + 282429536481 z. -/
def route378 : Chain :=
  ⟨⟨74765884485394, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74765884485394 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 7923352 (mod 8388608): B = 74774132584210 (mod 79164837199872), clock 43, endpoint 266765199722 + 282429536481 z. -/
def route379 : Chain :=
  ⟨⟨74774132584210, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74774132584210 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 7923731 (mod 8388608): B = 74777709276946 (mod 79164837199872), clock 43, endpoint 266777959979 + 282429536481 z. -/
def route380 : Chain :=
  ⟨⟨74777709276946, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74777709276946 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 7924224 (mod 8388608): B = 74782361808658 (mod 79164837199872), clock 43, endpoint 800383675241 + 847288609443 z. -/
def route381 : Chain :=
  ⟨⟨74782361808658, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74782361808658 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 7924926 (mod 8388608): B = 74788986711826 (mod 79164837199872), clock 43, endpoint 88939397837 + 94143178827 z. -/
def route382 : Chain :=
  ⟨⟨74788986711826, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74788986711826 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 7925015 (mod 8388608): B = 74789826621202 (mod 79164837199872), clock 43, endpoint 29646798887 + 31381059609 z. -/
def route383 : Chain :=
  ⟨⟨74789826621202, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74789826621202 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 7925380 (mod 8388608): B = 74793271193362 (mod 79164837199872), clock 43, endpoint 800500436642 + 847288609443 z. -/
def route384 : Chain :=
  ⟨⟨74793271193362, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74793271193362 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 7925661 (mod 8388608): B = 74795923042066 (mod 79164837199872), clock 43, endpoint 88947646553 + 94143178827 z. -/
def route385 : Chain :=
  ⟨⟨74795923042066, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74795923042066 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 7925817 (mod 8388608): B = 74797395242770 (mod 79164837199872), clock 43, endpoint 29649799100 + 31381059609 z. -/
def route386 : Chain :=
  ⟨⟨74797395242770, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74797395242770 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 7926123 (mod 8388608): B = 74800283021074 (mod 79164837199872), clock 43, endpoint 266858494373 + 282429536481 z. -/
def route387 : Chain :=
  ⟨⟨74800283021074, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74800283021074 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 7926516 (mod 8388608): B = 74803991834386 (mod 79164837199872), clock 43, endpoint 266871725984 + 282429536481 z. -/
def route388 : Chain :=
  ⟨⟨74803991834386, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74803991834386 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 7927236 (mod 8388608): B = 74810786606866 (mod 79164837199872), clock 43, endpoint 266895967106 + 282429536481 z. -/
def route389 : Chain :=
  ⟨⟨74810786606866, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74810786606866 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 7927407 (mod 8388608): B = 74812400365330 (mod 79164837199872), clock 43, endpoint 29655747155 + 31381059609 z. -/
def route390 : Chain :=
  ⟨⟨74812400365330, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74812400365330 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 7927740 (mod 8388608): B = 74815542947602 (mod 79164837199872), clock 43, endpoint 800738807672 + 847288609443 z. -/
def route391 : Chain :=
  ⟨⟨74815542947602, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74815542947602 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 7927794 (mod 8388608): B = 74816052555538 (mod 79164837199872), clock 43, endpoint 266914753976 + 282429536481 z. -/
def route392 : Chain :=
  ⟨⟨74816052555538, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74816052555538 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 7927804 (mod 8388608): B = 74816146927378 (mod 79164837199872), clock 43, endpoint 266915090657 + 282429536481 z. -/
def route393 : Chain :=
  ⟨⟨74816146927378, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74816146927378 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 7927855 (mod 8388608): B = 74816628223762 (mod 79164837199872), clock 43, endpoint 9885807695 + 10460353203 z. -/
def route394 : Chain :=
  ⟨⟨74816628223762, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74816628223762 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 7928153 (mod 8388608): B = 74819440504594 (mod 79164837199872), clock 43, endpoint 29658537875 + 31381059609 z. -/
def route395 : Chain :=
  ⟨⟨74819440504594, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74819440504594 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 7928174 (mod 8388608): B = 74819638685458 (mod 79164837199872), clock 43, endpoint 800782643699 + 847288609443 z. -/
def route396 : Chain :=
  ⟨⟨74819638685458, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74819638685458 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 7928320 (mod 8388608): B = 74821016514322 (mod 79164837199872), clock 43, endpoint 800797390382 + 847288609443 z. -/
def route397 : Chain :=
  ⟨⟨74821016514322, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74821016514322 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 7928462 (mod 8388608): B = 74822356594450 (mod 79164837199872), clock 43, endpoint 29659693817 + 31381059609 z. -/
def route398 : Chain :=
  ⟨⟨74822356594450, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74822356594450 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 7928539 (mod 8388608): B = 74823083257618 (mod 79164837199872), clock 43, endpoint 266939836802 + 282429536481 z. -/
def route399 : Chain :=
  ⟨⟨74823083257618, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74823083257618 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 7928777 (mod 8388608): B = 74825329307410 (mod 79164837199872), clock 43, endpoint 29660872205 + 31381059609 z. -/
def route400 : Chain :=
  ⟨⟨74825329307410, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74825329307410 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 7928838 (mod 8388608): B = 74825904975634 (mod 79164837199872), clock 43, endpoint 266949903602 + 282429536481 z. -/
def route401 : Chain :=
  ⟨⟨74825904975634, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74825904975634 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 7928873 (mod 8388608): B = 74826235277074 (mod 79164837199872), clock 43, endpoint 266951081990 + 282429536481 z. -/
def route402 : Chain :=
  ⟨⟨74826235277074, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74826235277074 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 7929433 (mod 8388608): B = 74831520100114 (mod 79164837199872), clock 43, endpoint 266969936198 + 282429536481 z. -/
def route403 : Chain :=
  ⟨⟨74831520100114, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74831520100114 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 7929727 (mod 8388608): B = 74834294632210 (mod 79164837199872), clock 43, endpoint 88993278218 + 94143178827 z. -/
def route404 : Chain :=
  ⟨⟨74834294632210, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74834294632210 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 7930178 (mod 8388608): B = 74838550802194 (mod 79164837199872), clock 43, endpoint 800985057068 + 847288609443 z. -/
def route405 : Chain :=
  ⟨⟨74838550802194, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74838550802194 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 7930482 (mod 8388608): B = 74841419706130 (mod 79164837199872), clock 43, endpoint 9889083488 + 10460353203 z. -/
def route406 : Chain :=
  ⟨⟨74841419706130, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74841419706130 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 7930544 (mod 8388608): B = 74842004811538 (mod 79164837199872), clock 43, endpoint 267007341593 + 282429536481 z. -/
def route407 : Chain :=
  ⟨⟨74842004811538, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74842004811538 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 7930578 (mod 8388608): B = 74842325675794 (mod 79164837199872), clock 43, endpoint 267008486312 + 282429536481 z. -/
def route408 : Chain :=
  ⟨⟨74842325675794, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74842325675794 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 7930810 (mod 8388608): B = 74844515102482 (mod 79164837199872), clock 43, endpoint 267016297340 + 282429536481 z. -/
def route409 : Chain :=
  ⟨⟨74844515102482, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74844515102482 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 7931006 (mod 8388608): B = 74846364790546 (mod 79164837199872), clock 43, endpoint 2403206066801 + 2541865828329 z. -/
def route410 : Chain :=
  ⟨⟨74846364790546, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74846364790546 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 7931389 (mod 8388608): B = 74849979232018 (mod 79164837199872), clock 43, endpoint 9890214491 + 10460353203 z. -/
def route411 : Chain :=
  ⟨⟨74849979232018, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74849979232018 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 7931732 (mod 8388608): B = 74853216186130 (mod 79164837199872), clock 43, endpoint 2403426054977 + 2541865828329 z. -/
def route412 : Chain :=
  ⟨⟨74853216186130, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74853216186130 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 7931784 (mod 8388608): B = 74853706919698 (mod 79164837199872), clock 43, endpoint 267049090190 + 282429536481 z. -/
def route413 : Chain :=
  ⟨⟨74853706919698, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74853706919698 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 7932304 (mod 8388608): B = 74858614255378 (mod 79164837199872), clock 43, endpoint 89022199223 + 94143178827 z. -/
def route414 : Chain :=
  ⟨⟨74858614255378, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74858614255378 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 7932336 (mod 8388608): B = 74858916245266 (mod 79164837199872), clock 43, endpoint 801203025152 + 847288609443 z. -/
def route415 : Chain :=
  ⟨⟨74858916245266, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74858916245266 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 7932407 (mod 8388608): B = 74859586285330 (mod 79164837199872), clock 43, endpoint 89023355165 + 94143178827 z. -/
def route416 : Chain :=
  ⟨⟨74859586285330, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74859586285330 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 7932488 (mod 8388608): B = 74860350697234 (mod 79164837199872), clock 43, endpoint 89024264210 + 94143178827 z. -/
def route417 : Chain :=
  ⟨⟨74860350697234, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74860350697234 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 7933001 (mod 8388608): B = 74865191972626 (mod 79164837199872), clock 43, endpoint 89030021474 + 94143178827 z. -/
def route418 : Chain :=
  ⟨⟨74865191972626, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74865191972626 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 7933537 (mod 8388608): B = 74870250303250 (mod 79164837199872), clock 43, endpoint 267108110588 + 282429536481 z. -/
def route419 : Chain :=
  ⟨⟨74870250303250, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74870250303250 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 7934080 (mod 8388608): B = 74875374694162 (mod 79164837199872), clock 43, endpoint 89042130812 + 94143178827 z. -/
def route420 : Chain :=
  ⟨⟨74875374694162, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74875374694162 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 7934440 (mod 8388608): B = 74878772080402 (mod 79164837199872), clock 43, endpoint 801415538981 + 847288609443 z. -/
def route421 : Chain :=
  ⟨⟨74878772080402, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74878772080402 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 7934845 (mod 8388608): B = 74882594139922 (mod 79164837199872), clock 43, endpoint 9894524024 + 10460353203 z. -/
def route422 : Chain :=
  ⟨⟨74882594139922, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74882594139922 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 7934988 (mod 8388608): B = 74883943657234 (mod 79164837199872), clock 43, endpoint 801470889542 + 847288609443 z. -/
def route423 : Chain :=
  ⟨⟨74883943657234, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74883943657234 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 7935010 (mod 8388608): B = 74884151275282 (mod 79164837199872), clock 43, endpoint 267157703882 + 282429536481 z. -/
def route424 : Chain :=
  ⟨⟨74884151275282, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74884151275282 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 7935041 (mod 8388608): B = 74884443827986 (mod 79164837199872), clock 43, endpoint 29684305289 + 31381059609 z. -/
def route425 : Chain :=
  ⟨⟨74884443827986, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74884443827986 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 7935181 (mod 8388608): B = 74885765033746 (mod 79164837199872), clock 43, endpoint 29684829017 + 31381059609 z. -/
def route426 : Chain :=
  ⟨⟨74885765033746, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74885765033746 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 7935559 (mod 8388608): B = 74889332289298 (mod 79164837199872), clock 43, endpoint 267176187737 + 282429536481 z. -/
def route427 : Chain :=
  ⟨⟨74889332289298, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74889332289298 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 7936774 (mod 8388608): B = 74900798467858 (mod 79164837199872), clock 43, endpoint 267217094630 + 282429536481 z. -/
def route428 : Chain :=
  ⟨⟨74900798467858, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74900798467858 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 7936817 (mod 8388608): B = 74901204266770 (mod 79164837199872), clock 43, endpoint 29690949152 + 31381059609 z. -/
def route429 : Chain :=
  ⟨⟨74901204266770, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74901204266770 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 7937262 (mod 8388608): B = 74905403813650 (mod 79164837199872), clock 43, endpoint 267233524724 + 282429536481 z. -/
def route430 : Chain :=
  ⟨⟨74905403813650, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74905403813650 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 7937490 (mod 8388608): B = 74907555491602 (mod 79164837199872), clock 43, endpoint 89080400360 + 94143178827 z. -/
def route431 : Chain :=
  ⟨⟨74907555491602, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74907555491602 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 7937514 (mod 8388608): B = 74907781984018 (mod 79164837199872), clock 43, endpoint 29693556569 + 31381059609 z. -/
def route432 : Chain :=
  ⟨⟨74907781984018, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74907781984018 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 7938036 (mod 8388608): B = 74912708194066 (mod 79164837199872), clock 43, endpoint 801778751786 + 847288609443 z. -/
def route433 : Chain :=
  ⟨⟨74912708194066, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74912708194066 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 7938420 (mod 8388608): B = 74916332072722 (mod 79164837199872), clock 43, endpoint 801817537580 + 847288609443 z. -/
def route434 : Chain :=
  ⟨⟨74916332072722, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74916332072722 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 7938466 (mod 8388608): B = 74916766183186 (mod 79164837199872), clock 43, endpoint 89091353756 + 94143178827 z. -/
def route435 : Chain :=
  ⟨⟨74916766183186, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74916766183186 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 7938526 (mod 8388608): B = 74917332414226 (mod 79164837199872), clock 43, endpoint 267276081359 + 282429536481 z. -/
def route436 : Chain :=
  ⟨⟨74917332414226, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74917332414226 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 7938585 (mod 8388608): B = 74917889208082 (mod 79164837199872), clock 43, endpoint 267278067785 + 282429536481 z. -/
def route437 : Chain :=
  ⟨⟨74917889208082, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74917889208082 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 7939058 (mod 8388608): B = 74922352996114 (mod 79164837199872), clock 43, endpoint 89097997619 + 94143178827 z. -/
def route438 : Chain :=
  ⟨⟨74922352996114, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74922352996114 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 7939085 (mod 8388608): B = 74922607800082 (mod 79164837199872), clock 43, endpoint 9899811182 + 10460353203 z. -/
def route439 : Chain :=
  ⟨⟨74922607800082, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74922607800082 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 7939195 (mod 8388608): B = 74923645890322 (mod 79164837199872), clock 43, endpoint 89099535134 + 94143178827 z. -/
def route440 : Chain :=
  ⟨⟨74923645890322, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74923645890322 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 7939230 (mod 8388608): B = 74923976191762 (mod 79164837199872), clock 43, endpoint 89099927930 + 94143178827 z. -/
def route441 : Chain :=
  ⟨⟨74923976191762, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74923976191762 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 7939270 (mod 8388608): B = 74924353679122 (mod 79164837199872), clock 43, endpoint 801903391553 + 847288609443 z. -/
def route442 : Chain :=
  ⟨⟨74924353679122, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74924353679122 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 7939475 (mod 8388608): B = 74926288301842 (mod 79164837199872), clock 43, endpoint 89102677502 + 94143178827 z. -/
def route443 : Chain :=
  ⟨⟨74926288301842, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74926288301842 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 7939613 (mod 8388608): B = 74927590633234 (mod 79164837199872), clock 43, endpoint 89104226240 + 94143178827 z. -/
def route444 : Chain :=
  ⟨⟨74927590633234, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74927590633234 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 7939715 (mod 8388608): B = 74928553226002 (mod 79164837199872), clock 43, endpoint 801948338633 + 847288609443 z. -/
def route445 : Chain :=
  ⟨⟨74928553226002, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74928553226002 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 7939753 (mod 8388608): B = 74928911838994 (mod 79164837199872), clock 43, endpoint 89105797424 + 94143178827 z. -/
def route446 : Chain :=
  ⟨⟨74928911838994, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74928911838994 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 7939882 (mod 8388608): B = 74930129235730 (mod 79164837199872), clock 43, endpoint 29702415053 + 31381059609 z. -/
def route447 : Chain :=
  ⟨⟨74930129235730, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74930129235730 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 7940023 (mod 8388608): B = 74931459878674 (mod 79164837199872), clock 43, endpoint 267326482691 + 282429536481 z. -/
def route448 : Chain :=
  ⟨⟨74931459878674, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74931459878674 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 7940231 (mod 8388608): B = 74933422812946 (mod 79164837199872), clock 43, endpoint 9901240211 + 10460353203 z. -/
def route449 : Chain :=
  ⟨⟨74933422812946, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74933422812946 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 7940510 (mod 8388608): B = 74936055787282 (mod 79164837199872), clock 43, endpoint 267342879116 + 282429536481 z. -/
def route450 : Chain :=
  ⟨⟨74936055787282, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74936055787282 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 7940643 (mod 8388608): B = 74937310932754 (mod 79164837199872), clock 43, endpoint 802042070969 + 847288609443 z. -/
def route451 : Chain :=
  ⟨⟨74937310932754, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74937310932754 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 7941149 (mod 8388608): B = 74942086147858 (mod 79164837199872), clock 43, endpoint 89121464372 + 94143178827 z. -/
def route452 : Chain :=
  ⟨⟨74942086147858, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74942086147858 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 7941343 (mod 8388608): B = 74943916961554 (mod 79164837199872), clock 43, endpoint 29707880528 + 31381059609 z. -/
def route453 : Chain :=
  ⟨⟨74943916961554, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74943916961554 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 7941552 (mod 8388608): B = 74945889333010 (mod 79164837199872), clock 43, endpoint 802133884217 + 847288609443 z. -/
def route454 : Chain :=
  ⟨⟨74945889333010, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74945889333010 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 7942161 (mod 8388608): B = 74951636578066 (mod 79164837199872), clock 43, endpoint 89132821787 + 94143178827 z. -/
def route455 : Chain :=
  ⟨⟨74951636578066, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74951636578066 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 7942379 (mod 8388608): B = 74953693884178 (mod 79164837199872), clock 43, endpoint 267405805028 + 282429536481 z. -/
def route456 : Chain :=
  ⟨⟨74953693884178, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74953693884178 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 7942763 (mod 8388608): B = 74957317762834 (mod 79164837199872), clock 43, endpoint 267418733627 + 282429536481 z. -/
def route457 : Chain :=
  ⟨⟨74957317762834, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74957317762834 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 7942839 (mod 8388608): B = 74958034988818 (mod 79164837199872), clock 43, endpoint 29713476935 + 31381059609 z. -/
def route458 : Chain :=
  ⟨⟨74958034988818, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74958034988818 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 7942990 (mod 8388608): B = 74959460003602 (mod 79164837199872), clock 43, endpoint 89142125438 + 94143178827 z. -/
def route459 : Chain :=
  ⟨⟨74959460003602, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74959460003602 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 7943022 (mod 8388608): B = 74959761993490 (mod 79164837199872), clock 43, endpoint 802282361087 + 847288609443 z. -/
def route460 : Chain :=
  ⟨⟨74959761993490, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74959761993490 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 7943095 (mod 8388608): B = 74960450907922 (mod 79164837199872), clock 43, endpoint 89143303826 + 94143178827 z. -/
def route461 : Chain :=
  ⟨⟨74960450907922, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74960450907922 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 7943308 (mod 8388608): B = 74962461028114 (mod 79164837199872), clock 43, endpoint 802311248423 + 847288609443 z. -/
def route462 : Chain :=
  ⟨⟨74962461028114, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74962461028114 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 7943783 (mod 8388608): B = 74966943690514 (mod 79164837199872), clock 43, endpoint 9905669453 + 10460353203 z. -/
def route463 : Chain :=
  ⟨⟨74966943690514, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74966943690514 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 7944093 (mod 8388608): B = 74969869217554 (mod 79164837199872), clock 43, endpoint 29718168041 + 31381059609 z. -/
def route464 : Chain :=
  ⟨⟨74969869217554, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74969869217554 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 7944222 (mod 8388608): B = 74971086614290 (mod 79164837199872), clock 43, endpoint 802403566694 + 847288609443 z. -/
def route465 : Chain :=
  ⟨⟨74971086614290, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74971086614290 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 7944240 (mod 8388608): B = 74971256483602 (mod 79164837199872), clock 43, endpoint 7221648463004 + 7625597484987 z. -/
def route466 : Chain :=
  ⟨⟨74971256483602, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74971256483602 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 7945131 (mod 8388608): B = 74979665014546 (mod 79164837199872), clock 43, endpoint 267498459983 + 282429536481 z. -/
def route467 : Chain :=
  ⟨⟨74979665014546, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74979665014546 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 7945222 (mod 8388608): B = 74980523798290 (mod 79164837199872), clock 43, endpoint 267501523790 + 282429536481 z. -/
def route468 : Chain :=
  ⟨⟨74980523798290, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74980523798290 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 7945455 (mod 8388608): B = 74982722662162 (mod 79164837199872), clock 43, endpoint 29723263166 + 31381059609 z. -/
def route469 : Chain :=
  ⟨⟨74982722662162, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74982722662162 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 7945488 (mod 8388608): B = 74983034089234 (mod 79164837199872), clock 43, endpoint 267510479537 + 282429536481 z. -/
def route470 : Chain :=
  ⟨⟨74983034089234, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74983034089234 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 7945521 (mod 8388608): B = 74983345516306 (mod 79164837199872), clock 43, endpoint 9907836689 + 10460353203 z. -/
def route471 : Chain :=
  ⟨⟨74983345516306, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74983345516306 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 7946049 (mod 8388608): B = 74988328349458 (mod 79164837199872), clock 43, endpoint 267529367411 + 282429536481 z. -/
def route472 : Chain :=
  ⟨⟨74988328349458, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74988328349458 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 7946390 (mod 8388608): B = 74991546429202 (mod 79164837199872), clock 43, endpoint 9908920307 + 10460353203 z. -/
def route473 : Chain :=
  ⟨⟨74991546429202, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74991546429202 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 7946461 (mod 8388608): B = 74992216469266 (mod 79164837199872), clock 43, endpoint 29727026525 + 31381059609 z. -/
def route474 : Chain :=
  ⟨⟨74992216469266, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74992216469266 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 7947527 (mod 8388608): B = 75002276507410 (mod 79164837199872), clock 43, endpoint 89193043019 + 94143178827 z. -/
def route475 : Chain :=
  ⟨⟨75002276507410, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75002276507410 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 7947716 (mod 8388608): B = 75004060135186 (mod 79164837199872), clock 43, endpoint 267585492341 + 282429536481 z. -/
def route476 : Chain :=
  ⟨⟨75004060135186, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75004060135186 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 7947938 (mod 8388608): B = 75006155190034 (mod 79164837199872), clock 43, endpoint 89197655564 + 94143178827 z. -/
def route477 : Chain :=
  ⟨⟨75006155190034, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75006155190034 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 7948580 (mod 8388608): B = 75012213862162 (mod 79164837199872), clock 43, endpoint 802843745060 + 847288609443 z. -/
def route478 : Chain :=
  ⟨⟨75012213862162, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75012213862162 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 7948656 (mod 8388608): B = 75012931088146 (mod 79164837199872), clock 43, endpoint 267617140472 + 282429536481 z. -/
def route479 : Chain :=
  ⟨⟨75012931088146, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75012931088146 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 7948893 (mod 8388608): B = 75015167700754 (mod 79164837199872), clock 43, endpoint 267625119845 + 282429536481 z. -/
def route480 : Chain :=
  ⟨⟨75015167700754, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75015167700754 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 7949152 (mod 8388608): B = 75017611931410 (mod 79164837199872), clock 43, endpoint 89211279971 + 94143178827 z. -/
def route481 : Chain :=
  ⟨⟨75017611931410, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75017611931410 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 7949358 (mod 8388608): B = 75019555991314 (mod 79164837199872), clock 43, endpoint 802922326697 + 847288609443 z. -/
def route482 : Chain :=
  ⟨⟨75019555991314, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75019555991314 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 7949981 (mod 8388608): B = 75025435356946 (mod 79164837199872), clock 43, endpoint 29740194542 + 31381059609 z. -/
def route483 : Chain :=
  ⟨⟨75025435356946, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75025435356946 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 7949991 (mod 8388608): B = 75025529728786 (mod 79164837199872), clock 43, endpoint 89220695852 + 94143178827 z. -/
def route484 : Chain :=
  ⟨⟨75025529728786, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75025529728786 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 7950019 (mod 8388608): B = 75025793969938 (mod 79164837199872), clock 43, endpoint 802989090785 + 847288609443 z. -/
def route485 : Chain :=
  ⟨⟨75025793969938, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75025793969938 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 7950370 (mod 8388608): B = 75029106421522 (mod 79164837199872), clock 43, endpoint 89224949270 + 94143178827 z. -/
def route486 : Chain :=
  ⟨⟨75029106421522, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75029106421522 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 7950411 (mod 8388608): B = 75029493346066 (mod 79164837199872), clock 43, endpoint 89225409404 + 94143178827 z. -/
def route487 : Chain :=
  ⟨⟨75029493346066, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75029493346066 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 7950455 (mod 8388608): B = 75029908582162 (mod 79164837199872), clock 43, endpoint 267677709608 + 282429536481 z. -/
def route488 : Chain :=
  ⟨⟨75029908582162, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75029908582162 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 7950536 (mod 8388608): B = 75030672994066 (mod 79164837199872), clock 43, endpoint 267680436734 + 282429536481 z. -/
def route489 : Chain :=
  ⟨⟨75030672994066, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75030672994066 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 7951092 (mod 8388608): B = 75035920068370 (mod 79164837199872), clock 43, endpoint 2409292406396 + 2541865828329 z. -/
def route490 : Chain :=
  ⟨⟨75035920068370, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75035920068370 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 7951240 (mod 8388608): B = 75037316771602 (mod 79164837199872), clock 43, endpoint 89234713055 + 94143178827 z. -/
def route491 : Chain :=
  ⟨⟨75037316771602, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75037316771602 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 7951538 (mod 8388608): B = 75040129052434 (mod 79164837199872), clock 43, endpoint 267714172298 + 282429536481 z. -/
def route492 : Chain :=
  ⟨⟨75040129052434, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75040129052434 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 7952161 (mod 8388608): B = 75046008418066 (mod 79164837199872), clock 43, endpoint 267735147599 + 282429536481 z. -/
def route493 : Chain :=
  ⟨⟨75046008418066, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75046008418066 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 7952444 (mod 8388608): B = 75048679141138 (mod 79164837199872), clock 43, endpoint 803234027117 + 847288609443 z. -/
def route494 : Chain :=
  ⟨⟨75048679141138, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75048679141138 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 7952560 (mod 8388608): B = 75049773854482 (mod 79164837199872), clock 43, endpoint 7229211692933 + 7625597484987 z. -/
def route495 : Chain :=
  ⟨⟨75049773854482, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75049773854482 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 7952719 (mod 8388608): B = 75051274366738 (mod 79164837199872), clock 43, endpoint 267753934469 + 282429536481 z. -/
def route496 : Chain :=
  ⟨⟨75051274366738, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75051274366738 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 7953171 (mod 8388608): B = 75055539973906 (mod 79164837199872), clock 43, endpoint 267769152506 + 282429536481 z. -/
def route497 : Chain :=
  ⟨⟨75055539973906, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75055539973906 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 7954145 (mod 8388608): B = 75064731791122 (mod 79164837199872), clock 43, endpoint 2410217508206 + 2541865828329 z. -/
def route498 : Chain :=
  ⟨⟨75064731791122, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75064731791122 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 7954724 (mod 8388608): B = 75070195920658 (mod 79164837199872), clock 43, endpoint 2410392953315 + 2541865828329 z. -/
def route499 : Chain :=
  ⟨⟨75070195920658, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75070195920658 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 7955032 (mod 8388608): B = 75073102573330 (mod 79164837199872), clock 43, endpoint 803495427212 + 847288609443 z. -/
def route500 : Chain :=
  ⟨⟨75073102573330, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75073102573330 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 7955128 (mod 8388608): B = 75074008542994 (mod 79164837199872), clock 43, endpoint 29759449025 + 31381059609 z. -/
def route501 : Chain :=
  ⟨⟨75074008542994, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75074008542994 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 7955367 (mod 8388608): B = 75076264029970 (mod 79164837199872), clock 43, endpoint 267843087929 + 282429536481 z. -/
def route502 : Chain :=
  ⟨⟨75076264029970, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75076264029970 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 7955399 (mod 8388608): B = 75076566019858 (mod 79164837199872), clock 43, endpoint 267844165310 + 282429536481 z. -/
def route503 : Chain :=
  ⟨⟨75076566019858, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75076566019858 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 7955593 (mod 8388608): B = 75078396833554 (mod 79164837199872), clock 43, endpoint 89283565649 + 94143178827 z. -/
def route504 : Chain :=
  ⟨⟨75078396833554, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75078396833554 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 7955604 (mod 8388608): B = 75078500642578 (mod 79164837199872), clock 43, endpoint 803553201884 + 847288609443 z. -/
def route505 : Chain :=
  ⟨⟨75078500642578, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75078500642578 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 7955886 (mod 8388608): B = 75081161928466 (mod 79164837199872), clock 43, endpoint 267860561735 + 282429536481 z. -/
def route506 : Chain :=
  ⟨⟨75081161928466, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75081161928466 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 7955920 (mod 8388608): B = 75081482792722 (mod 79164837199872), clock 43, endpoint 267861706454 + 282429536481 z. -/
def route507 : Chain :=
  ⟨⟨75081482792722, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75081482792722 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 7955990 (mod 8388608): B = 75082143395602 (mod 79164837199872), clock 43, endpoint 267864063230 + 282429536481 z. -/
def route508 : Chain :=
  ⟨⟨75082143395602, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75082143395602 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 7956290 (mod 8388608): B = 75084974550802 (mod 79164837199872), clock 43, endpoint 89291387900 + 94143178827 z. -/
def route509 : Chain :=
  ⟨⟨75084974550802, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75084974550802 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 7956384 (mod 8388608): B = 75085861646098 (mod 79164837199872), clock 43, endpoint 267877328510 + 282429536481 z. -/
def route510 : Chain :=
  ⟨⟨75085861646098, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75085861646098 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 7956617 (mod 8388608): B = 75088060509970 (mod 79164837199872), clock 43, endpoint 267885173207 + 282429536481 z. -/
def route511 : Chain :=
  ⟨⟨75088060509970, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75088060509970 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 7956900 (mod 8388608): B = 75090731233042 (mod 79164837199872), clock 43, endpoint 803684103941 + 847288609443 z. -/
def route512 : Chain :=
  ⟨⟨75090731233042, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75090731233042 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 7957057 (mod 8388608): B = 75092212870930 (mod 79164837199872), clock 43, endpoint 89299995743 + 94143178827 z. -/
def route513 : Chain :=
  ⟨⟨75092212870930, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75092212870930 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 7958235 (mod 8388608): B = 75103329873682 (mod 79164837199872), clock 43, endpoint 803818945181 + 847288609443 z. -/
def route514 : Chain :=
  ⟨⟨75103329873682, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75103329873682 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 7958398 (mod 8388608): B = 75104868134674 (mod 79164837199872), clock 43, endpoint 803835408941 + 847288609443 z. -/
def route515 : Chain :=
  ⟨⟨75104868134674, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75104868134674 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 7959005 (mod 8388608): B = 75110596505362 (mod 79164837199872), clock 43, endpoint 89321857643 + 94143178827 z. -/
def route516 : Chain :=
  ⟨⟨75110596505362, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75110596505362 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 7959038 (mod 8388608): B = 75110907932434 (mod 79164837199872), clock 43, endpoint 89322227993 + 94143178827 z. -/
def route517 : Chain :=
  ⟨⟨75110907932434, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75110907932434 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 7959714 (mod 8388608): B = 75117287468818 (mod 79164837199872), clock 43, endpoint 2411904993275 + 2541865828329 z. -/
def route518 : Chain :=
  ⟨⟨75117287468818, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75117287468818 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 7959979 (mod 8388608): B = 75119788322578 (mod 79164837199872), clock 43, endpoint 89332788593 + 94143178827 z. -/
def route519 : Chain :=
  ⟨⟨75119788322578, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75119788322578 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 7960029 (mod 8388608): B = 75120260181778 (mod 79164837199872), clock 43, endpoint 268000049189 + 282429536481 z. -/
def route520 : Chain :=
  ⟨⟨75120260181778, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75120260181778 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 7960296 (mod 8388608): B = 75122779909906 (mod 79164837199872), clock 43, endpoint 804027115811 + 847288609443 z. -/
def route521 : Chain :=
  ⟨⟨75122779909906, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75122779909906 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 7960395 (mod 8388608): B = 75123714191122 (mod 79164837199872), clock 43, endpoint 89337457253 + 94143178827 z. -/
def route522 : Chain :=
  ⟨⟨75123714191122, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75123714191122 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 7960399 (mod 8388608): B = 75123751939858 (mod 79164837199872), clock 43, endpoint 89337502145 + 94143178827 z. -/
def route523 : Chain :=
  ⟨⟨75123751939858, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75123751939858 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 7960764 (mod 8388608): B = 75127196512018 (mod 79164837199872), clock 43, endpoint 804074385998 + 847288609443 z. -/
def route524 : Chain :=
  ⟨⟨75127196512018, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75127196512018 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 7960847 (mod 8388608): B = 75127979798290 (mod 79164837199872), clock 43, endpoint 29780843312 + 31381059609 z. -/
def route525 : Chain :=
  ⟨⟨75127979798290, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75127979798290 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 7961174 (mod 8388608): B = 75131065757458 (mod 79164837199872), clock 43, endpoint 804115797914 + 847288609443 z. -/
def route526 : Chain :=
  ⟨⟨75131065757458, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75131065757458 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 7961262 (mod 8388608): B = 75131896229650 (mod 79164837199872), clock 43, endpoint 268041562109 + 282429536481 z. -/
def route527 : Chain :=
  ⟨⟨75131896229650, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75131896229650 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 7961335 (mod 8388608): B = 75132585144082 (mod 79164837199872), clock 43, endpoint 89348006630 + 94143178827 z. -/
def route528 : Chain :=
  ⟨⟨75132585144082, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75132585144082 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 7961560 (mod 8388608): B = 75134708510482 (mod 79164837199872), clock 43, endpoint 268051595240 + 282429536481 z. -/
def route529 : Chain :=
  ⟨⟨75134708510482, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75134708510482 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 7962471 (mod 8388608): B = 75143305785106 (mod 79164837199872), clock 43, endpoint 268082266997 + 282429536481 z. -/
def route530 : Chain :=
  ⟨⟨75143305785106, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75143305785106 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 7962546 (mod 8388608): B = 75144013573906 (mod 79164837199872), clock 43, endpoint 268084792109 + 282429536481 z. -/
def route531 : Chain :=
  ⟨⟨75144013573906, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75144013573906 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 7962819 (mod 8388608): B = 75146589925138 (mod 79164837199872), clock 43, endpoint 804281950601 + 847288609443 z. -/
def route532 : Chain :=
  ⟨⟨75146589925138, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75146589925138 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 7962867 (mod 8388608): B = 75147042909970 (mod 79164837199872), clock 43, endpoint 89365199870 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨75147042909970, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75147042909970 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 7963999 (mod 8388608): B = 75157725802258 (mod 79164837199872), clock 43, endpoint 268133712041 + 282429536481 z. -/
def route534 : Chain :=
  ⟨⟨75157725802258, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75157725802258 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 7964400 (mod 8388608): B = 75161510113042 (mod 79164837199872), clock 43, endpoint 89382404333 + 94143178827 z. -/
def route535 : Chain :=
  ⟨⟨75161510113042, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75161510113042 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 7964600 (mod 8388608): B = 75163397549842 (mod 79164837199872), clock 43, endpoint 29794882961 + 31381059609 z. -/
def route536 : Chain :=
  ⟨⟨75163397549842, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75163397549842 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 7964632 (mod 8388608): B = 75163699539730 (mod 79164837199872), clock 43, endpoint 29795002670 + 31381059609 z. -/
def route537 : Chain :=
  ⟨⟨75163699539730, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75163699539730 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 7964801 (mod 8388608): B = 75165294423826 (mod 79164837199872), clock 43, endpoint 268160713958 + 282429536481 z. -/
def route538 : Chain :=
  ⟨⟨75165294423826, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75165294423826 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 7964867 (mod 8388608): B = 75165917277970 (mod 79164837199872), clock 43, endpoint 268162936058 + 282429536481 z. -/
def route539 : Chain :=
  ⟨⟨75165917277970, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75165917277970 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 7965167 (mod 8388608): B = 75168748433170 (mod 79164837199872), clock 43, endpoint 89391012176 + 94143178827 z. -/
def route540 : Chain :=
  ⟨⟨75168748433170, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75168748433170 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 7965435 (mod 8388608): B = 75171277598482 (mod 79164837199872), clock 43, endpoint 268182059609 + 282429536481 z. -/
def route541 : Chain :=
  ⟨⟨75171277598482, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75171277598482 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 7965462 (mod 8388608): B = 75171532402450 (mod 79164837199872), clock 43, endpoint 268182968651 + 282429536481 z. -/
def route542 : Chain :=
  ⟨⟨75171532402450, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75171532402450 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 7965536 (mod 8388608): B = 75172230754066 (mod 79164837199872), clock 43, endpoint 29798384456 + 31381059609 z. -/
def route543 : Chain :=
  ⟨⟨75172230754066, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75172230754066 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 7966427 (mod 8388608): B = 75180639285010 (mod 79164837199872), clock 43, endpoint 804646375463 + 847288609443 z. -/
def route544 : Chain :=
  ⟨⟨75180639285010, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75180639285010 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 7966696 (mod 8388608): B = 75183177887506 (mod 79164837199872), clock 43, endpoint 89408171747 + 94143178827 z. -/
def route545 : Chain :=
  ⟨⟨75183177887506, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75183177887506 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 7966767 (mod 8388608): B = 75183847927570 (mod 79164837199872), clock 43, endpoint 29802989522 + 31381059609 z. -/
def route546 : Chain :=
  ⟨⟨75183847927570, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75183847927570 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 7966908 (mod 8388608): B = 75185178570514 (mod 79164837199872), clock 43, endpoint 2414084876129 + 2541865828329 z. -/
def route547 : Chain :=
  ⟨⟨75185178570514, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75185178570514 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 7966978 (mod 8388608): B = 75185839173394 (mod 79164837199872), clock 43, endpoint 89411336561 + 94143178827 z. -/
def route548 : Chain :=
  ⟨⟨75185839173394, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75185839173394 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 7967147 (mod 8388608): B = 75187434057490 (mod 79164837199872), clock 43, endpoint 804719098829 + 847288609443 z. -/
def route549 : Chain :=
  ⟨⟨75187434057490, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75187434057490 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 7967869 (mod 8388608): B = 75194247704338 (mod 79164837199872), clock 43, endpoint 29807112008 + 31381059609 z. -/
def route550 : Chain :=
  ⟨⟨75194247704338, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75194247704338 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 7967872 (mod 8388608): B = 75194276015890 (mod 79164837199872), clock 43, endpoint 268264109072 + 282429536481 z. -/
def route551 : Chain :=
  ⟨⟨75194276015890, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75194276015890 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 7967914 (mod 8388608): B = 75194672377618 (mod 79164837199872), clock 43, endpoint 804796569416 + 847288609443 z. -/
def route552 : Chain :=
  ⟨⟨75194672377618, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75194672377618 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 7968267 (mod 8388608): B = 75198003703570 (mod 79164837199872), clock 43, endpoint 89425802675 + 94143178827 z. -/
def route553 : Chain :=
  ⟨⟨75198003703570, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75198003703570 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 7968315 (mod 8388608): B = 75198456688402 (mod 79164837199872), clock 43, endpoint 268279024097 + 282429536481 z. -/
def route554 : Chain :=
  ⟨⟨75198456688402, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75198456688402 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 7968534 (mod 8388608): B = 75200523431698 (mod 79164837199872), clock 43, endpoint 29809599716 + 31381059609 z. -/
def route555 : Chain :=
  ⟨⟨75200523431698, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75200523431698 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 7969053 (mod 8388608): B = 75205421330194 (mod 79164837199872), clock 43, endpoint 29811541250 + 31381059609 z. -/
def route556 : Chain :=
  ⟨⟨75205421330194, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75205421330194 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 7969103 (mod 8388608): B = 75205893189394 (mod 79164837199872), clock 43, endpoint 268305554657 + 282429536481 z. -/
def route557 : Chain :=
  ⟨⟨75205893189394, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75205893189394 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 7969451 (mod 8388608): B = 75209177329426 (mod 79164837199872), clock 43, endpoint 89439090401 + 94143178827 z. -/
def route558 : Chain :=
  ⟨⟨75209177329426, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75209177329426 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 7969508 (mod 8388608): B = 75209715248914 (mod 79164837199872), clock 43, endpoint 268319190287 + 282429536481 z. -/
def route559 : Chain :=
  ⟨⟨75209715248914, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75209715248914 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 7969655 (mod 8388608): B = 75211102514962 (mod 79164837199872), clock 43, endpoint 89441379839 + 94143178827 z. -/
def route560 : Chain :=
  ⟨⟨75211102514962, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75211102514962 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 7969679 (mod 8388608): B = 75211329007378 (mod 79164837199872), clock 43, endpoint 9937961021 + 10460353203 z. -/
def route561 : Chain :=
  ⟨⟨75211329007378, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75211329007378 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 7970256 (mod 8388608): B = 75216774262546 (mod 79164837199872), clock 43, endpoint 805033122356 + 847288609443 z. -/
def route562 : Chain :=
  ⟨⟨75216774262546, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75216774262546 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 7970271 (mod 8388608): B = 75216915820306 (mod 79164837199872), clock 43, endpoint 9938699228 + 10460353203 z. -/
def route563 : Chain :=
  ⟨⟨75216915820306, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75216915820306 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 7970457 (mod 8388608): B = 75218671136530 (mod 79164837199872), clock 43, endpoint 89450380478 + 94143178827 z. -/
def route564 : Chain :=
  ⟨⟨75218671136530, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75218671136530 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 7970829 (mod 8388608): B = 75222181768978 (mod 79164837199872), clock 43, endpoint 29818185113 + 31381059609 z. -/
def route565 : Chain :=
  ⟨⟨75222181768978, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75222181768978 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 7970866 (mod 8388608): B = 75222530944786 (mod 79164837199872), clock 43, endpoint 268364911736 + 282429536481 z. -/
def route566 : Chain :=
  ⟨⟨75222530944786, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75222530944786 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 7971447 (mod 8388608): B = 75228013948690 (mod 79164837199872), clock 43, endpoint 268384472975 + 282429536481 z. -/
def route567 : Chain :=
  ⟨⟨75228013948690, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75228013948690 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 7971516 (mod 8388608): B = 75228665114386 (mod 79164837199872), clock 43, endpoint 268386796082 + 282429536481 z. -/
def route568 : Chain :=
  ⟨⟨75228665114386, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75228665114386 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 7972057 (mod 8388608): B = 75233770630930 (mod 79164837199872), clock 43, endpoint 29822778956 + 31381059609 z. -/
def route569 : Chain :=
  ⟨⟨75233770630930, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75233770630930 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 7972125 (mod 8388608): B = 75234412359442 (mod 79164837199872), clock 43, endpoint 7246997100830 + 7625597484987 z. -/
def route570 : Chain :=
  ⟨⟨75234412359442, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75234412359442 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 7972412 (mod 8388608): B = 75237120831250 (mod 79164837199872), clock 43, endpoint 2415752665292 + 2541865828329 z. -/
def route571 : Chain :=
  ⟨⟨75237120831250, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75237120831250 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 7972573 (mod 8388608): B = 75238640217874 (mod 79164837199872), clock 43, endpoint 29824709267 + 31381059609 z. -/
def route572 : Chain :=
  ⟨⟨75238640217874, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75238640217874 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 7972701 (mod 8388608): B = 75239848177426 (mod 79164837199872), clock 43, endpoint 268426692929 + 282429536481 z. -/
def route573 : Chain :=
  ⟨⟨75239848177426, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75239848177426 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 7973264 (mod 8388608): B = 75245161312018 (mod 79164837199872), clock 43, endpoint 29827294238 + 31381059609 z. -/
def route574 : Chain :=
  ⟨⟨75245161312018, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75245161312018 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 7973395 (mod 8388608): B = 75246397583122 (mod 79164837199872), clock 43, endpoint 2416050528077 + 2541865828329 z. -/
def route575 : Chain :=
  ⟨⟨75246397583122, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75246397583122 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 7973751 (mod 8388608): B = 75249757220626 (mod 79164837199872), clock 43, endpoint 29829116063 + 31381059609 z. -/
def route576 : Chain :=
  ⟨⟨75249757220626, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75249757220626 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 7973759 (mod 8388608): B = 75249832718098 (mod 79164837199872), clock 43, endpoint 268462313909 + 282429536481 z. -/
def route577 : Chain :=
  ⟨⟨75249832718098, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75249832718098 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 7973833 (mod 8388608): B = 75250531069714 (mod 79164837199872), clock 43, endpoint 29829422819 + 31381059609 z. -/
def route578 : Chain :=
  ⟨⟨75250531069714, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75250531069714 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 7973871 (mod 8388608): B = 75250889682706 (mod 79164837199872), clock 43, endpoint 29829564974 + 31381059609 z. -/
def route579 : Chain :=
  ⟨⟨75250889682706, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75250889682706 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 7974066 (mod 8388608): B = 75252729933586 (mod 79164837199872), clock 43, endpoint 29830294451 + 31381059609 z. -/
def route580 : Chain :=
  ⟨⟨75252729933586, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75252729933586 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 7974312 (mod 8388608): B = 75255051480850 (mod 79164837199872), clock 43, endpoint 268480932437 + 282429536481 z. -/
def route581 : Chain :=
  ⟨⟨75255051480850, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75255051480850 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 7974730 (mod 8388608): B = 75258996223762 (mod 79164837199872), clock 43, endpoint 9944259473 + 10460353203 z. -/
def route582 : Chain :=
  ⟨⟨75258996223762, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75258996223762 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 7974913 (mod 8388608): B = 75260723228434 (mod 79164837199872), clock 43, endpoint 89500389014 + 94143178827 z. -/
def route583 : Chain :=
  ⟨⟨75260723228434, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75260723228434 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 7975632 (mod 8388608): B = 75267508563730 (mod 79164837199872), clock 43, endpoint 29836152722 + 31381059609 z. -/
def route584 : Chain :=
  ⟨⟨75267508563730, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75267508563730 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 7975948 (mod 8388608): B = 75270490713874 (mod 79164837199872), clock 43, endpoint 268536013652 + 282429536481 z. -/
def route585 : Chain :=
  ⟨⟨75270490713874, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75270490713874 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 7976258 (mod 8388608): B = 75273416240914 (mod 79164837199872), clock 43, endpoint 9946164845 + 10460353203 z. -/
def route586 : Chain :=
  ⟨⟨75273416240914, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75273416240914 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 7976656 (mod 8388608): B = 75277172240146 (mod 79164837199872), clock 43, endpoint 268559850755 + 282429536481 z. -/
def route587 : Chain :=
  ⟨⟨75277172240146, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75277172240146 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 7976784 (mod 8388608): B = 75278380199698 (mod 79164837199872), clock 43, endpoint 268564160288 + 282429536481 z. -/
def route588 : Chain :=
  ⟨⟨75278380199698, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75278380199698 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 7977165 (mod 8388608): B = 75281975766802 (mod 79164837199872), clock 43, endpoint 9947295848 + 10460353203 z. -/
def route589 : Chain :=
  ⟨⟨75281975766802, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75281975766802 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 7977262 (mod 8388608): B = 75282891173650 (mod 79164837199872), clock 43, endpoint 268580253701 + 282429536481 z. -/
def route590 : Chain :=
  ⟨⟨75282891173650, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75282891173650 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 7977374 (mod 8388608): B = 75283948138258 (mod 79164837199872), clock 43, endpoint 805752073619 + 847288609443 z. -/
def route591 : Chain :=
  ⟨⟨75283948138258, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75283948138258 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 7977385 (mod 8388608): B = 75284051947282 (mod 79164837199872), clock 43, endpoint 29842710545 + 31381059609 z. -/
def route592 : Chain :=
  ⟨⟨75284051947282, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75284051947282 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 7977618 (mod 8388608): B = 75286250811154 (mod 79164837199872), clock 43, endpoint 29843582177 + 31381059609 z. -/
def route593 : Chain :=
  ⟨⟨75286250811154, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75286250811154 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 7977619 (mod 8388608): B = 75286260248338 (mod 79164837199872), clock 43, endpoint 268592273255 + 282429536481 z. -/
def route594 : Chain :=
  ⟨⟨75286260248338, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75286260248338 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 7977858 (mod 8388608): B = 75288515735314 (mod 79164837199872), clock 43, endpoint 805800959882 + 847288609443 z. -/
def route595 : Chain :=
  ⟨⟨75288515735314, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75288515735314 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 7978393 (mod 8388608): B = 75293564628754 (mod 79164837199872), clock 43, endpoint 89539444154 + 94143178827 z. -/
def route596 : Chain :=
  ⟨⟨75293564628754, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75293564628754 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 7978847 (mod 8388608): B = 75297849110290 (mod 79164837199872), clock 43, endpoint 89544539279 + 94143178827 z. -/
def route597 : Chain :=
  ⟨⟨75297849110290, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75297849110290 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 7979452 (mod 8388608): B = 75303558606610 (mod 79164837199872), clock 43, endpoint 2417885883992 + 2541865828329 z. -/
def route598 : Chain :=
  ⟨⟨75303558606610, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75303558606610 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 7980168 (mod 8388608): B = 75310315630354 (mod 79164837199872), clock 43, endpoint 89559364520 + 94143178827 z. -/
def route599 : Chain :=
  ⟨⟨75310315630354, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75310315630354 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 7980623 (mod 8388608): B = 75314609549074 (mod 79164837199872), clock 43, endpoint 89564470868 + 94143178827 z. -/
def route600 : Chain :=
  ⟨⟨75314609549074, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75314609549074 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 7980656 (mod 8388608): B = 75314920976146 (mod 79164837199872), clock 43, endpoint 89564841218 + 94143178827 z. -/
def route601 : Chain :=
  ⟨⟨75314920976146, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75314920976146 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 7980866 (mod 8388608): B = 75316902784786 (mod 79164837199872), clock 43, endpoint 89567197994 + 94143178827 z. -/
def route602 : Chain :=
  ⟨⟨75316902784786, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75316902784786 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 7980880 (mod 8388608): B = 75317034905362 (mod 79164837199872), clock 43, endpoint 268702065335 + 282429536481 z. -/
def route603 : Chain :=
  ⟨⟨75317034905362, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75317034905362 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 7981193 (mod 8388608): B = 75319988743954 (mod 79164837199872), clock 43, endpoint 2418413431403 + 2541865828329 z. -/
def route604 : Chain :=
  ⟨⟨75319988743954, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75319988743954 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 7982064 (mod 8388608): B = 75328208531218 (mod 79164837199872), clock 43, endpoint 268741928513 + 282429536481 z. -/
def route605 : Chain :=
  ⟨⟨75328208531218, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75328208531218 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 7982638 (mod 8388608): B = 75333625474834 (mod 79164837199872), clock 43, endpoint 806283762221 + 847288609443 z. -/
def route606 : Chain :=
  ⟨⟨75333625474834, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75333625474834 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 7982703 (mod 8388608): B = 75334238891794 (mod 79164837199872), clock 43, endpoint 9954201575 + 10460353203 z. -/
def route607 : Chain :=
  ⟨⟨75334238891794, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75334238891794 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 7982744 (mod 8388608): B = 75334625816338 (mod 79164837199872), clock 43, endpoint 89588274302 + 94143178827 z. -/
def route608 : Chain :=
  ⟨⟨75334625816338, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75334625816338 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 7982943 (mod 8388608): B = 75336503815954 (mod 79164837199872), clock 43, endpoint 29863502543 + 31381059609 z. -/
def route609 : Chain :=
  ⟨⟨75336503815954, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75336503815954 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 7983024 (mod 8388608): B = 75337268227858 (mod 79164837199872), clock 43, endpoint 806322750023 + 847288609443 z. -/
def route610 : Chain :=
  ⟨⟨75337268227858, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75337268227858 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 7983295 (mod 8388608): B = 75339825704722 (mod 79164837199872), clock 43, endpoint 9954939782 + 10460353203 z. -/
def route611 : Chain :=
  ⟨⟨75339825704722, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75339825704722 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 7983303 (mod 8388608): B = 75339901202194 (mod 79164837199872), clock 43, endpoint 89594547815 + 94143178827 z. -/
def route612 : Chain :=
  ⟨⟨75339901202194, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75339901202194 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 7983735 (mod 8388608): B = 75343978065682 (mod 79164837199872), clock 43, endpoint 268798188116 + 282429536481 z. -/
def route613 : Chain :=
  ⟨⟨75343978065682, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75343978065682 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 7984041 (mod 8388608): B = 75346865843986 (mod 79164837199872), clock 43, endpoint 89602830200 + 94143178827 z. -/
def route614 : Chain :=
  ⟨⟨75346865843986, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75346865843986 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 7984231 (mod 8388608): B = 75348658908946 (mod 79164837199872), clock 43, endpoint 9956106947 + 10460353203 z. -/
def route615 : Chain :=
  ⟨⟨75348658908946, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75348658908946 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 7984268 (mod 8388608): B = 75349008084754 (mod 79164837199872), clock 43, endpoint 268816133279 + 282429536481 z. -/
def route616 : Chain :=
  ⟨⟨75349008084754, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75349008084754 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 7984555 (mod 8388608): B = 75351716556562 (mod 79164837199872), clock 43, endpoint 89608598687 + 94143178827 z. -/
def route617 : Chain :=
  ⟨⟨75351716556562, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75351716556562 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 7984605 (mod 8388608): B = 75352188415762 (mod 79164837199872), clock 43, endpoint 2419447315241 + 2541865828329 z. -/
def route618 : Chain :=
  ⟨⟨75352188415762, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75352188415762 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 7984659 (mod 8388608): B = 75352698023698 (mod 79164837199872), clock 43, endpoint 89609765852 + 94143178827 z. -/
def route619 : Chain :=
  ⟨⟨75352698023698, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75352698023698 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 7984686 (mod 8388608): B = 75352952827666 (mod 79164837199872), clock 43, endpoint 268830206597 + 282429536481 z. -/
def route620 : Chain :=
  ⟨⟨75352952827666, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75352952827666 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 7985011 (mod 8388608): B = 75356019912466 (mod 79164837199872), clock 43, endpoint 268841148770 + 282429536481 z. -/
def route621 : Chain :=
  ⟨⟨75356019912466, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75356019912466 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 7985658 (mod 8388608): B = 75362125770514 (mod 79164837199872), clock 43, endpoint 29873659124 + 31381059609 z. -/
def route622 : Chain :=
  ⟨⟨75362125770514, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75362125770514 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 7985866 (mod 8388608): B = 75364088704786 (mod 79164837199872), clock 43, endpoint 29874437234 + 31381059609 z. -/
def route623 : Chain :=
  ⟨⟨75364088704786, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75364088704786 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 7985974 (mod 8388608): B = 75365107920658 (mod 79164837199872), clock 43, endpoint 268873571270 + 282429536481 z. -/
def route624 : Chain :=
  ⟨⟨75365107920658, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75365107920658 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 7986135 (mod 8388608): B = 75366627307282 (mod 79164837199872), clock 43, endpoint 806636975561 + 847288609443 z. -/
def route625 : Chain :=
  ⟨⟨75366627307282, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75366627307282 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 7986159 (mod 8388608): B = 75366853799698 (mod 79164837199872), clock 43, endpoint 9958511108 + 10460353203 z. -/
def route626 : Chain :=
  ⟨⟨75366853799698, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75366853799698 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 7986300 (mod 8388608): B = 75368184442642 (mod 79164837199872), clock 43, endpoint 806653641332 + 847288609443 z. -/
def route627 : Chain :=
  ⟨⟨75368184442642, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75368184442642 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 7986737 (mod 8388608): B = 75372308492050 (mod 79164837199872), clock 43, endpoint 29877695570 + 31381059609 z. -/
def route628 : Chain :=
  ⟨⟨75372308492050, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75372308492050 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 7987022 (mod 8388608): B = 75374998089490 (mod 79164837199872), clock 43, endpoint 268908855569 + 282429536481 z. -/
def route629 : Chain :=
  ⟨⟨75374998089490, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75374998089490 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 7987250 (mod 8388608): B = 75377149767442 (mod 79164837199872), clock 43, endpoint 2420248787318 + 2541865828329 z. -/
def route630 : Chain :=
  ⟨⟨75377149767442, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75377149767442 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 7987495 (mod 8388608): B = 75379461877522 (mod 79164837199872), clock 43, endpoint 268924780640 + 282429536481 z. -/
def route631 : Chain :=
  ⟨⟨75379461877522, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75379461877522 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 7987517 (mod 8388608): B = 75379669495570 (mod 79164837199872), clock 43, endpoint 89641840448 + 94143178827 z. -/
def route632 : Chain :=
  ⟨⟨75379669495570, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75379669495570 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 7987931 (mod 8388608): B = 75383576489746 (mod 79164837199872), clock 43, endpoint 89646486662 + 94143178827 z. -/
def route633 : Chain :=
  ⟨⟨75383576489746, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75383576489746 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 7987965 (mod 8388608): B = 75383897354002 (mod 79164837199872), clock 43, endpoint 29882289413 + 31381059609 z. -/
def route634 : Chain :=
  ⟨⟨75383897354002, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75383897354002 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 7988349 (mod 8388608): B = 75387521232658 (mod 79164837199872), clock 43, endpoint 89651177768 + 94143178827 z. -/
def route635 : Chain :=
  ⟨⟨75387521232658, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75387521232658 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 7988585 (mod 8388608): B = 75389748408082 (mod 79164837199872), clock 43, endpoint 9961536260 + 10460353203 z. -/
def route636 : Chain :=
  ⟨⟨75389748408082, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75389748408082 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 7988678 (mod 8388608): B = 75390626066194 (mod 79164837199872), clock 43, endpoint 268964610149 + 282429536481 z. -/
def route637 : Chain :=
  ⟨⟨75390626066194, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75390626066194 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 7988976 (mod 8388608): B = 75393438347026 (mod 79164837199872), clock 43, endpoint 89658214427 + 94143178827 z. -/
def route638 : Chain :=
  ⟨⟨75393438347026, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75393438347026 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 7988996 (mod 8388608): B = 75393627090706 (mod 79164837199872), clock 43, endpoint 806925949931 + 847288609443 z. -/
def route639 : Chain :=
  ⟨⟨75393627090706, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75393627090706 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 7989149 (mod 8388608): B = 75395070979858 (mod 79164837199872), clock 43, endpoint 29886718655 + 31381059609 z. -/
def route640 : Chain :=
  ⟨⟨75395070979858, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75395070979858 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 7989487 (mod 8388608): B = 75398260748050 (mod 79164837199872), clock 43, endpoint 29887983083 + 31381059609 z. -/
def route641 : Chain :=
  ⟨⟨75398260748050, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75398260748050 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 7989549 (mod 8388608): B = 75398845853458 (mod 79164837199872), clock 43, endpoint 268993935173 + 282429536481 z. -/
def route642 : Chain :=
  ⟨⟨75398845853458, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75398845853458 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 7989793 (mod 8388608): B = 75401148526354 (mod 79164837199872), clock 43, endpoint 269002150220 + 282429536481 z. -/
def route643 : Chain :=
  ⟨⟨75401148526354, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75401148526354 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 7989871 (mod 8388608): B = 75401884626706 (mod 79164837199872), clock 43, endpoint 3321046622 + 3486784401 z. -/
def route644 : Chain :=
  ⟨⟨75401884626706, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75401884626706 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 7990055 (mod 8388608): B = 75403621068562 (mod 79164837199872), clock 43, endpoint 89670323765 + 94143178827 z. -/
def route645 : Chain :=
  ⟨⟨75403621068562, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75403621068562 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 7990384 (mod 8388608): B = 75406725902098 (mod 79164837199872), clock 43, endpoint 269022048140 + 282429536481 z. -/
def route646 : Chain :=
  ⟨⟨75406725902098, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75406725902098 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 7990395 (mod 8388608): B = 75406829711122 (mod 79164837199872), clock 43, endpoint 269022418490 + 282429536481 z. -/
def route647 : Chain :=
  ⟨⟨75406829711122, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75406829711122 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 7990509 (mod 8388608): B = 75407905550098 (mod 79164837199872), clock 43, endpoint 89675418890 + 94143178827 z. -/
def route648 : Chain :=
  ⟨⟨75407905550098, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75407905550098 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 7990708 (mod 8388608): B = 75409783549714 (mod 79164837199872), clock 43, endpoint 269032956644 + 282429536481 z. -/
def route649 : Chain :=
  ⟨⟨75409783549714, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75409783549714 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 7991830 (mod 8388608): B = 75420372070162 (mod 79164837199872), clock 43, endpoint 89690244131 + 94143178827 z. -/
def route650 : Chain :=
  ⟨⟨75420372070162, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75420372070162 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 7991927 (mod 8388608): B = 75421287477010 (mod 79164837199872), clock 43, endpoint 269073998210 + 282429536481 z. -/
def route651 : Chain :=
  ⟨⟨75421287477010, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75421287477010 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 7992145 (mod 8388608): B = 75423344783122 (mod 79164837199872), clock 43, endpoint 89693779295 + 94143178827 z. -/
def route652 : Chain :=
  ⟨⟨75423344783122, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75423344783122 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 7992386 (mod 8388608): B = 75425619144466 (mod 79164837199872), clock 43, endpoint 29898827993 + 31381059609 z. -/
def route653 : Chain :=
  ⟨⟨75425619144466, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75425619144466 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 7992543 (mod 8388608): B = 75427100782354 (mod 79164837199872), clock 43, endpoint 269094737837 + 282429536481 z. -/
def route654 : Chain :=
  ⟨⟨75427100782354, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75427100782354 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 7993431 (mod 8388608): B = 75435481001746 (mod 79164837199872), clock 43, endpoint 89708211740 + 94143178827 z. -/
def route655 : Chain :=
  ⟨⟨75435481001746, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75435481001746 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 7994259 (mod 8388608): B = 75443294990098 (mod 79164837199872), clock 43, endpoint 269152512509 + 282429536481 z. -/
def route656 : Chain :=
  ⟨⟨75443294990098, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75443294990098 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 7994384 (mod 8388608): B = 75444474638098 (mod 79164837199872), clock 43, endpoint 807470163110 + 847288609443 z. -/
def route657 : Chain :=
  ⟨⟨75444474638098, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75444474638098 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 7994436 (mod 8388608): B = 75444965371666 (mod 79164837199872), clock 43, endpoint 2422426246058 + 2541865828329 z. -/
def route658 : Chain :=
  ⟨⟨75444965371666, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75444965371666 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 7994441 (mod 8388608): B = 75445012557586 (mod 79164837199872), clock 43, endpoint 89719546709 + 94143178827 z. -/
def route659 : Chain :=
  ⟨⟨75445012557586, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75445012557586 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 7995362 (mod 8388608): B = 75453704204050 (mod 79164837199872), clock 43, endpoint 269189648561 + 282429536481 z. -/
def route660 : Chain :=
  ⟨⟨75453704204050, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75453704204050 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 7995538 (mod 8388608): B = 75455365148434 (mod 79164837199872), clock 43, endpoint 269195574170 + 282429536481 z. -/
def route661 : Chain :=
  ⟨⟨75455365148434, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75455365148434 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 7995590 (mod 8388608): B = 75455855882002 (mod 79164837199872), clock 43, endpoint 89732441639 + 94143178827 z. -/
def route662 : Chain :=
  ⟨⟨75455855882002, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75455855882002 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 7996092 (mod 8388608): B = 75460593348370 (mod 79164837199872), clock 43, endpoint 2422928037278 + 2541865828329 z. -/
def route663 : Chain :=
  ⟨⟨75460593348370, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75460593348370 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 7996214 (mod 8388608): B = 75461744684818 (mod 79164837199872), clock 43, endpoint 807655001663 + 847288609443 z. -/
def route664 : Chain :=
  ⟨⟨75461744684818, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75461744684818 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 7996671 (mod 8388608): B = 75466057477906 (mod 79164837199872), clock 43, endpoint 89744573423 + 94143178827 z. -/
def route665 : Chain :=
  ⟨⟨75466057477906, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75466057477906 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 7996797 (mod 8388608): B = 75467246563090 (mod 79164837199872), clock 43, endpoint 9971776388 + 10460353203 z. -/
def route666 : Chain :=
  ⟨⟨75467246563090, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75467246563090 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 7997379 (mod 8388608): B = 75472739004178 (mod 79164837199872), clock 43, endpoint 807772672106 + 847288609443 z. -/
def route667 : Chain :=
  ⟨⟨75472739004178, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75472739004178 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 7997389 (mod 8388608): B = 75472833376018 (mod 79164837199872), clock 43, endpoint 9972514595 + 10460353203 z. -/
def route668 : Chain :=
  ⟨⟨75472833376018, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75472833376018 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 7997543 (mod 8388608): B = 75474286702354 (mod 79164837199872), clock 43, endpoint 89754359654 + 94143178827 z. -/
def route669 : Chain :=
  ⟨⟨75474286702354, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75474286702354 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 7997935 (mod 8388608): B = 75477986078482 (mod 79164837199872), clock 43, endpoint 89758758968 + 94143178827 z. -/
def route670 : Chain :=
  ⟨⟨75477986078482, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75477986078482 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 7998135 (mod 8388608): B = 75479873515282 (mod 79164837199872), clock 43, endpoint 89761003517 + 94143178827 z. -/
def route671 : Chain :=
  ⟨⟨75479873515282, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75479873515282 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 7998282 (mod 8388608): B = 75481260781330 (mod 79164837199872), clock 43, endpoint 89762653259 + 94143178827 z. -/
def route672 : Chain :=
  ⟨⟨75481260781330, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75481260781330 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 7998680 (mod 8388608): B = 75485016780562 (mod 79164837199872), clock 43, endpoint 269301359729 + 282429536481 z. -/
def route673 : Chain :=
  ⟨⟨75485016780562, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75485016780562 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 7998921 (mod 8388608): B = 75487291141906 (mod 79164837199872), clock 43, endpoint 29923274864 + 31381059609 z. -/
def route674 : Chain :=
  ⟨⟨75487291141906, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75487291141906 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 7999521 (mod 8388608): B = 75492953452306 (mod 79164837199872), clock 43, endpoint 807989024117 + 847288609443 z. -/
def route675 : Chain :=
  ⟨⟨75492953452306, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75492953452306 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 7999572 (mod 8388608): B = 75493434748690 (mod 79164837199872), clock 43, endpoint 807994175354 + 847288609443 z. -/
def route676 : Chain :=
  ⟨⟨75493434748690, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75493434748690 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 7999620 (mod 8388608): B = 75493887733522 (mod 79164837199872), clock 43, endpoint 269333007860 + 282429536481 z. -/
def route677 : Chain :=
  ⟨⟨75493887733522, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75493887733522 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 7999875 (mod 8388608): B = 75496294215442 (mod 79164837199872), clock 43, endpoint 269341593257 + 282429536481 z. -/
def route678 : Chain :=
  ⟨⟨75496294215442, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75496294215442 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 7999949 (mod 8388608): B = 75496992567058 (mod 79164837199872), clock 43, endpoint 89781361571 + 94143178827 z. -/
def route679 : Chain :=
  ⟨⟨75496992567058, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75496992567058 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 8000374 (mod 8388608): B = 75501003370258 (mod 79164837199872), clock 43, endpoint 269358393701 + 282429536481 z. -/
def route680 : Chain :=
  ⟨⟨75501003370258, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75501003370258 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 8000487 (mod 8388608): B = 75502069772050 (mod 79164837199872), clock 43, endpoint 29929133135 + 31381059609 z. -/
def route681 : Chain :=
  ⟨⟨75502069772050, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75502069772050 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 8000489 (mod 8388608): B = 75502088646418 (mod 79164837199872), clock 43, endpoint 3325460069 + 3486784401 z. -/
def route682 : Chain :=
  ⟨⟨75502088646418, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75502088646418 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 8000635 (mod 8388608): B = 75503466475282 (mod 79164837199872), clock 43, endpoint 808101543323 + 847288609443 z. -/
def route683 : Chain :=
  ⟨⟨75503466475282, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75503466475282 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 8000665 (mod 8388608): B = 75503749590802 (mod 79164837199872), clock 43, endpoint 29929799018 + 31381059609 z. -/
def route684 : Chain :=
  ⟨⟨75503749590802, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75503749590802 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 8001195 (mod 8388608): B = 75508751298322 (mod 79164837199872), clock 43, endpoint 89795345105 + 94143178827 z. -/
def route685 : Chain :=
  ⟨⟨75508751298322, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75508751298322 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 8001810 (mod 8388608): B = 75514555166482 (mod 79164837199872), clock 43, endpoint 9978027455 + 10460353203 z. -/
def route686 : Chain :=
  ⟨⟨75514555166482, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75514555166482 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 8001865 (mod 8388608): B = 75515074211602 (mod 79164837199872), clock 43, endpoint 808225779071 + 847288609443 z. -/
def route687 : Chain :=
  ⟨⟨75515074211602, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75515074211602 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 8002544 (mod 8388608): B = 75521482059538 (mod 79164837199872), clock 43, endpoint 269431453748 + 282429536481 z. -/
def route688 : Chain :=
  ⟨⟨75521482059538, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75521482059538 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 8003310 (mod 8388608): B = 75528710942482 (mod 79164837199872), clock 43, endpoint 269457243608 + 282429536481 z. -/
def route689 : Chain :=
  ⟨⟨75528710942482, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75528710942482 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 8003423 (mod 8388608): B = 75529777344274 (mod 79164837199872), clock 43, endpoint 89820349373 + 94143178827 z. -/
def route690 : Chain :=
  ⟨⟨75529777344274, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75529777344274 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 8003737 (mod 8388608): B = 75532740620050 (mod 79164837199872), clock 43, endpoint 89823873314 + 94143178827 z. -/
def route691 : Chain :=
  ⟨⟨75532740620050, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75532740620050 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 8004459 (mod 8388608): B = 75539554266898 (mod 79164837199872), clock 43, endpoint 269495928398 + 282429536481 z. -/
def route692 : Chain :=
  ⟨⟨75539554266898, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75539554266898 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 8005319 (mod 8388608): B = 75547670245138 (mod 79164837199872), clock 43, endpoint 269524883072 + 282429536481 z. -/
def route693 : Chain :=
  ⟨⟨75547670245138, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75547670245138 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 8005462 (mod 8388608): B = 75549019762450 (mod 79164837199872), clock 43, endpoint 808589092880 + 847288609443 z. -/
def route694 : Chain :=
  ⟨⟨75549019762450, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75549019762450 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 8005546 (mod 8388608): B = 75549812485906 (mod 79164837199872), clock 43, endpoint 89844175253 + 94143178827 z. -/
def route695 : Chain :=
  ⟨⟨75549812485906, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75549812485906 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 8006430 (mod 8388608): B = 75558154956562 (mod 79164837199872), clock 43, endpoint 808686865403 + 847288609443 z. -/
def route696 : Chain :=
  ⟨⟨75558154956562, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75558154956562 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 8007357 (mod 8388608): B = 75566903226130 (mod 79164837199872), clock 43, endpoint 89864499638 + 94143178827 z. -/
def route697 : Chain :=
  ⟨⟨75566903226130, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75566903226130 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 8007696 (mod 8388608): B = 75570102431506 (mod 79164837199872), clock 43, endpoint 269604912440 + 282429536481 z. -/
def route698 : Chain :=
  ⟨⟨75570102431506, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75570102431506 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 8007878 (mod 8388608): B = 75571819998994 (mod 79164837199872), clock 43, endpoint 89870346686 + 94143178827 z. -/
def route699 : Chain :=
  ⟨⟨75571819998994, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75571819998994 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 8008045 (mod 8388608): B = 75573396008722 (mod 79164837199872), clock 43, endpoint 9985802321 + 10460353203 z. -/
def route700 : Chain :=
  ⟨⟨75573396008722, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75573396008722 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 8008435 (mod 8388608): B = 75577076510482 (mod 79164837199872), clock 43, endpoint 89876597753 + 94143178827 z. -/
def route701 : Chain :=
  ⟨⟨75577076510482, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75577076510482 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 8008801 (mod 8388608): B = 75580530519826 (mod 79164837199872), clock 43, endpoint 269642115830 + 282429536481 z. -/
def route702 : Chain :=
  ⟨⟨75580530519826, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75580530519826 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 8009148 (mod 8388608): B = 75583805222674 (mod 79164837199872), clock 43, endpoint 269653798703 + 282429536481 z. -/
def route703 : Chain :=
  ⟨⟨75583805222674, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75583805222674 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 8009268 (mod 8388608): B = 75584937684754 (mod 79164837199872), clock 43, endpoint 808973516666 + 847288609443 z. -/
def route704 : Chain :=
  ⟨⟨75584937684754, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75584937684754 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 8009434 (mod 8388608): B = 75586504257298 (mod 79164837199872), clock 43, endpoint 29962603091 + 31381059609 z. -/
def route705 : Chain :=
  ⟨⟨75586504257298, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75586504257298 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 8009500 (mod 8388608): B = 75587127111442 (mod 79164837199872), clock 43, endpoint 808996949750 + 847288609443 z. -/
def route706 : Chain :=
  ⟨⟨75587127111442, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75587127111442 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 8009719 (mod 8388608): B = 75589193854738 (mod 79164837199872), clock 43, endpoint 269673023258 + 282429536481 z. -/
def route707 : Chain :=
  ⟨⟨75589193854738, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75589193854738 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 8010034 (mod 8388608): B = 75592166567698 (mod 79164837199872), clock 43, endpoint 809050886246 + 847288609443 z. -/
def route708 : Chain :=
  ⟨⟨75592166567698, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75592166567698 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 8010262 (mod 8388608): B = 75594318245650 (mod 79164837199872), clock 43, endpoint 269691305105 + 282429536481 z. -/
def route709 : Chain :=
  ⟨⟨75594318245650, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75594318245650 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 8011218 (mod 8388608): B = 75603340193554 (mod 79164837199872), clock 43, endpoint 809170475780 + 847288609443 z. -/
def route710 : Chain :=
  ⟨⟨75603340193554, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75603340193554 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 8011545 (mod 8388608): B = 75606426152722 (mod 79164837199872), clock 43, endpoint 89911500479 + 94143178827 z. -/
def route711 : Chain :=
  ⟨⟨75606426152722, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75606426152722 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 8011737 (mod 8388608): B = 75608238092050 (mod 79164837199872), clock 43, endpoint 3330135380 + 3486784401 z. -/
def route712 : Chain :=
  ⟨⟨75608238092050, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75608238092050 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 8012187 (mod 8388608): B = 75612484824850 (mod 79164837199872), clock 43, endpoint 269756116436 + 282429536481 z. -/
def route713 : Chain :=
  ⟨⟨75612484824850, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75612484824850 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 8014040 (mod 8388608): B = 75629971926802 (mod 79164837199872), clock 43, endpoint 89939501219 + 94143178827 z. -/
def route714 : Chain :=
  ⟨⟨75629971926802, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75629971926802 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 8014160 (mod 8388608): B = 75631104388882 (mod 79164837199872), clock 43, endpoint 269822543843 + 282429536481 z. -/
def route715 : Chain :=
  ⟨⟨75631104388882, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75631104388882 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 8014652 (mod 8388608): B = 75635747483410 (mod 79164837199872), clock 43, endpoint 809517325826 + 847288609443 z. -/
def route716 : Chain :=
  ⟨⟨75635747483410, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75635747483410 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 8014910 (mod 8388608): B = 75638182276882 (mod 79164837199872), clock 43, endpoint 89949265004 + 94143178827 z. -/
def route717 : Chain :=
  ⟨⟨75638182276882, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75638182276882 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 8015007 (mod 8388608): B = 75639097683730 (mod 79164837199872), clock 43, endpoint 29983451204 + 31381059609 z. -/
def route718 : Chain :=
  ⟨⟨75639097683730, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75639097683730 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 8015111 (mod 8388608): B = 75640079150866 (mod 79164837199872), clock 43, endpoint 9994613420 + 10460353203 z. -/
def route719 : Chain :=
  ⟨⟨75640079150866, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75640079150866 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 8015172 (mod 8388608): B = 75640654819090 (mod 79164837199872), clock 43, endpoint 2428709544767 + 2541865828329 z. -/
def route720 : Chain :=
  ⟨⟨75640654819090, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75640654819090 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 8015588 (mod 8388608): B = 75644580687634 (mod 79164837199872), clock 43, endpoint 809611866200 + 847288609443 z. -/
def route721 : Chain :=
  ⟨⟨75644580687634, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75644580687634 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 8015592 (mod 8388608): B = 75644618436370 (mod 79164837199872), clock 43, endpoint 809612270219 + 847288609443 z. -/
def route722 : Chain :=
  ⟨⟨75644618436370, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75644618436370 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 8015921 (mod 8388608): B = 75647723269906 (mod 79164837199872), clock 43, endpoint 89960611196 + 94143178827 z. -/
def route723 : Chain :=
  ⟨⟨75647723269906, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75647723269906 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 8016720 (mod 8388608): B = 75655263579922 (mod 79164837199872), clock 43, endpoint 89969578166 + 94143178827 z. -/
def route724 : Chain :=
  ⟨⟨75655263579922, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75655263579922 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 8016795 (mod 8388608): B = 75655971368722 (mod 79164837199872), clock 43, endpoint 809733778841 + 847288609443 z. -/
def route725 : Chain :=
  ⟨⟨75655971368722, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75655971368722 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 8016912 (mod 8388608): B = 75657075519250 (mod 79164837199872), clock 43, endpoint 809745596387 + 847288609443 z. -/
def route726 : Chain :=
  ⟨⟨75657075519250, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75657075519250 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 8017127 (mod 8388608): B = 75659104513810 (mod 79164837199872), clock 43, endpoint 29991381941 + 31381059609 z. -/
def route727 : Chain :=
  ⟨⟨75659104513810, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75659104513810 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 8017240 (mod 8388608): B = 75660170915602 (mod 79164837199872), clock 43, endpoint 809778725921 + 847288609443 z. -/
def route728 : Chain :=
  ⟨⟨75660170915602, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75660170915602 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 8017607 (mod 8388608): B = 75663634362130 (mod 79164837199872), clock 43, endpoint 269938598213 + 282429536481 z. -/
def route729 : Chain :=
  ⟨⟨75663634362130, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75663634362130 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 8017643 (mod 8388608): B = 75663974100754 (mod 79164837199872), clock 43, endpoint 269939810270 + 282429536481 z. -/
def route730 : Chain :=
  ⟨⟨75663974100754, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75663974100754 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 8017646 (mod 8388608): B = 75664002412306 (mod 79164837199872), clock 43, endpoint 809819733818 + 847288609443 z. -/
def route731 : Chain :=
  ⟨⟨75664002412306, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75664002412306 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 8017693 (mod 8388608): B = 75664445959954 (mod 79164837199872), clock 43, endpoint 809824481039 + 847288609443 z. -/
def route732 : Chain :=
  ⟨⟨75664445959954, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75664445959954 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 8017812 (mod 8388608): B = 75665568984850 (mod 79164837199872), clock 43, endpoint 809836500593 + 847288609443 z. -/
def route733 : Chain :=
  ⟨⟨75665568984850, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75665568984850 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 8018722 (mod 8388608): B = 75674156822290 (mod 79164837199872), clock 43, endpoint 269976138284 + 282429536481 z. -/
def route734 : Chain :=
  ⟨⟨75674156822290, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75674156822290 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 8019183 (mod 8388608): B = 75678507364114 (mod 79164837199872), clock 43, endpoint 29999073260 + 31381059609 z. -/
def route735 : Chain :=
  ⟨⟨75678507364114, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75678507364114 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 8019314 (mod 8388608): B = 75679743635218 (mod 79164837199872), clock 43, endpoint 269996069873 + 282429536481 z. -/
def route736 : Chain :=
  ⟨⟨75679743635218, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75679743635218 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 8019923 (mod 8388608): B = 75685490880274 (mod 79164837199872), clock 43, endpoint 90005524607 + 94143178827 z. -/
def route737 : Chain :=
  ⟨⟨75685490880274, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75685490880274 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 8019990 (mod 8388608): B = 75686123171602 (mod 79164837199872), clock 43, endpoint 810056488772 + 847288609443 z. -/
def route738 : Chain :=
  ⟨⟨75686123171602, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75686123171602 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 8020078 (mod 8388608): B = 75686953643794 (mod 79164837199872), clock 43, endpoint 270021792395 + 282429536481 z. -/
def route739 : Chain :=
  ⟨⟨75686953643794, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75686953643794 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 8020253 (mod 8388608): B = 75688605150994 (mod 79164837199872), clock 43, endpoint 270027684335 + 282429536481 z. -/
def route740 : Chain :=
  ⟨⟨75688605150994, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75688605150994 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 8021071 (mod 8388608): B = 75696324767506 (mod 79164837199872), clock 43, endpoint 810165674828 + 847288609443 z. -/
def route741 : Chain :=
  ⟨⟨75696324767506, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75696324767506 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 8022068 (mod 8388608): B = 75705733639954 (mod 79164837199872), clock 43, endpoint 810266376482 + 847288609443 z. -/
def route742 : Chain :=
  ⟨⟨75705733639954, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75705733639954 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 8022116 (mod 8388608): B = 75706186624786 (mod 79164837199872), clock 43, endpoint 90030136079 + 94143178827 z. -/
def route743 : Chain :=
  ⟨⟨75706186624786, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75706186624786 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 8022255 (mod 8388608): B = 75707498393362 (mod 79164837199872), clock 43, endpoint 810285264362 + 847288609443 z. -/
def route744 : Chain :=
  ⟨⟨75707498393362, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75707498393362 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 8022340 (mod 8388608): B = 75708300554002 (mod 79164837199872), clock 43, endpoint 270097949918 + 282429536481 z. -/
def route745 : Chain :=
  ⟨⟨75708300554002, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75708300554002 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 8022493 (mod 8388608): B = 75709744443154 (mod 79164837199872), clock 43, endpoint 30011455685 + 31381059609 z. -/
def route746 : Chain :=
  ⟨⟨75709744443154, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75709744443154 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 8022932 (mod 8388608): B = 75713887366930 (mod 79164837199872), clock 43, endpoint 270117881507 + 282429536481 z. -/
def route747 : Chain :=
  ⟨⟨75713887366930, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75713887366930 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 8023054 (mod 8388608): B = 75715038703378 (mod 79164837199872), clock 43, endpoint 810365967092 + 847288609443 z. -/
def route748 : Chain :=
  ⟨⟨75715038703378, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75715038703378 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 8023277 (mod 8388608): B = 75717143195410 (mod 79164837199872), clock 43, endpoint 90043165682 + 94143178827 z. -/
def route749 : Chain :=
  ⟨⟨75717143195410, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75717143195410 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 8023370 (mod 8388608): B = 75718020853522 (mod 79164837199872), clock 43, endpoint 90044209397 + 94143178827 z. -/
def route750 : Chain :=
  ⟨⟨75718020853522, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75718020853522 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 8023649 (mod 8388608): B = 75720653827858 (mod 79164837199872), clock 43, endpoint 90047340542 + 94143178827 z. -/
def route751 : Chain :=
  ⟨⟨75720653827858, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75720653827858 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 8023787 (mod 8388608): B = 75721956159250 (mod 79164837199872), clock 43, endpoint 90048889280 + 94143178827 z. -/
def route752 : Chain :=
  ⟨⟨75721956159250, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75721956159250 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 8024116 (mod 8388608): B = 75725060992786 (mod 79164837199872), clock 43, endpoint 270157744685 + 282429536481 z. -/
def route753 : Chain :=
  ⟨⟨75725060992786, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75725060992786 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 8024196 (mod 8388608): B = 75725815967506 (mod 79164837199872), clock 43, endpoint 2431443943280 + 2541865828329 z. -/
def route754 : Chain :=
  ⟨⟨75725815967506, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75725815967506 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 8024269 (mod 8388608): B = 75726504881938 (mod 79164837199872), clock 43, endpoint 30018099548 + 31381059609 z. -/
def route755 : Chain :=
  ⟨⟨75726504881938, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75726504881938 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 8024381 (mod 8388608): B = 75727561846546 (mod 79164837199872), clock 43, endpoint 90055555589 + 94143178827 z. -/
def route756 : Chain :=
  ⟨⟨75727561846546, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75727561846546 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 8024441 (mod 8388608): B = 75728128077586 (mod 79164837199872), clock 43, endpoint 30018742985 + 31381059609 z. -/
def route757 : Chain :=
  ⟨⟨75728128077586, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75728128077586 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 8024510 (mod 8388608): B = 75728779243282 (mod 79164837199872), clock 43, endpoint 270171009965 + 282429536481 z. -/
def route758 : Chain :=
  ⟨⟨75728779243282, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75728779243282 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 8024795 (mod 8388608): B = 75731468840722 (mod 79164837199872), clock 43, endpoint 810541816229 + 847288609443 z. -/
def route759 : Chain :=
  ⟨⟨75731468840722, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75731468840722 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 8025099 (mod 8388608): B = 75734337744658 (mod 79164837199872), clock 43, endpoint 10007068169 + 10460353203 z. -/
def route760 : Chain :=
  ⟨⟨75734337744658, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75734337744658 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 8025552 (mod 8388608): B = 75738612789010 (mod 79164837199872), clock 43, endpoint 810618276764 + 847288609443 z. -/
def route761 : Chain :=
  ⟨⟨75738612789010, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75738612789010 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 8026045 (mod 8388608): B = 75743265320722 (mod 79164837199872), clock 43, endpoint 30024743411 + 31381059609 z. -/
def route762 : Chain :=
  ⟨⟨75743265320722, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75743265320722 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 8026866 (mod 8388608): B = 75751013248786 (mod 79164837199872), clock 43, endpoint 270250332302 + 282429536481 z. -/
def route763 : Chain :=
  ⟨⟨75751013248786, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75751013248786 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 8027196 (mod 8388608): B = 75754127519506 (mod 79164837199872), clock 43, endpoint 810784328447 + 847288609443 z. -/
def route764 : Chain :=
  ⟨⟨75754127519506, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75754127519506 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 8028398 (mod 8388608): B = 75765471014674 (mod 79164837199872), clock 43, endpoint 270301912022 + 282429536481 z. -/
def route765 : Chain :=
  ⟨⟨75765471014674, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75765471014674 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 8028490 (mod 8388608): B = 75766339235602 (mod 79164837199872), clock 43, endpoint 90101669834 + 94143178827 z. -/
def route766 : Chain :=
  ⟨⟨75766339235602, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75766339235602 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 8028502 (mod 8388608): B = 75766452481810 (mod 79164837199872), clock 43, endpoint 270305413517 + 282429536481 z. -/
def route767 : Chain :=
  ⟨⟨75766452481810, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75766452481810 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 8028542 (mod 8388608): B = 75766829969170 (mod 79164837199872), clock 43, endpoint 810920280737 + 847288609443 z. -/
def route768 : Chain :=
  ⟨⟨75766829969170, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75766829969170 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 8028614 (mod 8388608): B = 75767509446418 (mod 79164837199872), clock 43, endpoint 30034353818 + 31381059609 z. -/
def route769 : Chain :=
  ⟨⟨75767509446418, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75767509446418 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 8028730 (mod 8388608): B = 75768604159762 (mod 79164837199872), clock 43, endpoint 90104363291 + 94143178827 z. -/
def route770 : Chain :=
  ⟨⟨75768604159762, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75768604159762 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 8028739 (mod 8388608): B = 75768689094418 (mod 79164837199872), clock 43, endpoint 810940178657 + 847288609443 z. -/
def route771 : Chain :=
  ⟨⟨75768689094418, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75768689094418 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 8028931 (mod 8388608): B = 75770501033746 (mod 79164837199872), clock 43, endpoint 270319857185 + 282429536481 z. -/
def route772 : Chain :=
  ⟨⟨75770501033746, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75770501033746 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 8028944 (mod 8388608): B = 75770623717138 (mod 79164837199872), clock 43, endpoint 810960884615 + 847288609443 z. -/
def route773 : Chain :=
  ⟨⟨75770623717138, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75770623717138 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 8029171 (mod 8388608): B = 75772765957906 (mod 79164837199872), clock 43, endpoint 30036437507 + 31381059609 z. -/
def route774 : Chain :=
  ⟨⟨75772765957906, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75772765957906 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 8029424 (mod 8388608): B = 75775153565458 (mod 79164837199872), clock 43, endpoint 811009366859 + 847288609443 z. -/
def route775 : Chain :=
  ⟨⟨75775153565458, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75775153565458 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 8029808 (mod 8388608): B = 75778777444114 (mod 79164837199872), clock 43, endpoint 811048152656 + 847288609443 z. -/
def route776 : Chain :=
  ⟨⟨75778777444114, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75778777444114 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 8029822 (mod 8388608): B = 75778909564690 (mod 79164837199872), clock 43, endpoint 811049566718 + 847288609443 z. -/
def route777 : Chain :=
  ⟨⟨75778909564690, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75778909564690 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 8029874 (mod 8388608): B = 75779400298258 (mod 79164837199872), clock 43, endpoint 30039067370 + 31381059609 z. -/
def route778 : Chain :=
  ⟨⟨75779400298258, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75779400298258 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 8030817 (mod 8388608): B = 75788299562770 (mod 79164837199872), clock 43, endpoint 811150066370 + 847288609443 z. -/
def route779 : Chain :=
  ⟨⟨75788299562770, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75788299562770 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 8030958 (mod 8388608): B = 75789630205714 (mod 79164837199872), clock 43, endpoint 90129367559 + 94143178827 z. -/
def route780 : Chain :=
  ⟨⟨75789630205714, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75789630205714 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 8031019 (mod 8388608): B = 75790205873938 (mod 79164837199872), clock 43, endpoint 10014450239 + 10460353203 z. -/
def route781 : Chain :=
  ⟨⟨75790205873938, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75790205873938 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 8031108 (mod 8388608): B = 75791045783314 (mod 79164837199872), clock 43, endpoint 2433538376183 + 2541865828329 z. -/
def route782 : Chain :=
  ⟨⟨75791045783314, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75791045783314 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 8031335 (mod 8388608): B = 75793188024082 (mod 79164837199872), clock 43, endpoint 30044532845 + 31381059609 z. -/
def route783 : Chain :=
  ⟨⟨75793188024082, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75793188024082 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 8031403 (mod 8388608): B = 75793829752594 (mod 79164837199872), clock 43, endpoint 270403085036 + 282429536481 z. -/
def route784 : Chain :=
  ⟨⟨75793829752594, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75793829752594 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 8031482 (mod 8388608): B = 75794575290130 (mod 79164837199872), clock 43, endpoint 90135248276 + 94143178827 z. -/
def route785 : Chain :=
  ⟨⟨75794575290130, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75794575290130 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 8031518 (mod 8388608): B = 75794915028754 (mod 79164837199872), clock 43, endpoint 2433662611931 + 2541865828329 z. -/
def route786 : Chain :=
  ⟨⟨75794915028754, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75794915028754 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 8031689 (mod 8388608): B = 75796528787218 (mod 79164837199872), clock 43, endpoint 811238142449 + 847288609443 z. -/
def route787 : Chain :=
  ⟨⟨75796528787218, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75796528787218 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 8032332 (mod 8388608): B = 75802596896530 (mod 79164837199872), clock 43, endpoint 270434362817 + 282429536481 z. -/
def route788 : Chain :=
  ⟨⟨75802596896530, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75802596896530 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 8032366 (mod 8388608): B = 75802917760786 (mod 79164837199872), clock 43, endpoint 270435507536 + 282429536481 z. -/
def route789 : Chain :=
  ⟨⟨75802917760786, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75802917760786 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 8032491 (mod 8388608): B = 75804097408786 (mod 79164837199872), clock 43, endpoint 90146572022 + 94143178827 z. -/
def route790 : Chain :=
  ⟨⟨75804097408786, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75804097408786 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 8032513 (mod 8388608): B = 75804305026834 (mod 79164837199872), clock 43, endpoint 30048939641 + 31381059609 z. -/
def route791 : Chain :=
  ⟨⟨75804305026834, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75804305026834 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 8032519 (mod 8388608): B = 75804361649938 (mod 79164837199872), clock 43, endpoint 30048962087 + 31381059609 z. -/
def route792 : Chain :=
  ⟨⟨75804361649938, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75804361649938 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 8032526 (mod 8388608): B = 75804427710226 (mod 79164837199872), clock 43, endpoint 90146964818 + 94143178827 z. -/
def route793 : Chain :=
  ⟨⟨75804427710226, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75804427710226 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 8032580 (mod 8388608): B = 75804937318162 (mod 79164837199872), clock 43, endpoint 811328137607 + 847288609443 z. -/
def route794 : Chain :=
  ⟨⟨75804937318162, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75804937318162 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 8032699 (mod 8388608): B = 75806060343058 (mod 79164837199872), clock 43, endpoint 90148906352 + 94143178827 z. -/
def route795 : Chain :=
  ⟨⟨75806060343058, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75806060343058 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 8033761 (mod 8388608): B = 75816082632466 (mod 79164837199872), clock 43, endpoint 270482474711 + 282429536481 z. -/
def route796 : Chain :=
  ⟨⟨75816082632466, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75816082632466 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 8033875 (mod 8388608): B = 75817158471442 (mod 79164837199872), clock 43, endpoint 30054034766 + 31381059609 z. -/
def route797 : Chain :=
  ⟨⟨75817158471442, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75817158471442 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 8034300 (mod 8388608): B = 75821169274642 (mod 79164837199872), clock 43, endpoint 90166873961 + 94143178827 z. -/
def route798 : Chain :=
  ⟨⟨75821169274642, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75821169274642 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 8034302 (mod 8388608): B = 75821188149010 (mod 79164837199872), clock 43, endpoint 90166896407 + 94143178827 z. -/
def route799 : Chain :=
  ⟨⟨75821188149010, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75821188149010 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 8034407 (mod 8388608): B = 75822179053330 (mod 79164837199872), clock 43, endpoint 90168074795 + 94143178827 z. -/
def route800 : Chain :=
  ⟨⟨75822179053330, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75822179053330 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 8034646 (mod 8388608): B = 75824434540306 (mod 79164837199872), clock 43, endpoint 811536813263 + 847288609443 z. -/
def route801 : Chain :=
  ⟨⟨75824434540306, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75824434540306 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 8035361 (mod 8388608): B = 75831182126866 (mod 79164837199872), clock 43, endpoint 811609031603 + 847288609443 z. -/
def route802 : Chain :=
  ⟨⟨75831182126866, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75831182126866 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 8035402 (mod 8388608): B = 75831569051410 (mod 79164837199872), clock 43, endpoint 10019915714 + 10460353203 z. -/
def route803 : Chain :=
  ⟨⟨75831569051410, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75831569051410 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 8035499 (mod 8388608): B = 75832484458258 (mod 79164837199872), clock 43, endpoint 2434868910749 + 2541865828329 z. -/
def route804 : Chain :=
  ⟨⟨75832484458258, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75832484458258 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 8035516 (mod 8388608): B = 75832644890386 (mod 79164837199872), clock 43, endpoint 2434874061980 + 2541865828329 z. -/
def route805 : Chain :=
  ⟨⟨75832644890386, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75832644890386 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 8035545 (mod 8388608): B = 75832918568722 (mod 79164837199872), clock 43, endpoint 10020094031 + 10460353203 z. -/
def route806 : Chain :=
  ⟨⟨75832918568722, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75832918568722 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 8035727 (mod 8388608): B = 75834636136210 (mod 79164837199872), clock 43, endpoint 30060962939 + 31381059609 z. -/
def route807 : Chain :=
  ⟨⟨75834636136210, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75834636136210 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 8035963 (mod 8388608): B = 75836863311634 (mod 79164837199872), clock 43, endpoint 270556612139 + 282429536481 z. -/
def route808 : Chain :=
  ⟨⟨75836863311634, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75836863311634 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 8035972 (mod 8388608): B = 75836948246290 (mod 79164837199872), clock 43, endpoint 811670745458 + 847288609443 z. -/
def route809 : Chain :=
  ⟨⟨75836948246290, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75836948246290 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 8036694 (mod 8388608): B = 75843761893138 (mod 79164837199872), clock 43, endpoint 270581223611 + 282429536481 z. -/
def route810 : Chain :=
  ⟨⟨75843761893138, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75843761893138 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 8037216 (mod 8388608): B = 75848688103186 (mod 79164837199872), clock 43, endpoint 10022177720 + 10460353203 z. -/
def route811 : Chain :=
  ⟨⟨75848688103186, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75848688103186 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 8037379 (mod 8388608): B = 75850226364178 (mod 79164837199872), clock 43, endpoint 270604286345 + 282429536481 z. -/
def route812 : Chain :=
  ⟨⟨75850226364178, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75850226364178 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 8037677 (mod 8388608): B = 75853038645010 (mod 79164837199872), clock 43, endpoint 90204773159 + 94143178827 z. -/
def route813 : Chain :=
  ⟨⟨75853038645010, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75853038645010 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 8037808 (mod 8388608): B = 75854274916114 (mod 79164837199872), clock 43, endpoint 270618730013 + 282429536481 z. -/
def route814 : Chain :=
  ⟨⟨75854274916114, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75854274916114 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 8037920 (mod 8388608): B = 75855331880722 (mod 79164837199872), clock 43, endpoint 90207500285 + 94143178827 z. -/
def route815 : Chain :=
  ⟨⟨75855331880722, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75855331880722 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 8037962 (mod 8388608): B = 75855728242450 (mod 79164837199872), clock 43, endpoint 90207971642 + 94143178827 z. -/
def route816 : Chain :=
  ⟨⟨75855728242450, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75855728242450 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 8037982 (mod 8388608): B = 75855916986130 (mod 79164837199872), clock 43, endpoint 270624588284 + 282429536481 z. -/
def route817 : Chain :=
  ⟨⟨75855916986130, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75855916986130 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 8038131 (mod 8388608): B = 75857323126546 (mod 79164837199872), clock 43, endpoint 90209868284 + 94143178827 z. -/
def route818 : Chain :=
  ⟨⟨75857323126546, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75857323126546 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 8038528 (mod 8388608): B = 75861069688594 (mod 79164837199872), clock 43, endpoint 270642971135 + 282429536481 z. -/
def route819 : Chain :=
  ⟨⟨75861069688594, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75861069688594 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 8038710 (mod 8388608): B = 75862787256082 (mod 79164837199872), clock 43, endpoint 30072122084 + 31381059609 z. -/
def route820 : Chain :=
  ⟨⟨75862787256082, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75862787256082 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 8039197 (mod 8388608): B = 75867383164690 (mod 79164837199872), clock 43, endpoint 30073943909 + 31381059609 z. -/
def route821 : Chain :=
  ⟨⟨75867383164690, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75867383164690 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 8039210 (mod 8388608): B = 75867505848082 (mod 79164837199872), clock 43, endpoint 90221977622 + 94143178827 z. -/
def route822 : Chain :=
  ⟨⟨75867505848082, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75867505848082 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 8039424 (mod 8388608): B = 75869525405458 (mod 79164837199872), clock 43, endpoint 2436058240769 + 2541865828329 z. -/
def route823 : Chain :=
  ⟨⟨75869525405458, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75869525405458 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 8039697 (mod 8388608): B = 75872101756690 (mod 79164837199872), clock 43, endpoint 90227443097 + 94143178827 z. -/
def route824 : Chain :=
  ⟨⟨75872101756690, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75872101756690 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 8041055 (mod 8388608): B = 75884917452562 (mod 79164837199872), clock 43, endpoint 30080894528 + 31381059609 z. -/
def route825 : Chain :=
  ⟨⟨75884917452562, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75884917452562 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 8041063 (mod 8388608): B = 75884992950034 (mod 79164837199872), clock 43, endpoint 10026974819 + 10460353203 z. -/
def route826 : Chain :=
  ⟨⟨75884992950034, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75884992950034 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 8041313 (mod 8388608): B = 75887352246034 (mod 79164837199872), clock 43, endpoint 270736737140 + 282429536481 z. -/
def route827 : Chain :=
  ⟨⟨75887352246034, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75887352246034 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 8041394 (mod 8388608): B = 75888116657938 (mod 79164837199872), clock 43, endpoint 270739464266 + 282429536481 z. -/
def route828 : Chain :=
  ⟨⟨75888116657938, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75888116657938 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 8041801 (mod 8388608): B = 75891957591826 (mod 79164837199872), clock 43, endpoint 270753167234 + 282429536481 z. -/
def route829 : Chain :=
  ⟨⟨75891957591826, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75891957591826 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 8042539 (mod 8388608): B = 75898922233618 (mod 79164837199872), clock 43, endpoint 30086446043 + 31381059609 z. -/
def route830 : Chain :=
  ⟨⟨75898922233618, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75898922233618 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 8042603 (mod 8388608): B = 75899526213394 (mod 79164837199872), clock 43, endpoint 270780169151 + 282429536481 z. -/
def route831 : Chain :=
  ⟨⟨75899526213394, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75899526213394 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 8042647 (mod 8388608): B = 75899941449490 (mod 79164837199872), clock 43, endpoint 270781650551 + 282429536481 z. -/
def route832 : Chain :=
  ⟨⟨75899941449490, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75899941449490 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 8042724 (mod 8388608): B = 75900668112658 (mod 79164837199872), clock 43, endpoint 90261414335 + 94143178827 z. -/
def route833 : Chain :=
  ⟨⟨75900668112658, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75900668112658 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 8042793 (mod 8388608): B = 75901319278354 (mod 79164837199872), clock 43, endpoint 30087396236 + 31381059609 z. -/
def route834 : Chain :=
  ⟨⟨75901319278354, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75901319278354 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 8043281 (mod 8388608): B = 75905924624146 (mod 79164837199872), clock 43, endpoint 90267665402 + 94143178827 z. -/
def route835 : Chain :=
  ⟨⟨75905924624146, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75905924624146 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 8043309 (mod 8388608): B = 75906188865298 (mod 79164837199872), clock 43, endpoint 30089326547 + 31381059609 z. -/
def route836 : Chain :=
  ⟨⟨75906188865298, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75906188865298 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 8043690 (mod 8388608): B = 75909784432402 (mod 79164837199872), clock 43, endpoint 10030250612 + 10460353203 z. -/
def route837 : Chain :=
  ⟨⟨75909784432402, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75909784432402 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 8043825 (mod 8388608): B = 75911058452242 (mod 79164837199872), clock 43, endpoint 270821311724 + 282429536481 z. -/
def route838 : Chain :=
  ⟨⟨75911058452242, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75911058452242 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 8044493 (mod 8388608): B = 75917362491154 (mod 79164837199872), clock 43, endpoint 30093755789 + 31381059609 z. -/
def route839 : Chain :=
  ⟨⟨75917362491154, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75917362491154 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 8044516 (mod 8388608): B = 75917579546386 (mod 79164837199872), clock 43, endpoint 270844576463 + 282429536481 z. -/
def route840 : Chain :=
  ⟨⟨75917579546386, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75917579546386 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 8044560 (mod 8388608): B = 75917994782482 (mod 79164837199872), clock 43, endpoint 812538173591 + 847288609443 z. -/
def route841 : Chain :=
  ⟨⟨75917994782482, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75917994782482 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 8045396 (mod 8388608): B = 75925884268306 (mod 79164837199872), clock 43, endpoint 2437867840493 + 2541865828329 z. -/
def route842 : Chain :=
  ⟨⟨75925884268306, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75925884268306 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 8045699 (mod 8388608): B = 75928743735058 (mod 79164837199872), clock 43, endpoint 270884405972 + 282429536481 z. -/
def route843 : Chain :=
  ⟨⟨75928743735058, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75928743735058 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 8045769 (mod 8388608): B = 75929404337938 (mod 79164837199872), clock 43, endpoint 270886762748 + 282429536481 z. -/
def route844 : Chain :=
  ⟨⟨75929404337938, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75929404337938 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 8045888 (mod 8388608): B = 75930527362834 (mod 79164837199872), clock 43, endpoint 270890769266 + 282429536481 z. -/
def route845 : Chain :=
  ⟨⟨75930527362834, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75930527362834 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 8046091 (mod 8388608): B = 75932443111186 (mod 79164837199872), clock 43, endpoint 30099733769 + 31381059609 z. -/
def route846 : Chain :=
  ⟨⟨75932443111186, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75932443111186 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 8046396 (mod 8388608): B = 75935321452306 (mod 79164837199872), clock 43, endpoint 812723618171 + 847288609443 z. -/
def route847 : Chain :=
  ⟨⟨75935321452306, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75935321452306 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 8046476 (mod 8388608): B = 75936076427026 (mod 79164837199872), clock 43, endpoint 270910566182 + 282429536481 z. -/
def route848 : Chain :=
  ⟨⟨75936076427026, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75936076427026 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 8046708 (mod 8388608): B = 75938265853714 (mod 79164837199872), clock 43, endpoint 270918377210 + 282429536481 z. -/
def route849 : Chain :=
  ⟨⟨75938265853714, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75938265853714 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 8046766 (mod 8388608): B = 75938813210386 (mod 79164837199872), clock 43, endpoint 90306776657 + 94143178827 z. -/
def route850 : Chain :=
  ⟨⟨75938813210386, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75938813210386 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 8047255 (mod 8388608): B = 75943427993362 (mod 79164837199872), clock 43, endpoint 812810381186 + 847288609443 z. -/
def route851 : Chain :=
  ⟨⟨75943427993362, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75943427993362 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 8047528 (mod 8388608): B = 75946004344594 (mod 79164837199872), clock 43, endpoint 90315328385 + 94143178827 z. -/
def route852 : Chain :=
  ⟨⟨75946004344594, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75946004344594 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 8047711 (mod 8388608): B = 75947731349266 (mod 79164837199872), clock 43, endpoint 90317382149 + 94143178827 z. -/
def route853 : Chain :=
  ⟨⟨75947731349266, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75947731349266 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 8047762 (mod 8388608): B = 75948212645650 (mod 79164837199872), clock 43, endpoint 30105984836 + 31381059609 z. -/
def route854 : Chain :=
  ⟨⟨75948212645650, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75948212645650 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 8048039 (mod 8388608): B = 75950826745618 (mod 79164837199872), clock 43, endpoint 30107021069 + 31381059609 z. -/
def route855 : Chain :=
  ⟨⟨75950826745618, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75950826745618 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 8048225 (mod 8388608): B = 75952582061842 (mod 79164837199872), clock 43, endpoint 90323150636 + 94143178827 z. -/
def route856 : Chain :=
  ⟨⟨75952582061842, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75952582061842 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 8048561 (mod 8388608): B = 75955752955666 (mod 79164837199872), clock 43, endpoint 30108973826 + 31381059609 z. -/
def route857 : Chain :=
  ⟨⟨75955752955666, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75955752955666 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 8048914 (mod 8388608): B = 75959084281618 (mod 79164837199872), clock 43, endpoint 30110294369 + 31381059609 z. -/
def route858 : Chain :=
  ⟨⟨75959084281618, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75959084281618 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 8049341 (mod 8388608): B = 75963113959186 (mod 79164837199872), clock 43, endpoint 90335675216 + 94143178827 z. -/
def route859 : Chain :=
  ⟨⟨75963113959186, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75963113959186 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 8049634 (mod 8388608): B = 75965879054098 (mod 79164837199872), clock 43, endpoint 271016890436 + 282429536481 z. -/
def route860 : Chain :=
  ⟨⟨75965879054098, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75965879054098 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 8050206 (mod 8388608): B = 75971277123346 (mod 79164837199872), clock 43, endpoint 813108445976 + 847288609443 z. -/
def route861 : Chain :=
  ⟨⟨75971277123346, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75971277123346 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 8051443 (mod 8388608): B = 75982950919954 (mod 79164837199872), clock 43, endpoint 271077796253 + 282429536481 z. -/
def route862 : Chain :=
  ⟨⟨75982950919954, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75982950919954 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 8051673 (mod 8388608): B = 75985121472274 (mod 79164837199872), clock 43, endpoint 30120615551 + 31381059609 z. -/
def route863 : Chain :=
  ⟨⟨75985121472274, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75985121472274 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 8051741 (mod 8388608): B = 75985763200786 (mod 79164837199872), clock 43, endpoint 813263488157 + 847288609443 z. -/
def route864 : Chain :=
  ⟨⟨75985763200786, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75985763200786 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 8051860 (mod 8388608): B = 75986886225682 (mod 79164837199872), clock 43, endpoint 271091835902 + 282429536481 z. -/
def route865 : Chain :=
  ⟨⟨75986886225682, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75986886225682 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 8051986 (mod 8388608): B = 75988075310866 (mod 79164837199872), clock 43, endpoint 90365359367 + 94143178827 z. -/
def route866 : Chain :=
  ⟨⟨75988075310866, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75988075310866 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 8052158 (mod 8388608): B = 75989698506514 (mod 79164837199872), clock 43, endpoint 90367289678 + 94143178827 z. -/
def route867 : Chain :=
  ⟨⟨75989698506514, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75989698506514 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 8052347 (mod 8388608): B = 75991482134290 (mod 79164837199872), clock 43, endpoint 2439974090945 + 2541865828329 z. -/
def route868 : Chain :=
  ⟨⟨75991482134290, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75991482134290 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 8053001 (mod 8388608): B = 75997654052626 (mod 79164837199872), clock 43, endpoint 90376750451 + 94143178827 z. -/
def route869 : Chain :=
  ⟨⟨75997654052626, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75997654052626 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 8053308 (mod 8388608): B = 76000551268114 (mod 79164837199872), clock 43, endpoint 813421762472 + 847288609443 z. -/
def route870 : Chain :=
  ⟨⟨76000551268114, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76000551268114 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 8053690 (mod 8388608): B = 76004156272402 (mod 79164837199872), clock 43, endpoint 90384482918 + 94143178827 z. -/
def route871 : Chain :=
  ⟨⟨76004156272402, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76004156272402 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 8053985 (mod 8388608): B = 76006940241682 (mod 79164837199872), clock 43, endpoint 271163380880 + 282429536481 z. -/
def route872 : Chain :=
  ⟨⟨76006940241682, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76006940241682 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 8053993 (mod 8388608): B = 76007015739154 (mod 79164837199872), clock 43, endpoint 10043098157 + 10460353203 z. -/
def route873 : Chain :=
  ⟨⟨76007015739154, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76007015739154 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 8054019 (mod 8388608): B = 76007261105938 (mod 79164837199872), clock 43, endpoint 271164525599 + 282429536481 z. -/
def route874 : Chain :=
  ⟨⟨76007261105938, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76007261105938 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 8054061 (mod 8388608): B = 76007657467666 (mod 79164837199872), clock 43, endpoint 30129548852 + 31381059609 z. -/
def route875 : Chain :=
  ⟨⟨76007657467666, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76007657467666 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 8054089 (mod 8388608): B = 76007921708818 (mod 79164837199872), clock 43, endpoint 271166882375 + 282429536481 z. -/
def route876 : Chain :=
  ⟨⟨76007921708818, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76007921708818 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 8054863 (mod 8388608): B = 76015226089234 (mod 79164837199872), clock 43, endpoint 30132549065 + 31381059609 z. -/
def route877 : Chain :=
  ⟨⟨76015226089234, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76015226089234 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 8055188 (mod 8388608): B = 76018293174034 (mod 79164837199872), clock 43, endpoint 90401294585 + 94143178827 z. -/
def route878 : Chain :=
  ⟨⟨76018293174034, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76018293174034 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 8055396 (mod 8388608): B = 76020256108306 (mod 79164837199872), clock 43, endpoint 90403628915 + 94143178827 z. -/
def route879 : Chain :=
  ⟨⟨76020256108306, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76020256108306 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 8055428 (mod 8388608): B = 76020558098194 (mod 79164837199872), clock 43, endpoint 813635892380 + 847288609443 z. -/
def route880 : Chain :=
  ⟨⟨76020558098194, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76020558098194 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 8055760 (mod 8388608): B = 76023691243282 (mod 79164837199872), clock 43, endpoint 271223141978 + 282429536481 z. -/
def route881 : Chain :=
  ⟨⟨76023691243282, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76023691243282 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 8055802 (mod 8388608): B = 76024087605010 (mod 79164837199872), clock 43, endpoint 30136061783 + 31381059609 z. -/
def route882 : Chain :=
  ⟨⟨76024087605010, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76024087605010 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 8055815 (mod 8388608): B = 76024210288402 (mod 79164837199872), clock 43, endpoint 90408331244 + 94143178827 z. -/
def route883 : Chain :=
  ⟨⟨76024210288402, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76024210288402 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 8055837 (mod 8388608): B = 76024417906450 (mod 79164837199872), clock 43, endpoint 30136192715 + 31381059609 z. -/
def route884 : Chain :=
  ⟨⟨76024417906450, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76024417906450 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 8056314 (mod 8388608): B = 76028919443218 (mod 79164837199872), clock 43, endpoint 90413931395 + 94143178827 z. -/
def route885 : Chain :=
  ⟨⟨76028919443218, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76028919443218 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 8056362 (mod 8388608): B = 76029372428050 (mod 79164837199872), clock 43, endpoint 30138156695 + 31381059609 z. -/
def route886 : Chain :=
  ⟨⟨76029372428050, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76029372428050 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 8056542 (mod 8388608): B = 76031071121170 (mod 79164837199872), clock 43, endpoint 813748411586 + 847288609443 z. -/
def route887 : Chain :=
  ⟨⟨76031071121170, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76031071121170 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 8056553 (mod 8388608): B = 76031174930194 (mod 79164837199872), clock 43, endpoint 90416613629 + 94143178827 z. -/
def route888 : Chain :=
  ⟨⟨76031174930194, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76031174930194 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 8056595 (mod 8388608): B = 76031571291922 (mod 79164837199872), clock 43, endpoint 271251254945 + 282429536481 z. -/
def route889 : Chain :=
  ⟨⟨76031571291922, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76031571291922 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 8056743 (mod 8388608): B = 76032967995154 (mod 79164837199872), clock 43, endpoint 10046527328 + 10460353203 z. -/
def route890 : Chain :=
  ⟨⟨76032967995154, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76032967995154 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 8056850 (mod 8388608): B = 76033977773842 (mod 79164837199872), clock 43, endpoint 271259840342 + 282429536481 z. -/
def route891 : Chain :=
  ⟨⟨76033977773842, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76033977773842 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 8056881 (mod 8388608): B = 76034270326546 (mod 79164837199872), clock 43, endpoint 30140098229 + 31381059609 z. -/
def route892 : Chain :=
  ⟨⟨76034270326546, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76034270326546 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 8057002 (mod 8388608): B = 76035412225810 (mod 79164837199872), clock 43, endpoint 90421652639 + 94143178827 z. -/
def route893 : Chain :=
  ⟨⟨76035412225810, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76035412225810 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 8057067 (mod 8388608): B = 76036025642770 (mod 79164837199872), clock 43, endpoint 90422382116 + 94143178827 z. -/
def route894 : Chain :=
  ⟨⟨76036025642770, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76036025642770 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 8057118 (mod 8388608): B = 76036506939154 (mod 79164837199872), clock 43, endpoint 813806590277 + 847288609443 z. -/
def route895 : Chain :=
  ⟨⟨76036506939154, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76036506939154 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 8057137 (mod 8388608): B = 76036686245650 (mod 79164837199872), clock 43, endpoint 90423167708 + 94143178827 z. -/
def route896 : Chain :=
  ⟨⟨76036686245650, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76036686245650 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 8057430 (mod 8388608): B = 76039451340562 (mod 79164837199872), clock 43, endpoint 271279367912 + 282429536481 z. -/
def route897 : Chain :=
  ⟨⟨76039451340562, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76039451340562 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 8057731 (mod 8388608): B = 76042291932946 (mod 79164837199872), clock 43, endpoint 2441605518425 + 2541865828329 z. -/
def route898 : Chain :=
  ⟨⟨76042291932946, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76042291932946 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 8057768 (mod 8388608): B = 76042641108754 (mod 79164837199872), clock 43, endpoint 813872243315 + 847288609443 z. -/
def route899 : Chain :=
  ⟨⟨76042641108754, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76042641108754 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 8058111 (mod 8388608): B = 76045878062866 (mod 79164837199872), clock 43, endpoint 90434098658 + 94143178827 z. -/
def route900 : Chain :=
  ⟨⟨76045878062866, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76045878062866 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 8058620 (mod 8388608): B = 76050681589522 (mod 79164837199872), clock 43, endpoint 813958299296 + 847288609443 z. -/
def route901 : Chain :=
  ⟨⟨76050681589522, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76050681589522 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 8058683 (mod 8388608): B = 76051276132114 (mod 79164837199872), clock 43, endpoint 2441893987775 + 2541865828329 z. -/
def route902 : Chain :=
  ⟨⟨76051276132114, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76051276132114 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 8058729 (mod 8388608): B = 76051710242578 (mod 79164837199872), clock 43, endpoint 10049003813 + 10460353203 z. -/
def route903 : Chain :=
  ⟨⟨76051710242578, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76051710242578 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 8058730 (mod 8388608): B = 76051719679762 (mod 79164837199872), clock 43, endpoint 30147015179 + 31381059609 z. -/
def route904 : Chain :=
  ⟨⟨76051719679762, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76051719679762 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 8059032 (mod 8388608): B = 76054569709330 (mod 79164837199872), clock 43, endpoint 271333304408 + 282429536481 z. -/
def route905 : Chain :=
  ⟨⟨76054569709330, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76054569709330 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 8059292 (mod 8388608): B = 76057023377170 (mod 79164837199872), clock 43, endpoint 814026174437 + 847288609443 z. -/
def route906 : Chain :=
  ⟨⟨76057023377170, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76057023377170 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 8059380 (mod 8388608): B = 76057853849362 (mod 79164837199872), clock 43, endpoint 271345020950 + 282429536481 z. -/
def route907 : Chain :=
  ⟨⟨76057853849362, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76057853849362 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 8059418 (mod 8388608): B = 76058212462354 (mod 79164837199872), clock 43, endpoint 271346300345 + 282429536481 z. -/
def route908 : Chain :=
  ⟨⟨76058212462354, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76058212462354 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 8060401 (mod 8388608): B = 76067489214226 (mod 79164837199872), clock 43, endpoint 30153266246 + 31381059609 z. -/
def route909 : Chain :=
  ⟨⟨76067489214226, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76067489214226 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 8060963 (mod 8388608): B = 76072792911634 (mod 79164837199872), clock 43, endpoint 814194953246 + 847288609443 z. -/
def route910 : Chain :=
  ⟨⟨76072792911634, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76072792911634 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 8061025 (mod 8388608): B = 76073378017042 (mod 79164837199872), clock 43, endpoint 30155600576 + 31381059609 z. -/
def route911 : Chain :=
  ⟨⟨76073378017042, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76073378017042 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 8061044 (mod 8388608): B = 76073557323538 (mod 79164837199872), clock 43, endpoint 814203134624 + 847288609443 z. -/
def route912 : Chain :=
  ⟨⟨76073557323538, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76073557323538 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 8061097 (mod 8388608): B = 76074057494290 (mod 79164837199872), clock 43, endpoint 10051956641 + 10460353203 z. -/
def route913 : Chain :=
  ⟨⟨76074057494290, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76074057494290 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 8061196 (mod 8388608): B = 76074991775506 (mod 79164837199872), clock 43, endpoint 814218487334 + 847288609443 z. -/
def route914 : Chain :=
  ⟨⟨76074991775506, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76074991775506 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 8061383 (mod 8388608): B = 76076756528914 (mod 79164837199872), clock 43, endpoint 90470819468 + 94143178827 z. -/
def route915 : Chain :=
  ⟨⟨76076756528914, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76076756528914 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 8061806 (mod 8388608): B = 76080748457746 (mod 79164837199872), clock 43, endpoint 814280100185 + 847288609443 z. -/
def route916 : Chain :=
  ⟨⟨76080748457746, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76080748457746 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 8062281 (mod 8388608): B = 76085231120146 (mod 79164837199872), clock 43, endpoint 271442692469 + 282429536481 z. -/
def route917 : Chain :=
  ⟨⟨76085231120146, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76085231120146 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 8062332 (mod 8388608): B = 76085712416530 (mod 79164837199872), clock 43, endpoint 814333228643 + 847288609443 z. -/
def route918 : Chain :=
  ⟨⟨76085712416530, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76085712416530 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 8062591 (mod 8388608): B = 76088156647186 (mod 79164837199872), clock 43, endpoint 30161458847 + 31381059609 z. -/
def route919 : Chain :=
  ⟨⟨76088156647186, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76088156647186 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 8062720 (mod 8388608): B = 76089374043922 (mod 79164837199872), clock 43, endpoint 814372418456 + 847288609443 z. -/
def route920 : Chain :=
  ⟨⟨76089374043922, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76089374043922 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 8062896 (mod 8388608): B = 76091034988306 (mod 79164837199872), clock 43, endpoint 271463398427 + 282429536481 z. -/
def route921 : Chain :=
  ⟨⟨76091034988306, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76091034988306 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 8062931 (mod 8388608): B = 76091365289746 (mod 79164837199872), clock 43, endpoint 271464576815 + 282429536481 z. -/
def route922 : Chain :=
  ⟨⟨76091365289746, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76091365289746 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 8063183 (mod 8388608): B = 76093743460114 (mod 79164837199872), clock 43, endpoint 30163673468 + 31381059609 z. -/
def route923 : Chain :=
  ⟨⟨76093743460114, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76093743460114 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 8063218 (mod 8388608): B = 76094073761554 (mod 79164837199872), clock 43, endpoint 814422718784 + 847288609443 z. -/
def route924 : Chain :=
  ⟨⟨76094073761554, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76094073761554 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 8063581 (mod 8388608): B = 76097499459346 (mod 79164837199872), clock 43, endpoint 90495487055 + 94143178827 z. -/
def route925 : Chain :=
  ⟨⟨76097499459346, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76097499459346 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 8063748 (mod 8388608): B = 76099075469074 (mod 79164837199872), clock 43, endpoint 814476251261 + 847288609443 z. -/
def route926 : Chain :=
  ⟨⟨76099075469074, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76099075469074 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 8064205 (mod 8388608): B = 76103388262162 (mod 79164837199872), clock 43, endpoint 90502490045 + 94143178827 z. -/
def route927 : Chain :=
  ⟨⟨76103388262162, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76103388262162 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 8064250 (mod 8388608): B = 76103812935442 (mod 79164837199872), clock 43, endpoint 90502995068 + 94143178827 z. -/
def route928 : Chain :=
  ⟨⟨76103812935442, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76103812935442 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 8064762 (mod 8388608): B = 76108644773650 (mod 79164837199872), clock 43, endpoint 90508741112 + 94143178827 z. -/
def route929 : Chain :=
  ⟨⟨76108644773650, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76108644773650 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 8064787 (mod 8388608): B = 76108880703250 (mod 79164837199872), clock 43, endpoint 271527065039 + 282429536481 z. -/
def route930 : Chain :=
  ⟨⟨76108880703250, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76108880703250 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 8064865 (mod 8388608): B = 76109616803602 (mod 79164837199872), clock 43, endpoint 90509897054 + 94143178827 z. -/
def route931 : Chain :=
  ⟨⟨76109616803602, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76109616803602 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 8065106 (mod 8388608): B = 76111891164946 (mod 79164837199872), clock 43, endpoint 814613415608 + 847288609443 z. -/
def route932 : Chain :=
  ⟨⟨76111891164946, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76111891164946 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 8065216 (mod 8388608): B = 76112929255186 (mod 79164837199872), clock 43, endpoint 271541508707 + 282429536481 z. -/
def route933 : Chain :=
  ⟨⟨76112929255186, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76112929255186 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 8065491 (mod 8388608): B = 76115524480786 (mod 79164837199872), clock 43, endpoint 90516922490 + 94143178827 z. -/
def route934 : Chain :=
  ⟨⟨76115524480786, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76115524480786 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 8065535 (mod 8388608): B = 76115939716882 (mod 79164837199872), clock 43, endpoint 814656746612 + 847288609443 z. -/
def route935 : Chain :=
  ⟨⟨76115939716882, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76115939716882 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 8065558 (mod 8388608): B = 76116156772114 (mod 79164837199872), clock 43, endpoint 7331931627473 + 7625597484987 z. -/
def route936 : Chain :=
  ⟨⟨76116156772114, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76116156772114 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 8065615 (mod 8388608): B = 76116694691602 (mod 79164837199872), clock 43, endpoint 271554942332 + 282429536481 z. -/
def route937 : Chain :=
  ⟨⟨76116694691602, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76116694691602 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 8065646 (mod 8388608): B = 76116987244306 (mod 79164837199872), clock 43, endpoint 271555986044 + 282429536481 z. -/
def route938 : Chain :=
  ⟨⟨76116987244306, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76116987244306 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 8065762 (mod 8388608): B = 76118081957650 (mod 79164837199872), clock 43, endpoint 271559891558 + 282429536481 z. -/
def route939 : Chain :=
  ⟨⟨76118081957650, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76118081957650 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 8065997 (mod 8388608): B = 76120299695890 (mod 79164837199872), clock 43, endpoint 271567803593 + 282429536481 z. -/
def route940 : Chain :=
  ⟨⟨76120299695890, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76120299695890 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 8066051 (mod 8388608): B = 76120809303826 (mod 79164837199872), clock 43, endpoint 2444126595068 + 2541865828329 z. -/
def route941 : Chain :=
  ⟨⟨76120809303826, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76120809303826 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 8066203 (mod 8388608): B = 76122243755794 (mod 79164837199872), clock 43, endpoint 271574739245 + 282429536481 z. -/
def route942 : Chain :=
  ⟨⟨76122243755794, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76122243755794 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 8066226 (mod 8388608): B = 76122460811026 (mod 79164837199872), clock 43, endpoint 90525171206 + 94143178827 z. -/
def route943 : Chain :=
  ⟨⟨76122460811026, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76122460811026 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 8066290 (mod 8388608): B = 76123064790802 (mod 79164837199872), clock 43, endpoint 814733005142 + 847288609443 z. -/
def route944 : Chain :=
  ⟨⟨76123064790802, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76123064790802 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 8066329 (mod 8388608): B = 76123432840978 (mod 79164837199872), clock 43, endpoint 10058480795 + 10460353203 z. -/
def route945 : Chain :=
  ⟨⟨76123432840978, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76123432840978 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 8067074 (mod 8388608): B = 76130463543058 (mod 79164837199872), clock 43, endpoint 271604064269 + 282429536481 z. -/
def route946 : Chain :=
  ⟨⟨76130463543058, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76130463543058 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 8067687 (mod 8388608): B = 76136248536850 (mod 79164837199872), clock 43, endpoint 814874108681 + 847288609443 z. -/
def route947 : Chain :=
  ⟨⟨76136248536850, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76136248536850 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 8067856 (mod 8388608): B = 76137843420946 (mod 79164837199872), clock 43, endpoint 814891178459 + 847288609443 z. -/
def route948 : Chain :=
  ⟨⟨76137843420946, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76137843420946 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 8067920 (mod 8388608): B = 76138447400722 (mod 79164837199872), clock 43, endpoint 271632547586 + 282429536481 z. -/
def route949 : Chain :=
  ⟨⟨76138447400722, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76138447400722 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 8067937 (mod 8388608): B = 76138607832850 (mod 79164837199872), clock 43, endpoint 814899359837 + 847288609443 z. -/
def route950 : Chain :=
  ⟨⟨76138607832850, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76138607832850 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 8068050 (mod 8388608): B = 76139674234642 (mod 79164837199872), clock 43, endpoint 271636924457 + 282429536481 z. -/
def route951 : Chain :=
  ⟨⟨76139674234642, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76139674234642 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 8068084 (mod 8388608): B = 76139995098898 (mod 79164837199872), clock 43, endpoint 2444742622568 + 2541865828329 z. -/
def route952 : Chain :=
  ⟨⟨76139995098898, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76139995098898 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 8068694 (mod 8388608): B = 76145751781138 (mod 79164837199872), clock 43, endpoint 90552868931 + 94143178827 z. -/
def route953 : Chain :=
  ⟨⟨76145751781138, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76145751781138 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 8068765 (mod 8388608): B = 76146421821202 (mod 79164837199872), clock 43, endpoint 30184555250 + 31381059609 z. -/
def route954 : Chain :=
  ⟨⟨76146421821202, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76146421821202 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 8069078 (mod 8388608): B = 76149375659794 (mod 79164837199872), clock 43, endpoint 90557178464 + 94143178827 z. -/
def route955 : Chain :=
  ⟨⟨76149375659794, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76149375659794 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 8069318 (mod 8388608): B = 76151640583954 (mod 79164837199872), clock 43, endpoint 815038847291 + 847288609443 z. -/
def route956 : Chain :=
  ⟨⟨76151640583954, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76151640583954 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 8069441 (mod 8388608): B = 76152801357586 (mod 79164837199872), clock 43, endpoint 271683756956 + 282429536481 z. -/
def route957 : Chain :=
  ⟨⟨76152801357586, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76152801357586 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 8069487 (mod 8388608): B = 76153235468050 (mod 79164837199872), clock 43, endpoint 3354139577 + 3486784401 z. -/
def route958 : Chain :=
  ⟨⟨76153235468050, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76153235468050 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 8069527 (mod 8388608): B = 76153612955410 (mod 79164837199872), clock 43, endpoint 815059957268 + 847288609443 z. -/
def route959 : Chain :=
  ⟨⟨76153612955410, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76153612955410 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 8069904 (mod 8388608): B = 76157170773778 (mod 79164837199872), clock 43, endpoint 271699345343 + 282429536481 z. -/
def route960 : Chain :=
  ⟨⟨76157170773778, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76157170773778 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 8069952 (mod 8388608): B = 76157623758610 (mod 79164837199872), clock 43, endpoint 815102884253 + 847288609443 z. -/
def route961 : Chain :=
  ⟨⟨76157623758610, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76157623758610 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 8069974 (mod 8388608): B = 76157831376658 (mod 79164837199872), clock 43, endpoint 271701702119 + 282429536481 z. -/
def route962 : Chain :=
  ⟨⟨76157831376658, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76157831376658 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 8070055 (mod 8388608): B = 76158595788562 (mod 79164837199872), clock 43, endpoint 90568143083 + 94143178827 z. -/
def route963 : Chain :=
  ⟨⟨76158595788562, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76158595788562 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 8070102 (mod 8388608): B = 76159039336210 (mod 79164837199872), clock 43, endpoint 271706011652 + 282429536481 z. -/
def route964 : Chain :=
  ⟨⟨76159039336210, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76159039336210 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 8070260 (mod 8388608): B = 76160530411282 (mod 79164837199872), clock 43, endpoint 90570443744 + 94143178827 z. -/
def route965 : Chain :=
  ⟨⟨76160530411282, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76160530411282 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 8070832 (mod 8388608): B = 76165928480530 (mod 79164837199872), clock 43, endpoint 2445575305097 + 2541865828329 z. -/
def route966 : Chain :=
  ⟨⟨76165928480530, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76165928480530 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 8070844 (mod 8388608): B = 76166041726738 (mod 79164837199872), clock 43, endpoint 271730993474 + 282429536481 z. -/
def route967 : Chain :=
  ⟨⟨76166041726738, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76166041726738 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 8071433 (mod 8388608): B = 76171600228114 (mod 79164837199872), clock 43, endpoint 30194536007 + 31381059609 z. -/
def route968 : Chain :=
  ⟨⟨76171600228114, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76171600228114 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 8071478 (mod 8388608): B = 76172024901394 (mod 79164837199872), clock 43, endpoint 815257017389 + 847288609443 z. -/
def route969 : Chain :=
  ⟨⟨76172024901394, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76172024901394 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 8071726 (mod 8388608): B = 76174365323026 (mod 79164837199872), clock 43, endpoint 90586896284 + 94143178827 z. -/
def route970 : Chain :=
  ⟨⟨76174365323026, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76174365323026 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 8071879 (mod 8388608): B = 76175809212178 (mod 79164837199872), clock 43, endpoint 271765840088 + 282429536481 z. -/
def route971 : Chain :=
  ⟨⟨76175809212178, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76175809212178 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 8072003 (mod 8388608): B = 76176979422994 (mod 79164837199872), clock 43, endpoint 815310044837 + 847288609443 z. -/
def route972 : Chain :=
  ⟨⟨76176979422994, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76176979422994 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 8072091 (mod 8388608): B = 76177809895186 (mod 79164837199872), clock 43, endpoint 815318933249 + 847288609443 z. -/
def route973 : Chain :=
  ⟨⟨76177809895186, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76177809895186 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 8072423 (mod 8388608): B = 76180943040274 (mod 79164837199872), clock 43, endpoint 90594718535 + 94143178827 z. -/
def route974 : Chain :=
  ⟨⟨76180943040274, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76180943040274 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 8072512 (mod 8388608): B = 76181782949650 (mod 79164837199872), clock 43, endpoint 30198572453 + 31381059609 z. -/
def route975 : Chain :=
  ⟨⟨76181782949650, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76181782949650 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 8072522 (mod 8388608): B = 76181877321490 (mod 79164837199872), clock 43, endpoint 815362466267 + 847288609443 z. -/
def route976 : Chain :=
  ⟨⟨76181877321490, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76181877321490 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 8072651 (mod 8388608): B = 76183094718226 (mod 79164837199872), clock 43, endpoint 10066364147 + 10460353203 z. -/
def route977 : Chain :=
  ⟨⟨76183094718226, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76183094718226 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 8072681 (mod 8388608): B = 76183377833746 (mod 79164837199872), clock 43, endpoint 271792842005 + 282429536481 z. -/
def route978 : Chain :=
  ⟨⟨76183377833746, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76183377833746 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 8072861 (mod 8388608): B = 76185076526866 (mod 79164837199872), clock 43, endpoint 10066626011 + 10460353203 z. -/
def route979 : Chain :=
  ⟨⟨76185076526866, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76185076526866 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 8072909 (mod 8388608): B = 76185529511698 (mod 79164837199872), clock 43, endpoint 30200057597 + 31381059609 z. -/
def route980 : Chain :=
  ⟨⟨76185529511698, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76185529511698 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 8073228 (mod 8388608): B = 76188539973394 (mod 79164837199872), clock 43, endpoint 815433775562 + 847288609443 z. -/
def route981 : Chain :=
  ⟨⟨76188539973394, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76188539973394 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 8073409 (mod 8388608): B = 76190248103698 (mod 79164837199872), clock 43, endpoint 271817352470 + 282429536481 z. -/
def route982 : Chain :=
  ⟨⟨76190248103698, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76190248103698 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 8073486 (mod 8388608): B = 76190974766866 (mod 79164837199872), clock 43, endpoint 30202216103 + 31381059609 z. -/
def route983 : Chain :=
  ⟨⟨76190974766866, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76190974766866 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 8073521 (mod 8388608): B = 76191305068306 (mod 79164837199872), clock 43, endpoint 30202347035 + 31381059609 z. -/
def route984 : Chain :=
  ⟨⟨76191305068306, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76191305068306 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 8073582 (mod 8388608): B = 76191880736530 (mod 79164837199872), clock 43, endpoint 2446408593650 + 2541865828329 z. -/
def route985 : Chain :=
  ⟨⟨76191880736530, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76191880736530 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 8073655 (mod 8388608): B = 76192569650962 (mod 79164837199872), clock 43, endpoint 271825634855 + 282429536481 z. -/
def route986 : Chain :=
  ⟨⟨76192569650962, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76192569650962 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 8073774 (mod 8388608): B = 76193692675858 (mod 79164837199872), clock 43, endpoint 815488924115 + 847288609443 z. -/
def route987 : Chain :=
  ⟨⟨76193692675858, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76193692675858 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 8073776 (mod 8388608): B = 76193711550226 (mod 79164837199872), clock 43, endpoint 90609902903 + 94143178827 z. -/
def route988 : Chain :=
  ⟨⟨76193711550226, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76193711550226 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 8073801 (mod 8388608): B = 76193947479826 (mod 79164837199872), clock 43, endpoint 30203394491 + 31381059609 z. -/
def route989 : Chain :=
  ⟨⟨76193947479826, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76193947479826 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 8074194 (mod 8388608): B = 76197656293138 (mod 79164837199872), clock 43, endpoint 90614594009 + 94143178827 z. -/
def route990 : Chain :=
  ⟨⟨76197656293138, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76197656293138 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 8074209 (mod 8388608): B = 76197797850898 (mod 79164837199872), clock 43, endpoint 2446598583443 + 2541865828329 z. -/
def route991 : Chain :=
  ⟨⟨76197797850898, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76197797850898 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 8074301 (mod 8388608): B = 76198666071826 (mod 79164837199872), clock 43, endpoint 90615794843 + 94143178827 z. -/
def route992 : Chain :=
  ⟨⟨76198666071826, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76198666071826 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 8074368 (mod 8388608): B = 76199298363154 (mod 79164837199872), clock 43, endpoint 90616546766 + 94143178827 z. -/
def route993 : Chain :=
  ⟨⟨76199298363154, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76199298363154 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 8074457 (mod 8388608): B = 76200138272530 (mod 79164837199872), clock 43, endpoint 271852636772 + 282429536481 z. -/
def route994 : Chain :=
  ⟨⟨76200138272530, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76200138272530 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 8074646 (mod 8388608): B = 76201921900306 (mod 79164837199872), clock 43, endpoint 90619666688 + 94143178827 z. -/
def route995 : Chain :=
  ⟨⟨76201921900306, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76201921900306 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 8075369 (mod 8388608): B = 76208744984338 (mod 79164837199872), clock 43, endpoint 3356584472 + 3486784401 z. -/
def route996 : Chain :=
  ⟨⟨76208744984338, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76208744984338 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 8075854 (mod 8388608): B = 76213322018578 (mod 79164837199872), clock 43, endpoint 30211074587 + 31381059609 z. -/
def route997 : Chain :=
  ⟨⟨76213322018578, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76213322018578 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 8075996 (mod 8388608): B = 76214662098706 (mod 79164837199872), clock 43, endpoint 271904452166 + 282429536481 z. -/
def route998 : Chain :=
  ⟨⟨76214662098706, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76214662098706 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 8076004 (mod 8388608): B = 76214737596178 (mod 79164837199872), clock 43, endpoint 90634907171 + 94143178827 z. -/
def route999 : Chain :=
  ⟨⟨76214737596178, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76214737596178 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 8076164 (mod 8388608): B = 76216247545618 (mod 79164837199872), clock 43, endpoint 815730325283 + 847288609443 z. -/
def route1000 : Chain :=
  ⟨⟨76216247545618, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76216247545618 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 8076233 (mod 8388608): B = 76216898711314 (mod 79164837199872), clock 43, endpoint 271912431539 + 282429536481 z. -/
def route1001 : Chain :=
  ⟨⟨76216898711314, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76216898711314 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 8076786 (mod 8388608): B = 76222117474066 (mod 79164837199872), clock 43, endpoint 271931050064 + 282429536481 z. -/
def route1002 : Chain :=
  ⟨⟨76222117474066, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76222117474066 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 8077168 (mod 8388608): B = 76225722478354 (mod 79164837199872), clock 43, endpoint 271943911325 + 282429536481 z. -/
def route1003 : Chain :=
  ⟨⟨76225722478354, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76225722478354 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 8077321 (mod 8388608): B = 76227166367506 (mod 79164837199872), clock 43, endpoint 30216562508 + 31381059609 z. -/
def route1004 : Chain :=
  ⟨⟨76227166367506, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76227166367506 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 8077342 (mod 8388608): B = 76227364548370 (mod 79164837199872), clock 43, endpoint 271949769596 + 282429536481 z. -/
def route1005 : Chain :=
  ⟨⟨76227364548370, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76227364548370 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 8077380 (mod 8388608): B = 76227723161362 (mod 79164837199872), clock 43, endpoint 2447559440894 + 2541865828329 z. -/
def route1006 : Chain :=
  ⟨⟨76227723161362, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76227723161362 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 8078128 (mod 8388608): B = 76234782174994 (mod 79164837199872), clock 43, endpoint 90658744274 + 94143178827 z. -/
def route1007 : Chain :=
  ⟨⟨76234782174994, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76234782174994 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 8078160 (mod 8388608): B = 76235084164882 (mod 79164837199872), clock 43, endpoint 815931930611 + 847288609443 z. -/
def route1008 : Chain :=
  ⟨⟨76235084164882, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76235084164882 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 8078494 (mod 8388608): B = 76238236184338 (mod 79164837199872), clock 43, endpoint 2447896998512 + 2541865828329 z. -/
def route1009 : Chain :=
  ⟨⟨76238236184338, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76238236184338 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 8078505 (mod 8388608): B = 76238339993362 (mod 79164837199872), clock 43, endpoint 30220991750 + 31381059609 z. -/
def route1010 : Chain :=
  ⟨⟨76238339993362, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76238339993362 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 8078685 (mod 8388608): B = 76240038686482 (mod 79164837199872), clock 43, endpoint 90664995341 + 94143178827 z. -/
def route1011 : Chain :=
  ⟨⟨76240038686482, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76240038686482 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 8079091 (mod 8388608): B = 76243870183186 (mod 79164837199872), clock 43, endpoint 30223183925 + 31381059609 z. -/
def route1012 : Chain :=
  ⟨⟨76243870183186, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76243870183186 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 8079578 (mod 8388608): B = 76248466091794 (mod 79164837199872), clock 43, endpoint 30225005750 + 31381059609 z. -/
def route1013 : Chain :=
  ⟨⟨76248466091794, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76248466091794 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 8079975 (mod 8388608): B = 76252212653842 (mod 79164837199872), clock 43, endpoint 30226490894 + 31381059609 z. -/
def route1014 : Chain :=
  ⟨⟨76252212653842, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76252212653842 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 8080797 (mod 8388608): B = 76259970019090 (mod 79164837199872), clock 43, endpoint 30229565924 + 31381059609 z. -/
def route1015 : Chain :=
  ⟨⟨76259970019090, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76259970019090 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 8080910 (mod 8388608): B = 76261036420882 (mod 79164837199872), clock 43, endpoint 816209693462 + 847288609443 z. -/
def route1016 : Chain :=
  ⟨⟨76261036420882, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76261036420882 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 8081085 (mod 8388608): B = 76262687928082 (mod 79164837199872), clock 43, endpoint 816227369282 + 847288609443 z. -/
def route1017 : Chain :=
  ⟨⟨76262687928082, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76262687928082 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 8081908 (mod 8388608): B = 76270454730514 (mod 79164837199872), clock 43, endpoint 2448931488374 + 2541865828329 z. -/
def route1018 : Chain :=
  ⟨⟨76270454730514, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76270454730514 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 8082392 (mod 8388608): B = 76275022327570 (mod 79164837199872), clock 43, endpoint 272119794131 + 282429536481 z. -/
def route1019 : Chain :=
  ⟨⟨76275022327570, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76275022327570 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 8082955 (mod 8388608): B = 76280335462162 (mod 79164837199872), clock 43, endpoint 30237638816 + 31381059609 z. -/
def route1020 : Chain :=
  ⟨⟨76280335462162, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76280335462162 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 8083004 (mod 8388608): B = 76280797884178 (mod 79164837199872), clock 43, endpoint 2449263591740 + 2541865828329 z. -/
def route1021 : Chain :=
  ⟨⟨76280797884178, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76280797884178 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 8083345 (mod 8388608): B = 76284015963922 (mod 79164837199872), clock 43, endpoint 272151879947 + 282429536481 z. -/
def route1022 : Chain :=
  ⟨⟨76284015963922, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76284015963922 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 8083407 (mod 8388608): B = 76284601069330 (mod 79164837199872), clock 43, endpoint 30239329709 + 31381059609 z. -/
def route1023 : Chain :=
  ⟨⟨76284601069330, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76284601069330 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 8083411 (mod 8388608): B = 76284638818066 (mod 79164837199872), clock 43, endpoint 272154102050 + 282429536481 z. -/
def route1024 : Chain :=
  ⟨⟨76284638818066, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76284638818066 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 8083442 (mod 8388608): B = 76284931370770 (mod 79164837199872), clock 43, endpoint 30239460641 + 31381059609 z. -/
def route1025 : Chain :=
  ⟨⟨76284931370770, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76284931370770 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 8083452 (mod 8388608): B = 76285025742610 (mod 79164837199872), clock 43, endpoint 816466447343 + 847288609443 z. -/
def route1026 : Chain :=
  ⟨⟨76285025742610, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76285025742610 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 8083490 (mod 8388608): B = 76285384355602 (mod 79164837199872), clock 43, endpoint 90718920614 + 94143178827 z. -/
def route1027 : Chain :=
  ⟨⟨76285384355602, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76285384355602 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 8083630 (mod 8388608): B = 76286705561362 (mod 79164837199872), clock 43, endpoint 90720491798 + 94143178827 z. -/
def route1028 : Chain :=
  ⟨⟨76286705561362, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76286705561362 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 8083663 (mod 8388608): B = 76287016988434 (mod 79164837199872), clock 43, endpoint 90720862148 + 94143178827 z. -/
def route1029 : Chain :=
  ⟨⟨76287016988434, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76287016988434 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 8083698 (mod 8388608): B = 76287347289874 (mod 79164837199872), clock 43, endpoint 90721254944 + 94143178827 z. -/
def route1030 : Chain :=
  ⟨⟨76287347289874, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76287347289874 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 8083922 (mod 8388608): B = 76289461219090 (mod 79164837199872), clock 43, endpoint 272171306513 + 282429536481 z. -/
def route1031 : Chain :=
  ⟨⟨76289461219090, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76289461219090 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 8084641 (mod 8388608): B = 76296246554386 (mod 79164837199872), clock 43, endpoint 272195513966 + 282429536481 z. -/
def route1032 : Chain :=
  ⟨⟨76296246554386, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76296246554386 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 8084906 (mod 8388608): B = 76298747408146 (mod 79164837199872), clock 43, endpoint 30244937339 + 31381059609 z. -/
def route1033 : Chain :=
  ⟨⟨76298747408146, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76298747408146 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 8085142 (mod 8388608): B = 76300974583570 (mod 79164837199872), clock 43, endpoint 272212381748 + 282429536481 z. -/
def route1034 : Chain :=
  ⟨⟨76300974583570, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76300974583570 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 8085161 (mod 8388608): B = 76301153890066 (mod 79164837199872), clock 43, endpoint 90737673815 + 94143178827 z. -/
def route1035 : Chain :=
  ⟨⟨76301153890066, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76301153890066 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 8085357 (mod 8388608): B = 76303003578130 (mod 79164837199872), clock 43, endpoint 3360736055 + 3486784401 z. -/
def route1036 : Chain :=
  ⟨⟨76303003578130, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76303003578130 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 8085412 (mod 8388608): B = 76303522623250 (mod 79164837199872), clock 43, endpoint 816664416500 + 847288609443 z. -/
def route1037 : Chain :=
  ⟨⟨76303522623250, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76303522623250 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 8085473 (mod 8388608): B = 76304098291474 (mod 79164837199872), clock 43, endpoint 90741175310 + 94143178827 z. -/
def route1038 : Chain :=
  ⟨⟨76304098291474, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76304098291474 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 8085523 (mod 8388608): B = 76304570150674 (mod 79164837199872), clock 43, endpoint 272225209340 + 282429536481 z. -/
def route1039 : Chain :=
  ⟨⟨76304570150674, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76304570150674 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 8085809 (mod 8388608): B = 76307269185298 (mod 79164837199872), clock 43, endpoint 10082771795 + 10460353203 z. -/
def route1040 : Chain :=
  ⟨⟨76307269185298, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76307269185298 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 8086066 (mod 8388608): B = 76309694541586 (mod 79164837199872), clock 43, endpoint 10083092267 + 10460353203 z. -/
def route1041 : Chain :=
  ⟨⟨76309694541586, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76309694541586 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 8086081 (mod 8388608): B = 76309836099346 (mod 79164837199872), clock 43, endpoint 272243996210 + 282429536481 z. -/
def route1042 : Chain :=
  ⟨⟨76309836099346, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76309836099346 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 8086221 (mod 8388608): B = 76311157305106 (mod 79164837199872), clock 43, endpoint 2450238387860 + 2541865828329 z. -/
def route1043 : Chain :=
  ⟨⟨76311157305106, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76311157305106 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 8086383 (mod 8388608): B = 76312686128914 (mod 79164837199872), clock 43, endpoint 90751388006 + 94143178827 z. -/
def route1044 : Chain :=
  ⟨⟨76312686128914, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76312686128914 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 8086765 (mod 8388608): B = 76316291133202 (mod 79164837199872), clock 43, endpoint 90755675093 + 94143178827 z. -/
def route1045 : Chain :=
  ⟨⟨76316291133202, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76316291133202 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 8087032 (mod 8388608): B = 76318810861330 (mod 79164837199872), clock 43, endpoint 30252890522 + 31381059609 z. -/
def route1046 : Chain :=
  ⟨⟨76318810861330, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76318810861330 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 8087217 (mod 8388608): B = 76320556740370 (mod 79164837199872), clock 43, endpoint 90760747772 + 94143178827 z. -/
def route1047 : Chain :=
  ⟨⟨76320556740370, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76320556740370 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 8087341 (mod 8388608): B = 76321726951186 (mod 79164837199872), clock 43, endpoint 30254046464 + 31381059609 z. -/
def route1048 : Chain :=
  ⟨⟨76321726951186, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76321726951186 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 8087403 (mod 8388608): B = 76322312056594 (mod 79164837199872), clock 43, endpoint 272288505602 + 282429536481 z. -/
def route1049 : Chain :=
  ⟨⟨76322312056594, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76322312056594 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 8087408 (mod 8388608): B = 76322359242514 (mod 79164837199872), clock 43, endpoint 816866021828 + 847288609443 z. -/
def route1050 : Chain :=
  ⟨⟨76322359242514, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76322359242514 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 8087484 (mod 8388608): B = 76323076468498 (mod 79164837199872), clock 43, endpoint 272291232728 + 282429536481 z. -/
def route1051 : Chain :=
  ⟨⟨76323076468498, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76323076468498 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 8088369 (mod 8388608): B = 76331428376338 (mod 79164837199872), clock 43, endpoint 90773676371 + 94143178827 z. -/
def route1052 : Chain :=
  ⟨⟨76331428376338, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76331428376338 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 8088420 (mod 8388608): B = 76331909672722 (mod 79164837199872), clock 43, endpoint 30258082910 + 31381059609 z. -/
def route1053 : Chain :=
  ⟨⟨76331909672722, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76331909672722 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 8088525 (mod 8388608): B = 76332900577042 (mod 79164837199872), clock 43, endpoint 30258475706 + 31381059609 z. -/
def route1054 : Chain :=
  ⟨⟨76332900577042, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76332900577042 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 8088703 (mod 8388608): B = 76334580395794 (mod 79164837199872), clock 43, endpoint 30259141589 + 31381059609 z. -/
def route1055 : Chain :=
  ⟨⟨76334580395794, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76334580395794 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 8089410 (mod 8388608): B = 76341252484882 (mod 79164837199872), clock 43, endpoint 90785359244 + 94143178827 z. -/
def route1056 : Chain :=
  ⟨⟨76341252484882, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76341252484882 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 8089544 (mod 8388608): B = 76342517067538 (mod 79164837199872), clock 43, endpoint 817081767812 + 847288609443 z. -/
def route1057 : Chain :=
  ⟨⟨76342517067538, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76342517067538 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 8089851 (mod 8388608): B = 76345414283026 (mod 79164837199872), clock 43, endpoint 272370925415 + 282429536481 z. -/
def route1058 : Chain :=
  ⟨⟨76345414283026, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76345414283026 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 8090301 (mod 8388608): B = 76349661015826 (mod 79164837199872), clock 43, endpoint 30265119569 + 31381059609 z. -/
def route1059 : Chain :=
  ⟨⟨76349661015826, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76349661015826 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 8090317 (mod 8388608): B = 76349812010770 (mod 79164837199872), clock 43, endpoint 90795538271 + 94143178827 z. -/
def route1060 : Chain :=
  ⟨⟨76349812010770, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76349812010770 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 8090416 (mod 8388608): B = 76350746291986 (mod 79164837199872), clock 43, endpoint 90796649321 + 94143178827 z. -/
def route1061 : Chain :=
  ⟨⟨76350746291986, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76350746291986 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 8090947 (mod 8388608): B = 76355757436690 (mod 79164837199872), clock 43, endpoint 817223477366 + 847288609443 z. -/
def route1062 : Chain :=
  ⟨⟨76355757436690, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76355757436690 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 8091094 (mod 8388608): B = 76357144702738 (mod 79164837199872), clock 43, endpoint 272412775019 + 282429536481 z. -/
def route1063 : Chain :=
  ⟨⟨76357144702738, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76357144702738 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 8091750 (mod 8388608): B = 76363335495442 (mod 79164837199872), clock 43, endpoint 90811620458 + 94143178827 z. -/
def route1064 : Chain :=
  ⟨⟨76363335495442, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76363335495442 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 8091972 (mod 8388608): B = 76365430550290 (mod 79164837199872), clock 43, endpoint 817327007156 + 847288609443 z. -/
def route1065 : Chain :=
  ⟨⟨76365430550290, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76365430550290 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 8092030 (mod 8388608): B = 76365977906962 (mod 79164837199872), clock 43, endpoint 817332865427 + 847288609443 z. -/
def route1066 : Chain :=
  ⟨⟨76365977906962, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76365977906962 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 8092257 (mod 8388608): B = 76368120147730 (mod 79164837199872), clock 43, endpoint 272451931163 + 282429536481 z. -/
def route1067 : Chain :=
  ⟨⟨76368120147730, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76368120147730 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 8092462 (mod 8388608): B = 76370054770450 (mod 79164837199872), clock 43, endpoint 272458833149 + 282429536481 z. -/
def route1068 : Chain :=
  ⟨⟨76370054770450, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76370054770450 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 8092672 (mod 8388608): B = 76372036579090 (mod 79164837199872), clock 43, endpoint 817397710427 + 847288609443 z. -/
def route1069 : Chain :=
  ⟨⟨76372036579090, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76372036579090 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 8092946 (mod 8388608): B = 76374622367506 (mod 79164837199872), clock 43, endpoint 30275014286 + 31381059609 z. -/
def route1070 : Chain :=
  ⟨⟨76374622367506, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76374622367506 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 8092962 (mod 8388608): B = 76374773362450 (mod 79164837199872), clock 43, endpoint 90825222422 + 94143178827 z. -/
def route1071 : Chain :=
  ⟨⟨76374773362450, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76374773362450 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 8093492 (mod 8388608): B = 76379775069970 (mod 79164837199872), clock 43, endpoint 817480534259 + 847288609443 z. -/
def route1072 : Chain :=
  ⟨⟨76379775069970, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76379775069970 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 8093538 (mod 8388608): B = 76380209180434 (mod 79164837199872), clock 43, endpoint 30277228907 + 31381059609 z. -/
def route1073 : Chain :=
  ⟨⟨76380209180434, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76380209180434 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 8093831 (mod 8388608): B = 76382974275346 (mod 79164837199872), clock 43, endpoint 90834974984 + 94143178827 z. -/
def route1074 : Chain :=
  ⟨⟨76382974275346, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76382974275346 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 8093917 (mod 8388608): B = 76383785873170 (mod 79164837199872), clock 43, endpoint 272507820419 + 282429536481 z. -/
def route1075 : Chain :=
  ⟨⟨76383785873170, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76383785873170 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 8093924 (mod 8388608): B = 76383851933458 (mod 79164837199872), clock 43, endpoint 272508056093 + 282429536481 z. -/
def route1076 : Chain :=
  ⟨⟨76383851933458, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76383851933458 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 8094018 (mod 8388608): B = 76384739028754 (mod 79164837199872), clock 43, endpoint 272511220907 + 282429536481 z. -/
def route1077 : Chain :=
  ⟨⟨76384739028754, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76384739028754 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 8094087 (mod 8388608): B = 76385390194450 (mod 79164837199872), clock 43, endpoint 272513544014 + 282429536481 z. -/
def route1078 : Chain :=
  ⟨⟨76385390194450, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76385390194450 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 8094106 (mod 8388608): B = 76385569500946 (mod 79164837199872), clock 43, endpoint 90838061237 + 94143178827 z. -/
def route1079 : Chain :=
  ⟨⟨76385569500946, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76385569500946 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 8094208 (mod 8388608): B = 76386532093714 (mod 79164837199872), clock 43, endpoint 817552853606 + 847288609443 z. -/
def route1080 : Chain :=
  ⟨⟨76386532093714, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76386532093714 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 8094974 (mod 8388608): B = 76393760976658 (mod 79164837199872), clock 43, endpoint 817630223186 + 847288609443 z. -/
def route1081 : Chain :=
  ⟨⟨76393760976658, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76393760976658 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 8095073 (mod 8388608): B = 76394695257874 (mod 79164837199872), clock 43, endpoint 272546740883 + 282429536481 z. -/
def route1082 : Chain :=
  ⟨⟨76394695257874, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76394695257874 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 8095709 (mod 8388608): B = 76400697306898 (mod 79164837199872), clock 43, endpoint 817704461621 + 847288609443 z. -/
def route1083 : Chain :=
  ⟨⟨76400697306898, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76400697306898 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 8095734 (mod 8388608): B = 76400933236498 (mod 79164837199872), clock 43, endpoint 272568995579 + 282429536481 z. -/
def route1084 : Chain :=
  ⟨⟨76400933236498, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76400933236498 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 8096068 (mod 8388608): B = 76404085255954 (mod 79164837199872), clock 43, endpoint 817740722297 + 847288609443 z. -/
def route1085 : Chain :=
  ⟨⟨76404085255954, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76404085255954 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 8096431 (mod 8388608): B = 76407510953746 (mod 79164837199872), clock 43, endpoint 3365339042 + 3486784401 z. -/
def route1086 : Chain :=
  ⟨⟨76407510953746, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76407510953746 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 8096891 (mod 8388608): B = 76411852058386 (mod 79164837199872), clock 43, endpoint 90869316572 + 94143178827 z. -/
def route1087 : Chain :=
  ⟨⟨76411852058386, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76411852058386 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 8096973 (mod 8388608): B = 76412625907474 (mod 79164837199872), clock 43, endpoint 90870236837 + 94143178827 z. -/
def route1088 : Chain :=
  ⟨⟨76412625907474, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76412625907474 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 8096995 (mod 8388608): B = 76412833525522 (mod 79164837199872), clock 43, endpoint 90870483737 + 94143178827 z. -/
def route1089 : Chain :=
  ⟨⟨76412833525522, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76412833525522 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 8097058 (mod 8388608): B = 76413428068114 (mod 79164837199872), clock 43, endpoint 30290396924 + 31381059609 z. -/
def route1090 : Chain :=
  ⟨⟨76413428068114, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76413428068114 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 8097266 (mod 8388608): B = 76415391002386 (mod 79164837199872), clock 43, endpoint 272620575299 + 282429536481 z. -/
def route1091 : Chain :=
  ⟨⟨76415391002386, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76415391002386 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 8097307 (mod 8388608): B = 76415777926930 (mod 79164837199872), clock 43, endpoint 817865867090 + 847288609443 z. -/
def route1092 : Chain :=
  ⟨⟨76415777926930, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76415777926930 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 8097746 (mod 8388608): B = 76419920850706 (mod 79164837199872), clock 43, endpoint 272636736050 + 282429536481 z. -/
def route1093 : Chain :=
  ⟨⟨76419920850706, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76419920850706 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 8098169 (mod 8388608): B = 76423912779538 (mod 79164837199872), clock 43, endpoint 30294553079 + 31381059609 z. -/
def route1094 : Chain :=
  ⟨⟨76423912779538, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76423912779538 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 8098230 (mod 8388608): B = 76424488447762 (mod 79164837199872), clock 43, endpoint 272653031468 + 282429536481 z. -/
def route1095 : Chain :=
  ⟨⟨76424488447762, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76424488447762 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 8098491 (mod 8388608): B = 76426951552786 (mod 79164837199872), clock 43, endpoint 817985456624 + 847288609443 z. -/
def route1096 : Chain :=
  ⟨⟨76426951552786, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76426951552786 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 8098529 (mod 8388608): B = 76427310165778 (mod 79164837199872), clock 43, endpoint 90887699423 + 94143178827 z. -/
def route1097 : Chain :=
  ⟨⟨76427310165778, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76427310165778 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 8098585 (mod 8388608): B = 76427838648082 (mod 79164837199872), clock 43, endpoint 10098703100 + 10460353203 z. -/
def route1098 : Chain :=
  ⟨⟨76427838648082, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76427838648082 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 8098857 (mod 8388608): B = 76430405562130 (mod 79164837199872), clock 43, endpoint 272674141445 + 282429536481 z. -/
def route1099 : Chain :=
  ⟨⟨76430405562130, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76430405562130 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 8099215 (mod 8388608): B = 76433784074002 (mod 79164837199872), clock 43, endpoint 10099488692 + 10460353203 z. -/
def route1100 : Chain :=
  ⟨⟨76433784074002, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76433784074002 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 8099358 (mod 8388608): B = 76435133591314 (mod 79164837199872), clock 43, endpoint 2454219083015 + 2541865828329 z. -/
def route1101 : Chain :=
  ⟨⟨76435133591314, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76435133591314 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 8099703 (mod 8388608): B = 76438389419794 (mod 79164837199872), clock 43, endpoint 30300291641 + 31381059609 z. -/
def route1102 : Chain :=
  ⟨⟨76438389419794, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76438389419794 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 8099741 (mod 8388608): B = 76438748032786 (mod 79164837199872), clock 43, endpoint 30300433796 + 31381059609 z. -/
def route1103 : Chain :=
  ⟨⟨76438748032786, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76438748032786 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 8100041 (mod 8388608): B = 76441579187986 (mod 79164837199872), clock 43, endpoint 272714004623 + 282429536481 z. -/
def route1104 : Chain :=
  ⟨⟨76441579187986, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76441579187986 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 8100364 (mod 8388608): B = 76444627398418 (mod 79164837199872), clock 43, endpoint 272724879458 + 282429536481 z. -/
def route1105 : Chain :=
  ⟨⟨76444627398418, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76444627398418 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 8100562 (mod 8388608): B = 76446495960850 (mod 79164837199872), clock 43, endpoint 272731545767 + 282429536481 z. -/
def route1106 : Chain :=
  ⟨⟨76446495960850, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76446495960850 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 8101099 (mod 8388608): B = 76451563728658 (mod 79164837199872), clock 43, endpoint 272749625603 + 282429536481 z. -/
def route1107 : Chain :=
  ⟨⟨76451563728658, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76451563728658 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 8101379 (mod 8388608): B = 76454206140178 (mod 79164837199872), clock 43, endpoint 818277158117 + 847288609443 z. -/
def route1108 : Chain :=
  ⟨⟨76454206140178, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76454206140178 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 8101869 (mod 8388608): B = 76458830360338 (mod 79164837199872), clock 43, endpoint 90925183379 + 94143178827 z. -/
def route1109 : Chain :=
  ⟨⟨76458830360338, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76458830360338 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 8101966 (mod 8388608): B = 76459745767186 (mod 79164837199872), clock 43, endpoint 30308757329 + 31381059609 z. -/
def route1110 : Chain :=
  ⟨⟨76459745767186, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76459745767186 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 8102035 (mod 8388608): B = 76460396932882 (mod 79164837199872), clock 43, endpoint 272781139061 + 282429536481 z. -/
def route1111 : Chain :=
  ⟨⟨76460396932882, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76460396932882 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 8102590 (mod 8388608): B = 76465634570002 (mod 79164837199872), clock 43, endpoint 30311091659 + 31381059609 z. -/
def route1112 : Chain :=
  ⟨⟨76465634570002, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76465634570002 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 8102766 (mod 8388608): B = 76467295514386 (mod 79164837199872), clock 43, endpoint 272805750533 + 282429536481 z. -/
def route1113 : Chain :=
  ⟨⟨76467295514386, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76467295514386 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 8102900 (mod 8388608): B = 76468560097042 (mod 79164837199872), clock 43, endpoint 818430786224 + 847288609443 z. -/
def route1114 : Chain :=
  ⟨⟨76468560097042, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76468560097042 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 8103090 (mod 8388608): B = 76470353162002 (mod 79164837199872), clock 43, endpoint 90938886347 + 94143178827 z. -/
def route1115 : Chain :=
  ⟨⟨76470353162002, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76470353162002 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 8103294 (mod 8388608): B = 76472278347538 (mod 79164837199872), clock 43, endpoint 818470582067 + 847288609443 z. -/
def route1116 : Chain :=
  ⟨⟨76472278347538, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76472278347538 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 8103847 (mod 8388608): B = 76477497110290 (mod 79164837199872), clock 43, endpoint 30315793988 + 31381059609 z. -/
def route1117 : Chain :=
  ⟨⟨76477497110290, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76477497110290 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 8104228 (mod 8388608): B = 76481092677394 (mod 79164837199872), clock 43, endpoint 272854973477 + 282429536481 z. -/
def route1118 : Chain :=
  ⟨⟨76481092677394, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76481092677394 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 8104433 (mod 8388608): B = 76483027300114 (mod 79164837199872), clock 43, endpoint 30317986163 + 31381059609 z. -/
def route1119 : Chain :=
  ⟨⟨76483027300114, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76483027300114 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 8104758 (mod 8388608): B = 76486094384914 (mod 79164837199872), clock 43, endpoint 90957605879 + 94143178827 z. -/
def route1120 : Chain :=
  ⟨⟨76486094384914, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76486094384914 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 8104925 (mod 8388608): B = 76487670394642 (mod 79164837199872), clock 43, endpoint 272878440230 + 282429536481 z. -/
def route1121 : Chain :=
  ⟨⟨76487670394642, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76487670394642 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 8105471 (mod 8388608): B = 76492823097106 (mod 79164837199872), clock 43, endpoint 272896823081 + 282429536481 z. -/
def route1122 : Chain :=
  ⟨⟨76492823097106, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76492823097106 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 8105854 (mod 8388608): B = 76496437538578 (mod 79164837199872), clock 43, endpoint 818729154029 + 847288609443 z. -/
def route1123 : Chain :=
  ⟨⟨76496437538578, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76496437538578 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 8106139 (mod 8388608): B = 76499127136018 (mod 79164837199872), clock 43, endpoint 30324368162 + 31381059609 z. -/
def route1124 : Chain :=
  ⟨⟨76499127136018, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76499127136018 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 8106225 (mod 8388608): B = 76499938733842 (mod 79164837199872), clock 43, endpoint 90974069642 + 94143178827 z. -/
def route1125 : Chain :=
  ⟨⟨76499938733842, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76499938733842 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 8106273 (mod 8388608): B = 76500391718674 (mod 79164837199872), clock 43, endpoint 272923824998 + 282429536481 z. -/
def route1126 : Chain :=
  ⟨⟨76500391718674, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76500391718674 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 8106463 (mod 8388608): B = 76502184783634 (mod 79164837199872), clock 43, endpoint 30325580219 + 31381059609 z. -/
def route1127 : Chain :=
  ⟨⟨76502184783634, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76502184783634 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 8106967 (mod 8388608): B = 76506941124370 (mod 79164837199872), clock 43, endpoint 272947190744 + 282429536481 z. -/
def route1128 : Chain :=
  ⟨⟨76506941124370, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76506941124370 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 8107506 (mod 8388608): B = 76512027766546 (mod 79164837199872), clock 43, endpoint 818896013750 + 847288609443 z. -/
def route1129 : Chain :=
  ⟨⟨76512027766546, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76512027766546 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 8108066 (mod 8388608): B = 76517312589586 (mod 79164837199872), clock 43, endpoint 90994730708 + 94143178827 z. -/
def route1130 : Chain :=
  ⟨⟨76517312589586, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76517312589586 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 8108604 (mod 8388608): B = 76522389794578 (mod 79164837199872), clock 43, endpoint 819006916880 + 847288609443 z. -/
def route1131 : Chain :=
  ⟨⟨76522389794578, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76522389794578 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 8108622 (mod 8388608): B = 76522559663890 (mod 79164837199872), clock 43, endpoint 819008734970 + 847288609443 z. -/
def route1132 : Chain :=
  ⟨⟨76522559663890, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76522559663890 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 8109090 (mod 8388608): B = 76526976266002 (mod 79164837199872), clock 43, endpoint 2457168015458 + 2541865828329 z. -/
def route1133 : Chain :=
  ⟨⟨76526976266002, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76526976266002 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 8109102 (mod 8388608): B = 76527089512210 (mod 79164837199872), clock 43, endpoint 273019072403 + 282429536481 z. -/
def route1134 : Chain :=
  ⟨⟨76527089512210, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76527089512210 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 8109632 (mod 8388608): B = 76532091219730 (mod 79164837199872), clock 43, endpoint 91012305521 + 94143178827 z. -/
def route1135 : Chain :=
  ⟨⟨76532091219730, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76532091219730 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 8109737 (mod 8388608): B = 76533082124050 (mod 79164837199872), clock 43, endpoint 91013483909 + 94143178827 z. -/
def route1136 : Chain :=
  ⟨⟨76533082124050, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76533082124050 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 8110038 (mod 8388608): B = 76535922716434 (mod 79164837199872), clock 43, endpoint 30338953985 + 31381059609 z. -/
def route1137 : Chain :=
  ⟨⟨76535922716434, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76535922716434 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 8110190 (mod 8388608): B = 76537357168402 (mod 79164837199872), clock 43, endpoint 819167110292 + 847288609443 z. -/
def route1138 : Chain :=
  ⟨⟨76537357168402, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76537357168402 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 8110256 (mod 8388608): B = 76537980022546 (mod 79164837199872), clock 43, endpoint 819173776601 + 847288609443 z. -/
def route1139 : Chain :=
  ⟨⟨76537980022546, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76537980022546 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 8110275 (mod 8388608): B = 76538159329042 (mod 79164837199872), clock 43, endpoint 819175695689 + 847288609443 z. -/
def route1140 : Chain :=
  ⟨⟨76538159329042, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76538159329042 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 8110321 (mod 8388608): B = 76538593439506 (mod 79164837199872), clock 43, endpoint 30340012664 + 31381059609 z. -/
def route1141 : Chain :=
  ⟨⟨76538593439506, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76538593439506 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 8110643 (mod 8388608): B = 76541632212754 (mod 79164837199872), clock 43, endpoint 91023651713 + 94143178827 z. -/
def route1142 : Chain :=
  ⟨⟨76541632212754, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76541632212754 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 8110767 (mod 8388608): B = 76542802423570 (mod 79164837199872), clock 43, endpoint 10113893705 + 10460353203 z. -/
def route1143 : Chain :=
  ⟨⟨76542802423570, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76542802423570 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 8110769 (mod 8388608): B = 76542821297938 (mod 79164837199872), clock 43, endpoint 10113896198 + 10460353203 z. -/
def route1144 : Chain :=
  ⟨⟨76542821297938, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76542821297938 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 8110799 (mod 8388608): B = 76543104413458 (mod 79164837199872), clock 43, endpoint 273076207382 + 282429536481 z. -/
def route1145 : Chain :=
  ⟨⟨76543104413458, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76543104413458 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 8111466 (mod 8388608): B = 76549399015186 (mod 79164837199872), clock 43, endpoint 10114765337 + 10460353203 z. -/
def route1146 : Chain :=
  ⟨⟨76549399015186, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76549399015186 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 8111859 (mod 8388608): B = 76553107828498 (mod 79164837199872), clock 43, endpoint 819335687096 + 847288609443 z. -/
def route1147 : Chain :=
  ⟨⟨76553107828498, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76553107828498 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 8112699 (mod 8388608): B = 76561035063058 (mod 79164837199872), clock 43, endpoint 91046725670 + 94143178827 z. -/
def route1148 : Chain :=
  ⟨⟨76561035063058, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76561035063058 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 8113238 (mod 8388608): B = 76566121705234 (mod 79164837199872), clock 43, endpoint 819474972536 + 847288609443 z. -/
def route1149 : Chain :=
  ⟨⟨76566121705234, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76566121705234 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 8113385 (mod 8388608): B = 76567508971282 (mod 79164837199872), clock 43, endpoint 10117158275 + 10460353203 z. -/
def route1150 : Chain :=
  ⟨⟨76567508971282, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76567508971282 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 8114068 (mod 8388608): B = 76573954567954 (mod 79164837199872), clock 43, endpoint 273186268805 + 282429536481 z. -/
def route1151 : Chain :=
  ⟨⟨76573954567954, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76573954567954 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 8114776 (mod 8388608): B = 76580636094226 (mod 79164837199872), clock 43, endpoint 273210105908 + 282429536481 z. -/
def route1152 : Chain :=
  ⟨⟨76580636094226, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76580636094226 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 8115261 (mod 8388608): B = 76585213128466 (mod 79164837199872), clock 43, endpoint 30358492778 + 31381059609 z. -/
def route1153 : Chain :=
  ⟨⟨76585213128466, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76585213128466 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 8116489 (mod 8388608): B = 76596801990418 (mod 79164837199872), clock 43, endpoint 30363086621 + 31381059609 z. -/
def route1154 : Chain :=
  ⟨⟨76596801990418, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76596801990418 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 8116630 (mod 8388608): B = 76598132633362 (mod 79164837199872), clock 43, endpoint 91090842266 + 94143178827 z. -/
def route1155 : Chain :=
  ⟨⟨76598132633362, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76598132633362 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 8117539 (mod 8388608): B = 76606711033618 (mod 79164837199872), clock 43, endpoint 819909393635 + 847288609443 z. -/
def route1156 : Chain :=
  ⟨⟨76606711033618, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76606711033618 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 8117759 (mod 8388608): B = 76608787214098 (mod 79164837199872), clock 43, endpoint 273310538222 + 282429536481 z. -/
def route1157 : Chain :=
  ⟨⟨76608787214098, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76608787214098 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 8117978 (mod 8388608): B = 76610853957394 (mod 79164837199872), clock 43, endpoint 10122885614 + 10460353203 z. -/
def route1158 : Chain :=
  ⟨⟨76610853957394, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76610853957394 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 8118221 (mod 8388608): B = 76613147193106 (mod 79164837199872), clock 43, endpoint 30369565883 + 31381059609 z. -/
def route1159 : Chain :=
  ⟨⟨76613147193106, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76613147193106 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 8118305 (mod 8388608): B = 76613939916562 (mod 79164837199872), clock 43, endpoint 819986763215 + 847288609443 z. -/
def route1160 : Chain :=
  ⟨⟨76613939916562, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76613939916562 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 8118683 (mod 8388608): B = 76617507172114 (mod 79164837199872), clock 43, endpoint 91113882554 + 94143178827 z. -/
def route1161 : Chain :=
  ⟨⟨76617507172114, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76617507172114 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 8118727 (mod 8388608): B = 76617922408210 (mod 79164837199872), clock 43, endpoint 820029387188 + 847288609443 z. -/
def route1162 : Chain :=
  ⟨⟨76617922408210, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76617922408210 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 8119278 (mod 8388608): B = 76623122296594 (mod 79164837199872), clock 43, endpoint 91120560086 + 94143178827 z. -/
def route1163 : Chain :=
  ⟨⟨76623122296594, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76623122296594 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 8119762 (mod 8388608): B = 76627689893650 (mod 79164837199872), clock 43, endpoint 91125991892 + 94143178827 z. -/
def route1164 : Chain :=
  ⟨⟨76627689893650, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76627689893650 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 8120212 (mod 8388608): B = 76631936626450 (mod 79164837199872), clock 43, endpoint 820179379127 + 847288609443 z. -/
def route1165 : Chain :=
  ⟨⟨76631936626450, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76631936626450 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 8120320 (mod 8388608): B = 76632955842322 (mod 79164837199872), clock 43, endpoint 820190287631 + 847288609443 z. -/
def route1166 : Chain :=
  ⟨⟨76632955842322, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76632955842322 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 8120669 (mod 8388608): B = 76636249419538 (mod 79164837199872), clock 43, endpoint 91136170919 + 94143178827 z. -/
def route1167 : Chain :=
  ⟨⟨76636249419538, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76636249419538 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 8120879 (mod 8388608): B = 76638231228178 (mod 79164837199872), clock 43, endpoint 91138527695 + 94143178827 z. -/
def route1168 : Chain :=
  ⟨⟨76638231228178, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76638231228178 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 8120939 (mod 8388608): B = 76638797459218 (mod 79164837199872), clock 43, endpoint 30379733687 + 31381059609 z. -/
def route1169 : Chain :=
  ⟨⟨76638797459218, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76638797459218 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 8121438 (mod 8388608): B = 76643506614034 (mod 79164837199872), clock 43, endpoint 820303210856 + 847288609443 z. -/
def route1170 : Chain :=
  ⟨⟨76643506614034, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76643506614034 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 8121460 (mod 8388608): B = 76643714232082 (mod 79164837199872), clock 43, endpoint 273435144320 + 282429536481 z. -/
def route1171 : Chain :=
  ⟨⟨76643714232082, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76643714232082 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 8121808 (mod 8388608): B = 76646998372114 (mod 79164837199872), clock 43, endpoint 273446860862 + 282429536481 z. -/
def route1172 : Chain :=
  ⟨⟨76646998372114, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76646998372114 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 8122475 (mod 8388608): B = 76653292973842 (mod 79164837199872), clock 43, endpoint 820407952703 + 847288609443 z. -/
def route1173 : Chain :=
  ⟨⟨76653292973842, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76653292973842 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 8122642 (mod 8388608): B = 76654868983570 (mod 79164837199872), clock 43, endpoint 30386104463 + 31381059609 z. -/
def route1174 : Chain :=
  ⟨⟨76654868983570, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76654868983570 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 8122702 (mod 8388608): B = 76655435214610 (mod 79164837199872), clock 43, endpoint 273476960255 + 282429536481 z. -/
def route1175 : Chain :=
  ⟨⟨76655435214610, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76655435214610 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 8122989 (mod 8388608): B = 76658143686418 (mod 79164837199872), clock 43, endpoint 30387402560 + 31381059609 z. -/
def route1176 : Chain :=
  ⟨⟨76658143686418, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76658143686418 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 8123050 (mod 8388608): B = 76658719354642 (mod 79164837199872), clock 43, endpoint 2461398091175 + 2541865828329 z. -/
def route1177 : Chain :=
  ⟨⟨76658719354642, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76658719354642 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 8123224 (mod 8388608): B = 76660361424658 (mod 79164837199872), clock 43, endpoint 273494535068 + 282429536481 z. -/
def route1178 : Chain :=
  ⟨⟨76660361424658, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76660361424658 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 8123259 (mod 8388608): B = 76660691726098 (mod 79164837199872), clock 43, endpoint 273495713456 + 282429536481 z. -/
def route1179 : Chain :=
  ⟨⟨76660691726098, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76660691726098 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 8123404 (mod 8388608): B = 76662060117778 (mod 79164837199872), clock 43, endpoint 820501786043 + 847288609443 z. -/
def route1180 : Chain :=
  ⟨⟨76662060117778, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76662060117778 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 8124011 (mod 8388608): B = 76667788488466 (mod 79164837199872), clock 43, endpoint 91173677321 + 94143178827 z. -/
def route1181 : Chain :=
  ⟨⟨76667788488466, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76667788488466 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 8124473 (mod 8388608): B = 76672148467474 (mod 79164837199872), clock 43, endpoint 91178862227 + 94143178827 z. -/
def route1182 : Chain :=
  ⟨⟨76672148467474, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76672148467474 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 8124530 (mod 8388608): B = 76672686386962 (mod 79164837199872), clock 43, endpoint 820615517309 + 847288609443 z. -/
def route1183 : Chain :=
  ⟨⟨76672686386962, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76672686386962 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 8124767 (mod 8388608): B = 76674922999570 (mod 79164837199872), clock 43, endpoint 10131351302 + 10460353203 z. -/
def route1184 : Chain :=
  ⟨⟨76674922999570, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76674922999570 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 8124791 (mod 8388608): B = 76675149491986 (mod 79164837199872), clock 43, endpoint 273547293176 + 282429536481 z. -/
def route1185 : Chain :=
  ⟨⟨76675149491986, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76675149491986 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 8124884 (mod 8388608): B = 76676027150098 (mod 79164837199872), clock 43, endpoint 820651272959 + 847288609443 z. -/
def route1186 : Chain :=
  ⟨⟨76676027150098, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76676027150098 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 8124978 (mod 8388608): B = 76676914245394 (mod 79164837199872), clock 43, endpoint 30394843238 + 31381059609 z. -/
def route1187 : Chain :=
  ⟨⟨76676914245394, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76676914245394 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 8125090 (mod 8388608): B = 76677971210002 (mod 79164837199872), clock 43, endpoint 91185786659 + 94143178827 z. -/
def route1188 : Chain :=
  ⟨⟨76677971210002, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76677971210002 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 8125154 (mod 8388608): B = 76678575189778 (mod 79164837199872), clock 43, endpoint 273559514741 + 282429536481 z. -/
def route1189 : Chain :=
  ⟨⟨76678575189778, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76678575189778 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 8125367 (mod 8388608): B = 76680585309970 (mod 79164837199872), clock 43, endpoint 91188895358 + 94143178827 z. -/
def route1190 : Chain :=
  ⟨⟨76680585309970, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76680585309970 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 8125383 (mod 8388608): B = 76680736304914 (mod 79164837199872), clock 43, endpoint 273567224765 + 282429536481 z. -/
def route1191 : Chain :=
  ⟨⟨76680736304914, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76680736304914 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 8125750 (mod 8388608): B = 76684199751442 (mod 79164837199872), clock 43, endpoint 91193193668 + 94143178827 z. -/
def route1192 : Chain :=
  ⟨⟨76684199751442, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76684199751442 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 8125951 (mod 8388608): B = 76686096625426 (mod 79164837199872), clock 43, endpoint 273586348316 + 282429536481 z. -/
def route1193 : Chain :=
  ⟨⟨76686096625426, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76686096625426 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 8126306 (mod 8388608): B = 76689446825746 (mod 79164837199872), clock 43, endpoint 820794901610 + 847288609443 z. -/
def route1194 : Chain :=
  ⟨⟨76689446825746, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76689446825746 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 8126543 (mod 8388608): B = 76691683438354 (mod 79164837199872), clock 43, endpoint 10133565923 + 10460353203 z. -/
def route1195 : Chain :=
  ⟨⟨76691683438354, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76691683438354 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 8126739 (mod 8388608): B = 76693533126418 (mod 79164837199872), clock 43, endpoint 2462515909886 + 2541865828329 z. -/
def route1196 : Chain :=
  ⟨⟨76693533126418, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76693533126418 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 8126884 (mod 8388608): B = 76694901518098 (mod 79164837199872), clock 43, endpoint 820853282306 + 847288609443 z. -/
def route1197 : Chain :=
  ⟨⟨76694901518098, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76694901518098 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 8127738 (mod 8388608): B = 76702960873234 (mod 79164837199872), clock 43, endpoint 91215504479 + 94143178827 z. -/
def route1198 : Chain :=
  ⟨⟨76702960873234, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76702960873234 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 8128323 (mod 8388608): B = 76708481625874 (mod 79164837199872), clock 43, endpoint 820998628031 + 847288609443 z. -/
def route1199 : Chain :=
  ⟨⟨76708481625874, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76708481625874 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 8128330 (mod 8388608): B = 76708547686162 (mod 79164837199872), clock 43, endpoint 91222148342 + 94143178827 z. -/
def route1200 : Chain :=
  ⟨⟨76708547686162, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76708547686162 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 8128764 (mod 8388608): B = 76712643424018 (mod 79164837199872), clock 43, endpoint 821043171092 + 847288609443 z. -/
def route1201 : Chain :=
  ⟨⟨76712643424018, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76712643424018 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 8128813 (mod 8388608): B = 76713105846034 (mod 79164837199872), clock 43, endpoint 91227568925 + 94143178827 z. -/
def route1202 : Chain :=
  ⟨⟨76713105846034, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76713105846034 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 8129143 (mod 8388608): B = 76716220116754 (mod 79164837199872), clock 43, endpoint 821081451863 + 847288609443 z. -/
def route1203 : Chain :=
  ⟨⟨76716220116754, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76716220116754 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 8129172 (mod 8388608): B = 76716493795090 (mod 79164837199872), clock 43, endpoint 2463253142993 + 2541865828329 z. -/
def route1204 : Chain :=
  ⟨⟨76716493795090, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76716493795090 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 8129432 (mod 8388608): B = 76718947462930 (mod 79164837199872), clock 43, endpoint 273703547405 + 282429536481 z. -/
def route1205 : Chain :=
  ⟨⟨76718947462930, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76718947462930 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 8129478 (mod 8388608): B = 76719381573394 (mod 79164837199872), clock 43, endpoint 273705096143 + 282429536481 z. -/
def route1206 : Chain :=
  ⟨⟨76719381573394, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76719381573394 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 8129646 (mod 8388608): B = 76720967020306 (mod 79164837199872), clock 43, endpoint 821132257214 + 847288609443 z. -/
def route1207 : Chain :=
  ⟨⟨76720967020306, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76720967020306 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 8129998 (mod 8388608): B = 76724288909074 (mod 79164837199872), clock 43, endpoint 91240867874 + 94143178827 z. -/
def route1208 : Chain :=
  ⟨⟨76724288909074, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76724288909074 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 8130081 (mod 8388608): B = 76725072195346 (mod 79164837199872), clock 43, endpoint 2463528582740 + 2541865828329 z. -/
def route1209 : Chain :=
  ⟨⟨76725072195346, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76725072195346 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 8130090 (mod 8388608): B = 76725157130002 (mod 79164837199872), clock 43, endpoint 30413966789 + 31381059609 z. -/
def route1210 : Chain :=
  ⟨⟨76725157130002, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76725157130002 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 8130095 (mod 8388608): B = 76725204315922 (mod 79164837199872), clock 43, endpoint 10137995165 + 10460353203 z. -/
def route1211 : Chain :=
  ⟨⟨76725204315922, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76725204315922 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 8130450 (mod 8388608): B = 76728554516242 (mod 79164837199872), clock 43, endpoint 821213464979 + 847288609443 z. -/
def route1212 : Chain :=
  ⟨⟨76728554516242, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76728554516242 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 8130744 (mod 8388608): B = 76731329048338 (mod 79164837199872), clock 43, endpoint 273747720116 + 282429536481 z. -/
def route1213 : Chain :=
  ⟨⟨76731329048338, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76731329048338 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 8130748 (mod 8388608): B = 76731366797074 (mod 79164837199872), clock 43, endpoint 821243564363 + 847288609443 z. -/
def route1214 : Chain :=
  ⟨⟨76731366797074, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76731366797074 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 8130835 (mod 8388608): B = 76732187832082 (mod 79164837199872), clock 43, endpoint 2463757055309 + 2541865828329 z. -/
def route1215 : Chain :=
  ⟨⟨76732187832082, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76732187832082 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 8131475 (mod 8388608): B = 76738227629842 (mod 79164837199872), clock 43, endpoint 273772331588 + 282429536481 z. -/
def route1216 : Chain :=
  ⟨⟨76738227629842, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76738227629842 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 8132118 (mod 8388608): B = 76744295739154 (mod 79164837199872), clock 43, endpoint 821381940767 + 847288609443 z. -/
def route1217 : Chain :=
  ⟨⟨76744295739154, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76744295739154 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 8132748 (mod 8388608): B = 76750241165074 (mod 79164837199872), clock 43, endpoint 91271730413 + 94143178827 z. -/
def route1218 : Chain :=
  ⟨⟨76750241165074, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76750241165074 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 8133011 (mod 8388608): B = 76752723144466 (mod 79164837199872), clock 43, endpoint 821472137939 + 847288609443 z. -/
def route1219 : Chain :=
  ⟨⟨76752723144466, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76752723144466 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 8133408 (mod 8388608): B = 76756469706514 (mod 79164837199872), clock 43, endpoint 91279137422 + 94143178827 z. -/
def route1220 : Chain :=
  ⟨⟨76756469706514, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76756469706514 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 8133505 (mod 8388608): B = 76757385113362 (mod 79164837199872), clock 43, endpoint 30426742010 + 31381059609 z. -/
def route1221 : Chain :=
  ⟨⟨76757385113362, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76757385113362 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 8133622 (mod 8388608): B = 76758489263890 (mod 79164837199872), clock 43, endpoint 821533851794 + 847288609443 z. -/
def route1222 : Chain :=
  ⟨⟨76758489263890, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76758489263890 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 8134129 (mod 8388608): B = 76763273916178 (mod 79164837199872), clock 43, endpoint 30429076340 + 31381059609 z. -/
def route1223 : Chain :=
  ⟨⟨76763273916178, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76763273916178 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 8134887 (mod 8388608): B = 76770427301650 (mod 79164837199872), clock 43, endpoint 273887207570 + 282429536481 z. -/
def route1224 : Chain :=
  ⟨⟨76770427301650, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76770427301650 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 8135535 (mod 8388608): B = 76776542596882 (mod 79164837199872), clock 43, endpoint 91303008194 + 94143178827 z. -/
def route1225 : Chain :=
  ⟨⟨76776542596882, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76776542596882 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 8135698 (mod 8388608): B = 76778080857874 (mod 79164837199872), clock 43, endpoint 273914512499 + 282429536481 z. -/
def route1226 : Chain :=
  ⟨⟨76778080857874, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76778080857874 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 8136144 (mod 8388608): B = 76782289841938 (mod 79164837199872), clock 43, endpoint 821788585580 + 847288609443 z. -/
def route1227 : Chain :=
  ⟨⟨76782289841938, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76782289841938 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 8136193 (mod 8388608): B = 76782752263954 (mod 79164837199872), clock 43, endpoint 91310392757 + 94143178827 z. -/
def route1228 : Chain :=
  ⟨⟨76782752263954, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76782752263954 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 8137079 (mod 8388608): B = 76791113608978 (mod 79164837199872), clock 43, endpoint 273961008317 + 282429536481 z. -/
def route1229 : Chain :=
  ⟨⟨76791113608978, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76791113608978 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 8137447 (mod 8388608): B = 76794586492690 (mod 79164837199872), clock 43, endpoint 91324466075 + 94143178827 z. -/
def route1230 : Chain :=
  ⟨⟨76794586492690, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76794586492690 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 8137471 (mod 8388608): B = 76794812985106 (mod 79164837199872), clock 43, endpoint 30441578474 + 31381059609 z. -/
def route1231 : Chain :=
  ⟨⟨76794812985106, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76794812985106 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 8137726 (mod 8388608): B = 76797219467026 (mod 79164837199872), clock 43, endpoint 91327597220 + 94143178827 z. -/
def route1232 : Chain :=
  ⟨⟨76797219467026, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76797219467026 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 8137968 (mod 8388608): B = 76799503265554 (mod 79164837199872), clock 43, endpoint 91330313123 + 94143178827 z. -/
def route1233 : Chain :=
  ⟨⟨76799503265554, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76799503265554 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 8138127 (mod 8388608): B = 76801003777810 (mod 79164837199872), clock 43, endpoint 273996292619 + 282429536481 z. -/
def route1234 : Chain :=
  ⟨⟨76801003777810, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76801003777810 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 8138158 (mod 8388608): B = 76801296330514 (mod 79164837199872), clock 43, endpoint 273997336331 + 282429536481 z. -/
def route1235 : Chain :=
  ⟨⟨76801296330514, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76801296330514 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 8138164 (mod 8388608): B = 76801352953618 (mod 79164837199872), clock 43, endpoint 821992615019 + 847288609443 z. -/
def route1236 : Chain :=
  ⟨⟨76801352953618, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76801352953618 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 8138194 (mod 8388608): B = 76801636069138 (mod 79164837199872), clock 43, endpoint 273998548388 + 282429536481 z. -/
def route1237 : Chain :=
  ⟨⟨76801636069138, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76801636069138 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 8138802 (mod 8388608): B = 76807373877010 (mod 79164837199872), clock 43, endpoint 822057056003 + 847288609443 z. -/
def route1238 : Chain :=
  ⟨⟨76807373877010, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76807373877010 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 8138827 (mod 8388608): B = 76807609806610 (mod 79164837199872), clock 43, endpoint 30446651153 + 31381059609 z. -/
def route1239 : Chain :=
  ⟨⟨76807609806610, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76807609806610 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 8138841 (mod 8388608): B = 76807741927186 (mod 79164837199872), clock 43, endpoint 10148901176 + 10460353203 z. -/
def route1240 : Chain :=
  ⟨⟨76807741927186, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76807741927186 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 8138871 (mod 8388608): B = 76808025042706 (mod 79164837199872), clock 43, endpoint 822064025324 + 847288609443 z. -/
def route1241 : Chain :=
  ⟨⟨76808025042706, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76808025042706 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 8139186 (mod 8388608): B = 76810997755666 (mod 79164837199872), clock 43, endpoint 30447994142 + 31381059609 z. -/
def route1242 : Chain :=
  ⟨⟨76810997755666, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76810997755666 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 8139718 (mod 8388608): B = 76816018337554 (mod 79164837199872), clock 43, endpoint 822149576282 + 847288609443 z. -/
def route1243 : Chain :=
  ⟨⟨76816018337554, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76816018337554 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 8139817 (mod 8388608): B = 76816952618770 (mod 79164837199872), clock 43, endpoint 91351063973 + 94143178827 z. -/
def route1244 : Chain :=
  ⟨⟨76816952618770, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76816952618770 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 8140614 (mod 8388608): B = 76824474054418 (mod 79164837199872), clock 43, endpoint 91360008497 + 94143178827 z. -/
def route1245 : Chain :=
  ⟨⟨76824474054418, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76824474054418 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 8140739 (mod 8388608): B = 76825653702418 (mod 79164837199872), clock 43, endpoint 822252702053 + 847288609443 z. -/
def route1246 : Chain :=
  ⟨⟨76825653702418, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76825653702418 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 8140813 (mod 8388608): B = 76826352054034 (mod 79164837199872), clock 43, endpoint 30454080608 + 31381059609 z. -/
def route1247 : Chain :=
  ⟨⟨76826352054034, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76826352054034 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 8140850 (mod 8388608): B = 76826701229842 (mod 79164837199872), clock 43, endpoint 274087971191 + 282429536481 z. -/
def route1248 : Chain :=
  ⟨⟨76826701229842, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76826701229842 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 8140991 (mod 8388608): B = 76828031872786 (mod 79164837199872), clock 43, endpoint 30454746491 + 31381059609 z. -/
def route1249 : Chain :=
  ⟨⟨76828031872786, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76828031872786 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 8141500 (mod 8388608): B = 76832835399442 (mod 79164837199872), clock 43, endpoint 274109855537 + 282429536481 z. -/
def route1250 : Chain :=
  ⟨⟨76832835399442, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76832835399442 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 8141593 (mod 8388608): B = 76833713057554 (mod 79164837199872), clock 43, endpoint 91370995562 + 94143178827 z. -/
def route1251 : Chain :=
  ⟨⟨76833713057554, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76833713057554 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 8141903 (mod 8388608): B = 76836638584594 (mod 79164837199872), clock 43, endpoint 91374474611 + 94143178827 z. -/
def route1252 : Chain :=
  ⟨⟨76836638584594, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76836638584594 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 8141994 (mod 8388608): B = 76837497368338 (mod 79164837199872), clock 43, endpoint 274126487645 + 282429536481 z. -/
def route1253 : Chain :=
  ⟨⟨76837497368338, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76837497368338 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 8142169 (mod 8388608): B = 76839148875538 (mod 79164837199872), clock 43, endpoint 30459153287 + 31381059609 z. -/
def route1254 : Chain :=
  ⟨⟨76839148875538, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76839148875538 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 8142175 (mod 8388608): B = 76839205498642 (mod 79164837199872), clock 43, endpoint 30459175733 + 31381059609 z. -/
def route1255 : Chain :=
  ⟨⟨76839205498642, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76839205498642 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 8143008 (mod 8388608): B = 76847066672914 (mod 79164837199872), clock 43, endpoint 274160627219 + 282429536481 z. -/
def route1256 : Chain :=
  ⟨⟨76847066672914, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76847066672914 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 8143171 (mod 8388608): B = 76848604933906 (mod 79164837199872), clock 43, endpoint 274166115140 + 282429536481 z. -/
def route1257 : Chain :=
  ⟨⟨76848604933906, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76848604933906 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 8143945 (mod 8388608): B = 76855909314322 (mod 79164837199872), clock 43, endpoint 30465797150 + 31381059609 z. -/
def route1258 : Chain :=
  ⟨⟨76855909314322, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76855909314322 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 8144251 (mod 8388608): B = 76858797092626 (mod 79164837199872), clock 43, endpoint 274202476823 + 282429536481 z. -/
def route1259 : Chain :=
  ⟨⟨76858797092626, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76858797092626 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 8144772 (mod 8388608): B = 76863713865490 (mod 79164837199872), clock 43, endpoint 274220017967 + 282429536481 z. -/
def route1260 : Chain :=
  ⟨⟨76863713865490, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76863713865490 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 8144849 (mod 8388608): B = 76864440528658 (mod 79164837199872), clock 43, endpoint 30469178936 + 31381059609 z. -/
def route1261 : Chain :=
  ⟨⟨76864440528658, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76864440528658 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 8145033 (mod 8388608): B = 76866176970514 (mod 79164837199872), clock 43, endpoint 822686416121 + 847288609443 z. -/
def route1262 : Chain :=
  ⟨⟨76866176970514, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76866176970514 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 8145373 (mod 8388608): B = 76869385613074 (mod 79164837199872), clock 43, endpoint 10157046392 + 10460353203 z. -/
def route1263 : Chain :=
  ⟨⟨76869385613074, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76869385613074 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 8145524 (mod 8388608): B = 76870810627858 (mod 79164837199872), clock 43, endpoint 91415112158 + 94143178827 z. -/
def route1264 : Chain :=
  ⟨⟨76870810627858, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76870810627858 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 8146043 (mod 8388608): B = 76875708526354 (mod 79164837199872), clock 43, endpoint 822788430842 + 847288609443 z. -/
def route1265 : Chain :=
  ⟨⟨76875708526354, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76875708526354 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 8146603 (mod 8388608): B = 76880993349394 (mod 79164837199872), clock 43, endpoint 91427221496 + 94143178827 z. -/
def route1266 : Chain :=
  ⟨⟨76880993349394, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76880993349394 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 8146706 (mod 8388608): B = 76881965379346 (mod 79164837199872), clock 43, endpoint 91428377438 + 94143178827 z. -/
def route1267 : Chain :=
  ⟨⟨76881965379346, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76881965379346 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 8146800 (mod 8388608): B = 76882852474642 (mod 79164837199872), clock 43, endpoint 822864891377 + 847288609443 z. -/
def route1268 : Chain :=
  ⟨⟨76882852474642, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76882852474642 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 8146896 (mod 8388608): B = 76883758444306 (mod 79164837199872), clock 43, endpoint 274291529276 + 282429536481 z. -/
def route1269 : Chain :=
  ⟨⟨76883758444306, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76883758444306 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 8147106 (mod 8388608): B = 76885740252946 (mod 79164837199872), clock 43, endpoint 274298599604 + 282429536481 z. -/
def route1270 : Chain :=
  ⟨⟨76885740252946, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76885740252946 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 8147149 (mod 8388608): B = 76886146051858 (mod 79164837199872), clock 43, endpoint 10159261013 + 10460353203 z. -/
def route1271 : Chain :=
  ⟨⟨76886146051858, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76886146051858 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 8147160 (mod 8388608): B = 76886249860882 (mod 79164837199872), clock 43, endpoint 91433472563 + 94143178827 z. -/
def route1272 : Chain :=
  ⟨⟨76886249860882, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76886249860882 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 8147503 (mod 8388608): B = 76889486814994 (mod 79164837199872), clock 43, endpoint 30479107322 + 31381059609 z. -/
def route1273 : Chain :=
  ⟨⟨76889486814994, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76889486814994 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 8147504 (mod 8388608): B = 76889496252178 (mod 79164837199872), clock 43, endpoint 7406423988005 + 7625597484987 z. -/
def route1274 : Chain :=
  ⟨⟨76889496252178, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76889496252178 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 8147890 (mod 8388608): B = 76893139005202 (mod 79164837199872), clock 43, endpoint 91441665164 + 94143178827 z. -/
def route1275 : Chain :=
  ⟨⟨76893139005202, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76893139005202 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 8147940 (mod 8388608): B = 76893610864402 (mod 79164837199872), clock 43, endpoint 274326678902 + 282429536481 z. -/
def route1276 : Chain :=
  ⟨⟨76893610864402, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76893610864402 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 8147959 (mod 8388608): B = 76893790170898 (mod 79164837199872), clock 43, endpoint 91442439533 + 94143178827 z. -/
def route1277 : Chain :=
  ⟨⟨76893790170898, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76893790170898 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 8148672 (mod 8388608): B = 76900518883090 (mod 79164837199872), clock 43, endpoint 274351324043 + 282429536481 z. -/
def route1278 : Chain :=
  ⟨⟨76900518883090, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76900518883090 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 8148831 (mod 8388608): B = 76902019395346 (mod 79164837199872), clock 43, endpoint 91452225764 + 94143178827 z. -/
def route1279 : Chain :=
  ⟨⟨76902019395346, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76902019395346 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 8148898 (mod 8388608): B = 76902651686674 (mod 79164837199872), clock 43, endpoint 823076799185 + 847288609443 z. -/
def route1280 : Chain :=
  ⟨⟨76902651686674, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76902651686674 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 8149103 (mod 8388608): B = 76904586309394 (mod 79164837199872), clock 43, endpoint 3387232532 + 3486784401 z. -/
def route1281 : Chain :=
  ⟨⟨76904586309394, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76904586309394 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 8149143 (mod 8388608): B = 76904963796754 (mod 79164837199872), clock 43, endpoint 91455727259 + 94143178827 z. -/
def route1282 : Chain :=
  ⟨⟨76904963796754, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76904963796754 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 8149298 (mod 8388608): B = 76906426560274 (mod 79164837199872), clock 43, endpoint 274372400351 + 282429536481 z. -/
def route1283 : Chain :=
  ⟨⟨76906426560274, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76906426560274 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 8149384 (mod 8388608): B = 76907238158098 (mod 79164837199872), clock 43, endpoint 823125887453 + 847288609443 z. -/
def route1284 : Chain :=
  ⟨⟨76907238158098, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76907238158098 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 8149436 (mod 8388608): B = 76907728891666 (mod 79164837199872), clock 43, endpoint 2469393419087 + 2541865828329 z. -/
def route1285 : Chain :=
  ⟨⟨76907728891666, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76907728891666 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 8149456 (mod 8388608): B = 76907917635346 (mod 79164837199872), clock 43, endpoint 91459239977 + 94143178827 z. -/
def route1286 : Chain :=
  ⟨⟨76907917635346, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76907917635346 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 8149479 (mod 8388608): B = 76908134690578 (mod 79164837199872), clock 43, endpoint 10162166456 + 10460353203 z. -/
def route1287 : Chain :=
  ⟨⟨76908134690578, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76908134690578 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 8149492 (mod 8388608): B = 76908257373970 (mod 79164837199872), clock 43, endpoint 823136795957 + 847288609443 z. -/
def route1288 : Chain :=
  ⟨⟨76908257373970, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76908257373970 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 8149495 (mod 8388608): B = 76908285685522 (mod 79164837199872), clock 43, endpoint 274379032991 + 282429536481 z. -/
def route1289 : Chain :=
  ⟨⟨76908285685522, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76908285685522 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 8150016 (mod 8388608): B = 76913202458386 (mod 79164837199872), clock 43, endpoint 2469569167217 + 2541865828329 z. -/
def route1290 : Chain :=
  ⟨⟨76913202458386, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76913202458386 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 8150432 (mod 8388608): B = 76917128326930 (mod 79164837199872), clock 43, endpoint 91470193373 + 94143178827 z. -/
def route1291 : Chain :=
  ⟨⟨76917128326930, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76917128326930 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 8150672 (mod 8388608): B = 76919393251090 (mod 79164837199872), clock 43, endpoint 823255981472 + 847288609443 z. -/
def route1292 : Chain :=
  ⟨⟨76919393251090, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76919393251090 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 8150779 (mod 8388608): B = 76920403029778 (mod 79164837199872), clock 43, endpoint 91474087664 + 94143178827 z. -/
def route1293 : Chain :=
  ⟨⟨76920403029778, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76920403029778 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 8150896 (mod 8388608): B = 76921507180306 (mod 79164837199872), clock 43, endpoint 823278606518 + 847288609443 z. -/
def route1294 : Chain :=
  ⟨⟨76921507180306, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76921507180306 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 8151271 (mod 8388608): B = 76925046124306 (mod 79164837199872), clock 43, endpoint 274438827758 + 282429536481 z. -/
def route1295 : Chain :=
  ⟨⟨76925046124306, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76925046124306 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 8152039 (mod 8388608): B = 76932293881618 (mod 79164837199872), clock 43, endpoint 91488228320 + 94143178827 z. -/
def route1296 : Chain :=
  ⟨⟨76932293881618, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76932293881618 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 8152103 (mod 8388608): B = 76932897861394 (mod 79164837199872), clock 43, endpoint 91488946574 + 94143178827 z. -/
def route1297 : Chain :=
  ⟨⟨76932897861394, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76932897861394 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 8152192 (mod 8388608): B = 76933737770770 (mod 79164837199872), clock 43, endpoint 823409508575 + 847288609443 z. -/
def route1298 : Chain :=
  ⟨⟨76933737770770, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76933737770770 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 8152708 (mod 8388608): B = 76938607357714 (mod 79164837199872), clock 43, endpoint 22233463928615 + 22876792454961 z. -/
def route1299 : Chain :=
  ⟨⟨76938607357714, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76938607357714 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 8152972 (mod 8388608): B = 76941098774290 (mod 79164837199872), clock 43, endpoint 91498699136 + 94143178827 z. -/
def route1300 : Chain :=
  ⟨⟨76941098774290, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76941098774290 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 8153540 (mod 8388608): B = 76946459094802 (mod 79164837199872), clock 43, endpoint 2470636988621 + 2541865828329 z. -/
def route1301 : Chain :=
  ⟨⟨76946459094802, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76946459094802 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 8153930 (mod 8388608): B = 76950139596562 (mod 79164837199872), clock 43, endpoint 274528351568 + 282429536481 z. -/
def route1302 : Chain :=
  ⟨⟨76950139596562, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76950139596562 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 8153949 (mod 8388608): B = 76950318903058 (mod 79164837199872), clock 43, endpoint 91509663755 + 94143178827 z. -/
def route1303 : Chain :=
  ⟨⟨76950318903058, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76950318903058 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 8154172 (mod 8388608): B = 76952423395090 (mod 79164837199872), clock 43, endpoint 274536499277 + 282429536481 z. -/
def route1304 : Chain :=
  ⟨⟨76952423395090, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76952423395090 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 8154215 (mod 8388608): B = 76952829194002 (mod 79164837199872), clock 43, endpoint 10168072112 + 10460353203 z. -/
def route1305 : Chain :=
  ⟨⟨76952829194002, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76952829194002 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 8154366 (mod 8388608): B = 76954254208786 (mod 79164837199872), clock 43, endpoint 91514343638 + 94143178827 z. -/
def route1306 : Chain :=
  ⟨⟨76954254208786, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76954254208786 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 8155009 (mod 8388608): B = 76960322318098 (mod 79164837199872), clock 43, endpoint 274564679582 + 282429536481 z. -/
def route1307 : Chain :=
  ⟨⟨76960322318098, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76960322318098 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 8155355 (mod 8388608): B = 76963587583762 (mod 79164837199872), clock 43, endpoint 274576328786 + 282429536481 z. -/
def route1308 : Chain :=
  ⟨⟨76963587583762, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76963587583762 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 8155618 (mod 8388608): B = 76966069563154 (mod 79164837199872), clock 43, endpoint 91528394510 + 94143178827 z. -/
def route1309 : Chain :=
  ⟨⟨76966069563154, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76966069563154 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 8155678 (mod 8388608): B = 76966635794194 (mod 79164837199872), clock 43, endpoint 823761610865 + 847288609443 z. -/
def route1310 : Chain :=
  ⟨⟨76966635794194, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76966635794194 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 8155927 (mod 8388608): B = 76968985653010 (mod 79164837199872), clock 43, endpoint 274595587010 + 282429536481 z. -/
def route1311 : Chain :=
  ⟨⟨76968985653010, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76968985653010 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 8155958 (mod 8388608): B = 76969278205714 (mod 79164837199872), clock 43, endpoint 274596630725 + 282429536481 z. -/
def route1312 : Chain :=
  ⟨⟨76969278205714, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76969278205714 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 8156142 (mod 8388608): B = 76971014647570 (mod 79164837199872), clock 43, endpoint 91534275227 + 94143178827 z. -/
def route1313 : Chain :=
  ⟨⟨76971014647570, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76971014647570 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 8156210 (mod 8388608): B = 76971656376082 (mod 79164837199872), clock 43, endpoint 91535038373 + 94143178827 z. -/
def route1314 : Chain :=
  ⟨⟨76971656376082, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76971656376082 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 8156278 (mod 8388608): B = 76972298104594 (mod 79164837199872), clock 43, endpoint 30511933841 + 31381059609 z. -/
def route1315 : Chain :=
  ⟨⟨76972298104594, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76972298104594 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 8156632 (mod 8388608): B = 76975638867730 (mod 79164837199872), clock 43, endpoint 91539774371 + 94143178827 z. -/
def route1316 : Chain :=
  ⟨⟨76975638867730, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76975638867730 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 8156685 (mod 8388608): B = 76976139038482 (mod 79164837199872), clock 43, endpoint 3390384044 + 3486784401 z. -/
def route1317 : Chain :=
  ⟨⟨76976139038482, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76976139038482 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 8156956 (mod 8388608): B = 76978696515346 (mod 79164837199872), clock 43, endpoint 274630231613 + 282429536481 z. -/
def route1318 : Chain :=
  ⟨⟨76978696515346, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76978696515346 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 8157409 (mod 8388608): B = 76982971559698 (mod 79164837199872), clock 43, endpoint 274645483319 + 282429536481 z. -/
def route1319 : Chain :=
  ⟨⟨76982971559698, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76982971559698 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 8157915 (mod 8388608): B = 76987746774802 (mod 79164837199872), clock 43, endpoint 91554173147 + 94143178827 z. -/
def route1320 : Chain :=
  ⟨⟨76987746774802, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76987746774802 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 8157985 (mod 8388608): B = 76988407377682 (mod 79164837199872), clock 43, endpoint 91554958739 + 94143178827 z. -/
def route1321 : Chain :=
  ⟨⟨76988407377682, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76988407377682 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 8158195 (mod 8388608): B = 76990389186322 (mod 79164837199872), clock 43, endpoint 91557315515 + 94143178827 z. -/
def route1322 : Chain :=
  ⟨⟨76990389186322, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76990389186322 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 8158322 (mod 8388608): B = 76991587708690 (mod 79164837199872), clock 43, endpoint 30519580268 + 31381059609 z. -/
def route1323 : Chain :=
  ⟨⟨76991587708690, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76991587708690 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 8158472 (mod 8388608): B = 76993003286290 (mod 79164837199872), clock 43, endpoint 91560424214 + 94143178827 z. -/
def route1324 : Chain :=
  ⟨⟨76993003286290, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76993003286290 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 8158662 (mod 8388608): B = 76994796351250 (mod 79164837199872), clock 43, endpoint 274687669604 + 282429536481 z. -/
def route1325 : Chain :=
  ⟨⟨76994796351250, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76994796351250 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 8158822 (mod 8388608): B = 76996306300690 (mod 79164837199872), clock 43, endpoint 91564352174 + 94143178827 z. -/
def route1326 : Chain :=
  ⟨⟨76996306300690, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76996306300690 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 8159265 (mod 8388608): B = 77000486973202 (mod 79164837199872), clock 43, endpoint 274707971543 + 282429536481 z. -/
def route1327 : Chain :=
  ⟨⟨77000486973202, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77000486973202 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 8159277 (mod 8388608): B = 77000600219410 (mod 79164837199872), clock 43, endpoint 91569458522 + 94143178827 z. -/
def route1328 : Chain :=
  ⟨⟨77000600219410, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77000600219410 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 8159378 (mod 8388608): B = 77001553374994 (mod 79164837199872), clock 43, endpoint 91570592018 + 94143178827 z. -/
def route1329 : Chain :=
  ⟨⟨77001553374994, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77001553374994 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 8159818 (mod 8388608): B = 77005705735954 (mod 79164837199872), clock 43, endpoint 30525176675 + 31381059609 z. -/
def route1330 : Chain :=
  ⟨⟨77005705735954, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77005705735954 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 8160039 (mod 8388608): B = 77007791353618 (mod 79164837199872), clock 43, endpoint 91578010250 + 94143178827 z. -/
def route1331 : Chain :=
  ⟨⟨77007791353618, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77007791353618 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 8160113 (mod 8388608): B = 77008489705234 (mod 79164837199872), clock 43, endpoint 274736522198 + 282429536481 z. -/
def route1332 : Chain :=
  ⟨⟨77008489705234, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77008489705234 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 8160728 (mod 8388608): B = 77014293573394 (mod 79164837199872), clock 43, endpoint 30528580907 + 31381059609 z. -/
def route1333 : Chain :=
  ⟨⟨77014293573394, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77014293573394 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 8161066 (mod 8388608): B = 77017483341586 (mod 79164837199872), clock 43, endpoint 274768608017 + 282429536481 z. -/
def route1334 : Chain :=
  ⟨⟨77017483341586, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77017483341586 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 8161839 (mod 8388608): B = 77024778284818 (mod 79164837199872), clock 43, endpoint 30532737062 + 31381059609 z. -/
def route1335 : Chain :=
  ⟨⟨77024778284818, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77024778284818 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 8161949 (mod 8388608): B = 77025816375058 (mod 79164837199872), clock 43, endpoint 10177716188 + 10460353203 z. -/
def route1336 : Chain :=
  ⟨⟨77025816375058, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77025816375058 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 8162255 (mod 8388608): B = 77028704153362 (mod 79164837199872), clock 43, endpoint 10178097761 + 10460353203 z. -/
def route1337 : Chain :=
  ⟨⟨77028704153362, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77028704153362 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 8162302 (mod 8388608): B = 77029147701010 (mod 79164837199872), clock 43, endpoint 91603407314 + 94143178827 z. -/
def route1338 : Chain :=
  ⟨⟨77029147701010, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77029147701010 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 8162527 (mod 8388608): B = 77031271067410 (mod 79164837199872), clock 43, endpoint 274817797292 + 282429536481 z. -/
def route1339 : Chain :=
  ⟨⟨77031271067410, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77031271067410 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 8162859 (mod 8388608): B = 77034404212498 (mod 79164837199872), clock 43, endpoint 91609658381 + 94143178827 z. -/
def route1340 : Chain :=
  ⟨⟨77034404212498, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77034404212498 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 8163048 (mod 8388608): B = 77036187840274 (mod 79164837199872), clock 43, endpoint 274835338436 + 282429536481 z. -/
def route1341 : Chain :=
  ⟨⟨77036187840274, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77036187840274 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 8163106 (mod 8388608): B = 77036735196946 (mod 79164837199872), clock 43, endpoint 91612430399 + 94143178827 z. -/
def route1342 : Chain :=
  ⟨⟨77036735196946, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77036735196946 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 8163164 (mod 8388608): B = 77037282553618 (mod 79164837199872), clock 43, endpoint 274839243950 + 282429536481 z. -/
def route1343 : Chain :=
  ⟨⟨77037282553618, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77037282553618 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 8164232 (mod 8388608): B = 77047361466130 (mod 79164837199872), clock 43, endpoint 274875201614 + 282429536481 z. -/
def route1344 : Chain :=
  ⟨⟨77047361466130, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77047361466130 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 8164365 (mod 8388608): B = 77048616611602 (mod 79164837199872), clock 43, endpoint 30542186612 + 31381059609 z. -/
def route1345 : Chain :=
  ⟨⟨77048616611602, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77048616611602 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 8165148 (mod 8388608): B = 77056005926674 (mod 79164837199872), clock 43, endpoint 274906041707 + 282429536481 z. -/
def route1346 : Chain :=
  ⟨⟨77056005926674, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77056005926674 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 8165601 (mod 8388608): B = 77060280971026 (mod 79164837199872), clock 43, endpoint 274921293413 + 282429536481 z. -/
def route1347 : Chain :=
  ⟨⟨77060280971026, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77060280971026 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 8166050 (mod 8388608): B = 77064518266642 (mod 79164837199872), clock 43, endpoint 30548490050 + 31381059609 z. -/
def route1348 : Chain :=
  ⟨⟨77064518266642, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77064518266642 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 8166429 (mod 8388608): B = 77068094959378 (mod 79164837199872), clock 43, endpoint 274949170706 + 282429536481 z. -/
def route1349 : Chain :=
  ⟨⟨77068094959378, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77068094959378 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 8166471 (mod 8388608): B = 77068491321106 (mod 79164837199872), clock 43, endpoint 274950584768 + 282429536481 z. -/
def route1350 : Chain :=
  ⟨⟨77068491321106, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77068491321106 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 8166525 (mod 8388608): B = 77069000929042 (mod 79164837199872), clock 43, endpoint 91650800951 + 94143178827 z. -/
def route1351 : Chain :=
  ⟨⟨77069000929042, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77069000929042 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 8166537 (mod 8388608): B = 77069114175250 (mod 79164837199872), clock 43, endpoint 30550311875 + 31381059609 z. -/
def route1352 : Chain :=
  ⟨⟨77069114175250, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77069114175250 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 8166642 (mod 8388608): B = 77070105079570 (mod 79164837199872), clock 43, endpoint 30550704671 + 31381059609 z. -/
def route1353 : Chain :=
  ⟨⟨77070105079570, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77070105079570 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 8166843 (mod 8388608): B = 77072001953554 (mod 79164837199872), clock 43, endpoint 274963109348 + 282429536481 z. -/
def route1354 : Chain :=
  ⟨⟨77072001953554, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77072001953554 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 8166912 (mod 8388608): B = 77072653119250 (mod 79164837199872), clock 43, endpoint 274965432455 + 282429536481 z. -/
def route1355 : Chain :=
  ⟨⟨77072653119250, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77072653119250 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 8167193 (mod 8388608): B = 77075304967954 (mod 79164837199872), clock 43, endpoint 274974893228 + 282429536481 z. -/
def route1356 : Chain :=
  ⟨⟨77075304967954, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77075304967954 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 8167234 (mod 8388608): B = 77075691892498 (mod 79164837199872), clock 43, endpoint 30552919292 + 31381059609 z. -/
def route1357 : Chain :=
  ⟨⟨77075691892498, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77075691892498 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 8167312 (mod 8388608): B = 77076427992850 (mod 79164837199872), clock 43, endpoint 824936699234 + 847288609443 z. -/
def route1358 : Chain :=
  ⟨⟨77076427992850, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77076427992850 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 8167517 (mod 8388608): B = 77078362615570 (mod 79164837199872), clock 43, endpoint 30553977971 + 31381059609 z. -/
def route1359 : Chain :=
  ⟨⟨77078362615570, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77078362615570 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 8167527 (mod 8388608): B = 77078456987410 (mod 79164837199872), clock 43, endpoint 91662046139 + 94143178827 z. -/
def route1360 : Chain :=
  ⟨⟨77078456987410, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77078456987410 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 8167585 (mod 8388608): B = 77079004344082 (mod 79164837199872), clock 43, endpoint 274988091170 + 282429536481 z. -/
def route1361 : Chain :=
  ⟨⟨77079004344082, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77079004344082 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 8168141 (mod 8388608): B = 77084251418386 (mod 79164837199872), clock 43, endpoint 30556312301 + 31381059609 z. -/
def route1362 : Chain :=
  ⟨⟨77084251418386, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77084251418386 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 8168414 (mod 8388608): B = 77086827769618 (mod 79164837199872), clock 43, endpoint 825048006383 + 847288609443 z. -/
def route1363 : Chain :=
  ⟨⟨77086827769618, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77086827769618 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 8169488 (mod 8388608): B = 77096963305234 (mod 79164837199872), clock 43, endpoint 275052161801 + 282429536481 z. -/
def route1364 : Chain :=
  ⟨⟨77096963305234, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77096963305234 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 8169524 (mod 8388608): B = 77097303043858 (mod 79164837199872), clock 43, endpoint 825160121570 + 847288609443 z. -/
def route1365 : Chain :=
  ⟨⟨77097303043858, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77097303043858 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 8169604 (mod 8388608): B = 77098058018578 (mod 79164837199872), clock 43, endpoint 275056067315 + 282429536481 z. -/
def route1366 : Chain :=
  ⟨⟨77098058018578, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77098058018578 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 8170656 (mod 8388608): B = 77107985936146 (mod 79164837199872), clock 43, endpoint 91697162096 + 94143178827 z. -/
def route1367 : Chain :=
  ⟨⟨77107985936146, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77107985936146 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 8170958 (mod 8388608): B = 77110835965714 (mod 79164837199872), clock 43, endpoint 30566850455 + 31381059609 z. -/
def route1368 : Chain :=
  ⟨⟨77110835965714, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77110835965714 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 8171054 (mod 8388608): B = 77111741935378 (mod 79164837199872), clock 43, endpoint 2475943976162 + 2541865828329 z. -/
def route1369 : Chain :=
  ⟨⟨77111741935378, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77111741935378 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 8171136 (mod 8388608): B = 77112515784466 (mod 79164837199872), clock 43, endpoint 275107647035 + 282429536481 z. -/
def route1370 : Chain :=
  ⟨⟨77112515784466, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77112515784466 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 8171655 (mod 8388608): B = 77117413682962 (mod 79164837199872), clock 43, endpoint 30569457872 + 31381059609 z. -/
def route1371 : Chain :=
  ⟨⟨77117413682962, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77117413682962 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 8171736 (mod 8388608): B = 77118178094866 (mod 79164837199872), clock 43, endpoint 91709282657 + 94143178827 z. -/
def route1372 : Chain :=
  ⟨⟨77118178094866, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77118178094866 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 8171856 (mod 8388608): B = 77119310556946 (mod 79164837199872), clock 43, endpoint 275131888157 + 282429536481 z. -/
def route1373 : Chain :=
  ⟨⟨77119310556946, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77119310556946 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 8172641 (mod 8388608): B = 77126718746386 (mod 79164837199872), clock 43, endpoint 91719439238 + 94143178827 z. -/
def route1374 : Chain :=
  ⟨⟨77126718746386, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77126718746386 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 8172760 (mod 8388608): B = 77127841771282 (mod 79164837199872), clock 43, endpoint 2476460918081 + 2541865828329 z. -/
def route1375 : Chain :=
  ⟨⟨77127841771282, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77127841771282 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 8172769 (mod 8388608): B = 77127926705938 (mod 79164837199872), clock 43, endpoint 30573625250 + 31381059609 z. -/
def route1376 : Chain :=
  ⟨⟨77127926705938, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77127926705938 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 8173407 (mod 8388608): B = 77133947629330 (mod 79164837199872), clock 43, endpoint 91728035858 + 94143178827 z. -/
def route1377 : Chain :=
  ⟨⟨77133947629330, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77133947629330 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 8173632 (mod 8388608): B = 77136070995730 (mod 79164837199872), clock 43, endpoint 275191682924 + 282429536481 z. -/
def route1378 : Chain :=
  ⟨⟨77136070995730, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77136070995730 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 8173708 (mod 8388608): B = 77136788221714 (mod 79164837199872), clock 43, endpoint 30577137968 + 31381059609 z. -/
def route1379 : Chain :=
  ⟨⟨77136788221714, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77136788221714 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 8173714 (mod 8388608): B = 77136844844818 (mod 79164837199872), clock 43, endpoint 30577160414 + 31381059609 z. -/
def route1380 : Chain :=
  ⟨⟨77136844844818, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77136844844818 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 8173863 (mod 8388608): B = 77138250985234 (mod 79164837199872), clock 43, endpoint 275199460283 + 282429536481 z. -/
def route1381 : Chain :=
  ⟨⟨77138250985234, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77138250985234 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 8173991 (mod 8388608): B = 77139458944786 (mod 79164837199872), clock 43, endpoint 30578196647 + 31381059609 z. -/
def route1382 : Chain :=
  ⟨⟨77139458944786, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77139458944786 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 8174106 (mod 8388608): B = 77140544220946 (mod 79164837199872), clock 43, endpoint 91735880555 + 94143178827 z. -/
def route1383 : Chain :=
  ⟨⟨77140544220946, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77140544220946 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 8174199 (mod 8388608): B = 77141421879058 (mod 79164837199872), clock 43, endpoint 275210772806 + 282429536481 z. -/
def route1384 : Chain :=
  ⟨⟨77141421879058, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77141421879058 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 8174416 (mod 8388608): B = 77143469747986 (mod 79164837199872), clock 43, endpoint 91739359604 + 94143178827 z. -/
def route1385 : Chain :=
  ⟨⟨77143469747986, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77143469747986 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 8174418 (mod 8388608): B = 77143488622354 (mod 79164837199872), clock 43, endpoint 91739382050 + 94143178827 z. -/
def route1386 : Chain :=
  ⟨⟨77143488622354, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77143488622354 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 8174439 (mod 8388608): B = 77143686803218 (mod 79164837199872), clock 43, endpoint 10193290859 + 10460353203 z. -/
def route1387 : Chain :=
  ⟨⟨77143686803218, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77143686803218 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 8174595 (mod 8388608): B = 77145159003922 (mod 79164837199872), clock 43, endpoint 825672316268 + 847288609443 z. -/
def route1388 : Chain :=
  ⟨⟨77145159003922, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77145159003922 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 8174694 (mod 8388608): B = 77146093285138 (mod 79164837199872), clock 43, endpoint 91742479526 + 94143178827 z. -/
def route1389 : Chain :=
  ⟨⟨77146093285138, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77146093285138 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 8175287 (mod 8388608): B = 77151689535250 (mod 79164837199872), clock 43, endpoint 91749134612 + 94143178827 z. -/
def route1390 : Chain :=
  ⟨⟨77151689535250, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77151689535250 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 8175694 (mod 8388608): B = 77155530469138 (mod 79164837199872), clock 43, endpoint 30584567423 + 31381059609 z. -/
def route1391 : Chain :=
  ⟨⟨77155530469138, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77155530469138 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 8176541 (mod 8388608): B = 77163523763986 (mod 79164837199872), clock 43, endpoint 91763207930 + 94143178827 z. -/
def route1392 : Chain :=
  ⟨⟨77163523763986, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77163523763986 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 8176713 (mod 8388608): B = 77165146959634 (mod 79164837199872), clock 43, endpoint 825886244171 + 847288609443 z. -/
def route1393 : Chain :=
  ⟨⟨77165146959634, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77165146959634 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 8177758 (mod 8388608): B = 77175008816914 (mod 79164837199872), clock 43, endpoint 91776866006 + 94143178827 z. -/
def route1394 : Chain :=
  ⟨⟨77175008816914, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77175008816914 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 8178284 (mod 8388608): B = 77179972775698 (mod 79164837199872), clock 43, endpoint 275348307503 + 282429536481 z. -/
def route1395 : Chain :=
  ⟨⟨77179972775698, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77179972775698 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 8178506 (mod 8388608): B = 77182067830546 (mod 79164837199872), clock 43, endpoint 275355781850 + 282429536481 z. -/
def route1396 : Chain :=
  ⟨⟨77182067830546, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77182067830546 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 8178899 (mod 8388608): B = 77185776643858 (mod 79164837199872), clock 43, endpoint 30596557052 + 31381059609 z. -/
def route1397 : Chain :=
  ⟨⟨77185776643858, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77185776643858 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 8179131 (mod 8388608): B = 77187966070546 (mod 79164837199872), clock 43, endpoint 275376824489 + 282429536481 z. -/
def route1398 : Chain :=
  ⟨⟨77187966070546, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77187966070546 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 8179243 (mod 8388608): B = 77189023035154 (mod 79164837199872), clock 43, endpoint 30597843926 + 31381059609 z. -/
def route1399 : Chain :=
  ⟨⟨77189023035154, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77189023035154 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 8179359 (mod 8388608): B = 77190117748498 (mod 79164837199872), clock 43, endpoint 91794833615 + 94143178827 z. -/
def route1400 : Chain :=
  ⟨⟨77190117748498, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77190117748498 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 8179606 (mod 8388608): B = 77192448732946 (mod 79164837199872), clock 43, endpoint 91797605633 + 94143178827 z. -/
def route1401 : Chain :=
  ⟨⟨77192448732946, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77192448732946 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 8179734 (mod 8388608): B = 77193656692498 (mod 79164837199872), clock 43, endpoint 275397126428 + 282429536481 z. -/
def route1402 : Chain :=
  ⟨⟨77193656692498, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77193656692498 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 8179747 (mod 8388608): B = 77193779375890 (mod 79164837199872), clock 43, endpoint 826192692344 + 847288609443 z. -/
def route1403 : Chain :=
  ⟨⟨77193779375890, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77193779375890 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 8180303 (mod 8388608): B = 77199026450194 (mod 79164837199872), clock 43, endpoint 91805427884 + 94143178827 z. -/
def route1404 : Chain :=
  ⟨⟨77199026450194, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77199026450194 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 8181742 (mod 8388608): B = 77212606557970 (mod 79164837199872), clock 43, endpoint 275464732223 + 282429536481 z. -/
def route1405 : Chain :=
  ⟨⟨77212606557970, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77212606557970 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 8181975 (mod 8388608): B = 77214805421842 (mod 79164837199872), clock 43, endpoint 826417730756 + 847288609443 z. -/
def route1406 : Chain :=
  ⟨⟨77214805421842, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77214805421842 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 8182074 (mod 8388608): B = 77215739703058 (mod 79164837199872), clock 43, endpoint 91825303358 + 94143178827 z. -/
def route1407 : Chain :=
  ⟨⟨77215739703058, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77215739703058 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 8182241 (mod 8388608): B = 77217315712786 (mod 79164837199872), clock 43, endpoint 275481532667 + 282429536481 z. -/
def route1408 : Chain :=
  ⟨⟨77217315712786, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77217315712786 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 8182644 (mod 8388608): B = 77221118897938 (mod 79164837199872), clock 43, endpoint 826485302882 + 847288609443 z. -/
def route1409 : Chain :=
  ⟨⟨77221118897938, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77221118897938 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 8182986 (mod 8388608): B = 77224346414866 (mod 79164837199872), clock 43, endpoint 91835538500 + 94143178827 z. -/
def route1410 : Chain :=
  ⟨⟨77224346414866, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77224346414866 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 8183111 (mod 8388608): B = 77225526062866 (mod 79164837199872), clock 43, endpoint 275510824022 + 282429536481 z. -/
def route1411 : Chain :=
  ⟨⟨77225526062866, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77225526062866 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 8183425 (mod 8388608): B = 77228489338642 (mod 79164837199872), clock 43, endpoint 30613488428 + 31381059609 z. -/
def route1412 : Chain :=
  ⟨⟨77228489338642, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77228489338642 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 8183734 (mod 8388608): B = 77231405428498 (mod 79164837199872), clock 43, endpoint 30614644370 + 31381059609 z. -/
def route1413 : Chain :=
  ⟨⟨77231405428498, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77231405428498 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 8184144 (mod 8388608): B = 77235274673938 (mod 79164837199872), clock 43, endpoint 275545603298 + 282429536481 z. -/
def route1414 : Chain :=
  ⟨⟨77235274673938, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77235274673938 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 8184196 (mod 8388608): B = 77235765407506 (mod 79164837199872), clock 43, endpoint 826642062137 + 847288609443 z. -/
def route1415 : Chain :=
  ⟨⟨77235765407506, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77235765407506 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 8184199 (mod 8388608): B = 77235793719058 (mod 79164837199872), clock 43, endpoint 91849151684 + 94143178827 z. -/
def route1416 : Chain :=
  ⟨⟨77235793719058, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77235793719058 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 8184303 (mod 8388608): B = 77236775186194 (mod 79164837199872), clock 43, endpoint 30616772951 + 31381059609 z. -/
def route1417 : Chain :=
  ⟨⟨77236775186194, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77236775186194 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 8184304 (mod 8388608): B = 77236784623378 (mod 79164837199872), clock 43, endpoint 91850330072 + 94143178827 z. -/
def route1418 : Chain :=
  ⟨⟨77236784623378, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77236784623378 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 8184409 (mod 8388608): B = 77237775527698 (mod 79164837199872), clock 43, endpoint 826663576142 + 847288609443 z. -/
def route1419 : Chain :=
  ⟨⟨77237775527698, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77237775527698 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 8184822 (mod 8388608): B = 77241673084690 (mod 79164837199872), clock 43, endpoint 826705291061 + 847288609443 z. -/
def route1420 : Chain :=
  ⟨⟨77241673084690, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77241673084690 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 8184964 (mod 8388608): B = 77243013164818 (mod 79164837199872), clock 43, endpoint 2480158901171 + 2541865828329 z. -/
def route1421 : Chain :=
  ⟨⟨77243013164818, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77243013164818 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 8185275 (mod 8388608): B = 77245948129042 (mod 79164837199872), clock 43, endpoint 826751046179 + 847288609443 z. -/
def route1422 : Chain :=
  ⟨⟨77245948129042, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77245948129042 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 8185988 (mod 8388608): B = 77252676841234 (mod 79164837199872), clock 43, endpoint 2480469187529 + 2541865828329 z. -/
def route1423 : Chain :=
  ⟨⟨77252676841234, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77252676841234 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 8186145 (mod 8388608): B = 77254158479122 (mod 79164837199872), clock 43, endpoint 826838920244 + 847288609443 z. -/
def route1424 : Chain :=
  ⟨⟨77254158479122, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77254158479122 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 8186344 (mod 8388608): B = 77256036478738 (mod 79164837199872), clock 43, endpoint 2480577060518 + 2541865828329 z. -/
def route1425 : Chain :=
  ⟨⟨77256036478738, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77256036478738 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 8186385 (mod 8388608): B = 77256423403282 (mod 79164837199872), clock 43, endpoint 30624561533 + 31381059609 z. -/
def route1426 : Chain :=
  ⟨⟨77256423403282, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77256423403282 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 8186977 (mod 8388608): B = 77262010216210 (mod 79164837199872), clock 43, endpoint 30626776154 + 31381059609 z. -/
def route1427 : Chain :=
  ⟨⟨77262010216210, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77262010216210 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 8187181 (mod 8388608): B = 77263935401746 (mod 79164837199872), clock 43, endpoint 30627539300 + 31381059609 z. -/
def route1428 : Chain :=
  ⟨⟨77263935401746, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77263935401746 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 8187576 (mod 8388608): B = 77267663089426 (mod 79164837199872), clock 43, endpoint 91887050882 + 94143178827 z. -/
def route1429 : Chain :=
  ⟨⟨77267663089426, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77267663089426 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 8187961 (mod 8388608): B = 77271296405266 (mod 79164837199872), clock 43, endpoint 91891371638 + 94143178827 z. -/
def route1430 : Chain :=
  ⟨⟨77271296405266, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77271296405266 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 8188824 (mod 8388608): B = 77279440695058 (mod 79164837199872), clock 43, endpoint 275703170588 + 282429536481 z. -/
def route1431 : Chain :=
  ⟨⟨77279440695058, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77279440695058 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 8189540 (mod 8388608): B = 77286197718802 (mod 79164837199872), clock 43, endpoint 275727277037 + 282429536481 z. -/
def route1432 : Chain :=
  ⟨⟨77286197718802, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77286197718802 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 8189714 (mod 8388608): B = 77287839788818 (mod 79164837199872), clock 43, endpoint 275733135308 + 282429536481 z. -/
def route1433 : Chain :=
  ⟨⟨77287839788818, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77287839788818 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 8189748 (mod 8388608): B = 77288160653074 (mod 79164837199872), clock 43, endpoint 275734280027 + 282429536481 z. -/
def route1434 : Chain :=
  ⟨⟨77288160653074, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77288160653074 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 8189789 (mod 8388608): B = 77288547577618 (mod 79164837199872), clock 43, endpoint 827206981274 + 847288609443 z. -/
def route1435 : Chain :=
  ⟨⟨77288547577618, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77288547577618 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 8189931 (mod 8388608): B = 77289887657746 (mod 79164837199872), clock 43, endpoint 30637826813 + 31381059609 z. -/
def route1436 : Chain :=
  ⟨⟨77289887657746, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77289887657746 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 8189934 (mod 8388608): B = 77289915969298 (mod 79164837199872), clock 43, endpoint 275740542317 + 282429536481 z. -/
def route1437 : Chain :=
  ⟨⟨77289915969298, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77289915969298 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 8190237 (mod 8388608): B = 77292775436050 (mod 79164837199872), clock 43, endpoint 275750743790 + 282429536481 z. -/
def route1438 : Chain :=
  ⟨⟨77292775436050, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77292775436050 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 8190523 (mod 8388608): B = 77295474470674 (mod 79164837199872), clock 43, endpoint 30640041434 + 31381059609 z. -/
def route1439 : Chain :=
  ⟨⟨77295474470674, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77295474470674 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 8190638 (mod 8388608): B = 77296559746834 (mod 79164837199872), clock 43, endpoint 91921414916 + 94143178827 z. -/
def route1440 : Chain :=
  ⟨⟨77296559746834, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77296559746834 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 8190724 (mod 8388608): B = 77297371344658 (mod 79164837199872), clock 43, endpoint 275767140215 + 282429536481 z. -/
def route1441 : Chain :=
  ⟨⟨77297371344658, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77297371344658 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 8190839 (mod 8388608): B = 77298456620818 (mod 79164837199872), clock 43, endpoint 275771012060 + 282429536481 z. -/
def route1442 : Chain :=
  ⟨⟨77298456620818, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77298456620818 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 8190921 (mod 8388608): B = 77299230469906 (mod 79164837199872), clock 43, endpoint 91924590953 + 94143178827 z. -/
def route1443 : Chain :=
  ⟨⟨77299230469906, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77299230469906 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 8190959 (mod 8388608): B = 77299589082898 (mod 79164837199872), clock 43, endpoint 91925017418 + 94143178827 z. -/
def route1444 : Chain :=
  ⟨⟨77299589082898, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77299589082898 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 8191088 (mod 8388608): B = 77300806479634 (mod 79164837199872), clock 43, endpoint 827338186343 + 847288609443 z. -/
def route1445 : Chain :=
  ⟨⟨77300806479634, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77300806479634 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 8191510 (mod 8388608): B = 77304788971282 (mod 79164837199872), clock 43, endpoint 91931201147 + 94143178827 z. -/
def route1446 : Chain :=
  ⟨⟨77304788971282, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77304788971282 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 8191590 (mod 8388608): B = 77305543946002 (mod 79164837199872), clock 43, endpoint 91932098966 + 94143178827 z. -/
def route1447 : Chain :=
  ⟨⟨77305543946002, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77305543946002 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 8191744 (mod 8388608): B = 77306997272338 (mod 79164837199872), clock 43, endpoint 275801481803 + 282429536481 z. -/
def route1448 : Chain :=
  ⟨⟨77306997272338, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77306997272338 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 8191769 (mod 8388608): B = 77307233201938 (mod 79164837199872), clock 43, endpoint 275802323510 + 282429536481 z. -/
def route1449 : Chain :=
  ⟨⟨77307233201938, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77307233201938 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 8192100 (mod 8388608): B = 77310356909842 (mod 79164837199872), clock 43, endpoint 91937822564 + 94143178827 z. -/
def route1450 : Chain :=
  ⟨⟨77310356909842, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77310356909842 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 8192153 (mod 8388608): B = 77310857080594 (mod 79164837199872), clock 43, endpoint 275815252109 + 282429536481 z. -/
def route1451 : Chain :=
  ⟨⟨77310857080594, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77310857080594 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 8192252 (mod 8388608): B = 77311791361810 (mod 79164837199872), clock 43, endpoint 827455755782 + 847288609443 z. -/
def route1452 : Chain :=
  ⟨⟨77311791361810, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77311791361810 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 8192786 (mod 8388608): B = 77316830818066 (mod 79164837199872), clock 43, endpoint 30648507122 + 31381059609 z. -/
def route1453 : Chain :=
  ⟨⟨77316830818066, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77316830818066 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 8192797 (mod 8388608): B = 77316934627090 (mod 79164837199872), clock 43, endpoint 91945644815 + 94143178827 z. -/
def route1454 : Chain :=
  ⟨⟨77316934627090, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77316934627090 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 8193102 (mod 8388608): B = 77319812968210 (mod 79164837199872), clock 43, endpoint 275847203252 + 282429536481 z. -/
def route1455 : Chain :=
  ⟨⟨77319812968210, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77319812968210 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 8193265 (mod 8388608): B = 77321351229202 (mod 79164837199872), clock 43, endpoint 275852691173 + 282429536481 z. -/
def route1456 : Chain :=
  ⟨⟨77321351229202, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77321351229202 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 8193490 (mod 8388608): B = 77323474595602 (mod 79164837199872), clock 43, endpoint 7448227196114 + 7625597484987 z. -/
def route1457 : Chain :=
  ⟨⟨77323474595602, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77323474595602 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 8194082 (mod 8388608): B = 77329061408530 (mod 79164837199872), clock 43, endpoint 7448765349017 + 7625597484987 z. -/
def route1458 : Chain :=
  ⟨⟨77329061408530, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77329061408530 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 8194430 (mod 8388608): B = 77332345548562 (mod 79164837199872), clock 43, endpoint 827675743961 + 847288609443 z. -/
def route1459 : Chain :=
  ⟨⟨77332345548562, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77332345548562 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 8194542 (mod 8388608): B = 77333402513170 (mod 79164837199872), clock 43, endpoint 827687056484 + 847288609443 z. -/
def route1460 : Chain :=
  ⟨⟨77333402513170, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77333402513170 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 8194921 (mod 8388608): B = 77336979205906 (mod 79164837199872), clock 43, endpoint 30656493974 + 31381059609 z. -/
def route1461 : Chain :=
  ⟨⟨77336979205906, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77336979205906 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 8195105 (mod 8388608): B = 77338715647762 (mod 79164837199872), clock 43, endpoint 2483231766344 + 2541865828329 z. -/
def route1462 : Chain :=
  ⟨⟨77338715647762, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77338715647762 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 8195184 (mod 8388608): B = 77339461185298 (mod 79164837199872), clock 43, endpoint 827751901484 + 847288609443 z. -/
def route1463 : Chain :=
  ⟨⟨77339461185298, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77339461185298 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 8195250 (mod 8388608): B = 77340084039442 (mod 79164837199872), clock 43, endpoint 275919522599 + 282429536481 z. -/
def route1464 : Chain :=
  ⟨⟨77340084039442, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77340084039442 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 8195256 (mod 8388608): B = 77340140662546 (mod 79164837199872), clock 43, endpoint 30657747179 + 31381059609 z. -/
def route1465 : Chain :=
  ⟨⟨77340140662546, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77340140662546 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 8195282 (mod 8388608): B = 77340386029330 (mod 79164837199872), clock 43, endpoint 827761799942 + 847288609443 z. -/
def route1466 : Chain :=
  ⟨⟨77340386029330, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77340386029330 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 8195442 (mod 8388608): B = 77341895978770 (mod 79164837199872), clock 43, endpoint 91975328966 + 94143178827 z. -/
def route1467 : Chain :=
  ⟨⟨77341895978770, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77341895978770 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 8195771 (mod 8388608): B = 77345000812306 (mod 79164837199872), clock 43, endpoint 275937063743 + 282429536481 z. -/
def route1468 : Chain :=
  ⟨⟨77345000812306, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77345000812306 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 8196676 (mod 8388608): B = 77353541463826 (mod 79164837199872), clock 43, endpoint 275967533486 + 282429536481 z. -/
def route1469 : Chain :=
  ⟨⟨77353541463826, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77353541463826 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 8196697 (mod 8388608): B = 77353739644690 (mod 79164837199872), clock 43, endpoint 30663137837 + 31381059609 z. -/
def route1470 : Chain :=
  ⟨⟨77353739644690, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77353739644690 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 8197010 (mod 8388608): B = 77356693483282 (mod 79164837199872), clock 43, endpoint 91992926225 + 94143178827 z. -/
def route1471 : Chain :=
  ⟨⟨77356693483282, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77356693483282 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 8197042 (mod 8388608): B = 77356995473170 (mod 79164837199872), clock 43, endpoint 827939568170 + 847288609443 z. -/
def route1472 : Chain :=
  ⟨⟨77356995473170, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77356995473170 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 8197175 (mod 8388608): B = 77358250618642 (mod 79164837199872), clock 43, endpoint 30664925993 + 31381059609 z. -/
def route1473 : Chain :=
  ⟨⟨77358250618642, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77358250618642 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 8197180 (mod 8388608): B = 77358297804562 (mod 79164837199872), clock 43, endpoint 827953506812 + 847288609443 z. -/
def route1474 : Chain :=
  ⟨⟨77358297804562, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77358297804562 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 8197406 (mod 8388608): B = 77360430608146 (mod 79164837199872), clock 43, endpoint 2483929001603 + 2541865828329 z. -/
def route1475 : Chain :=
  ⟨⟨77360430608146, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77360430608146 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 8197490 (mod 8388608): B = 77361223331602 (mod 79164837199872), clock 43, endpoint 30666104381 + 31381059609 z. -/
def route1476 : Chain :=
  ⟨⟨77361223331602, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77361223331602 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 8197602 (mod 8388608): B = 77362280296210 (mod 79164837199872), clock 43, endpoint 91999570088 + 94143178827 z. -/
def route1477 : Chain :=
  ⟨⟨77362280296210, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77362280296210 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 8197952 (mod 8388608): B = 77365583310610 (mod 79164837199872), clock 43, endpoint 276010494140 + 282429536481 z. -/
def route1478 : Chain :=
  ⟨⟨77365583310610, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77365583310610 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 8198032 (mod 8388608): B = 77366338285330 (mod 79164837199872), clock 43, endpoint 828039562793 + 847288609443 z. -/
def route1479 : Chain :=
  ⟨⟨77366338285330, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77366338285330 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 8198254 (mod 8388608): B = 77368433340178 (mod 79164837199872), clock 43, endpoint 276020661944 + 282429536481 z. -/
def route1480 : Chain :=
  ⟨⟨77368433340178, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77368433340178 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 8198425 (mod 8388608): B = 77370047098642 (mod 79164837199872), clock 43, endpoint 10223200712 + 10460353203 z. -/
def route1481 : Chain :=
  ⟨⟨77370047098642, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77370047098642 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 8198557 (mod 8388608): B = 77371292806930 (mod 79164837199872), clock 43, endpoint 276030863417 + 282429536481 z. -/
def route1482 : Chain :=
  ⟨⟨77371292806930, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77371292806930 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 8198784 (mod 8388608): B = 77373435047698 (mod 79164837199872), clock 43, endpoint 92012835368 + 94143178827 z. -/
def route1483 : Chain :=
  ⟨⟨77373435047698, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77373435047698 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 8198958 (mod 8388608): B = 77375077117714 (mod 79164837199872), clock 43, endpoint 92014788125 + 94143178827 z. -/
def route1484 : Chain :=
  ⟨⟨77375077117714, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77375077117714 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 8199310 (mod 8388608): B = 77378399006482 (mod 79164837199872), clock 43, endpoint 276056215589 + 282429536481 z. -/
def route1485 : Chain :=
  ⟨⟨77378399006482, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77378399006482 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 8199410 (mod 8388608): B = 77379342724882 (mod 79164837199872), clock 43, endpoint 828178747238 + 847288609443 z. -/
def route1486 : Chain :=
  ⟨⟨77379342724882, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77379342724882 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 8199443 (mod 8388608): B = 77379654151954 (mod 79164837199872), clock 43, endpoint 828182080388 + 847288609443 z. -/
def route1487 : Chain :=
  ⟨⟨77379654151954, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77379654151954 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 8199566 (mod 8388608): B = 77380814925586 (mod 79164837199872), clock 43, endpoint 276064834655 + 282429536481 z. -/
def route1488 : Chain :=
  ⟨⟨77380814925586, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77380814925586 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 8199658 (mod 8388608): B = 77381683146514 (mod 79164837199872), clock 43, endpoint 92022644045 + 94143178827 z. -/
def route1489 : Chain :=
  ⟨⟨77381683146514, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77381683146514 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 8199725 (mod 8388608): B = 77382315437842 (mod 79164837199872), clock 43, endpoint 92023395968 + 94143178827 z. -/
def route1490 : Chain :=
  ⟨⟨77382315437842, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77382315437842 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 8199863 (mod 8388608): B = 77383617769234 (mod 79164837199872), clock 43, endpoint 92024944706 + 94143178827 z. -/
def route1491 : Chain :=
  ⟨⟨77383617769234, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77383617769234 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 8200158 (mod 8388608): B = 77386401738514 (mod 79164837199872), clock 43, endpoint 828254298728 + 847288609443 z. -/
def route1492 : Chain :=
  ⟨⟨77386401738514, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77386401738514 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 8200750 (mod 8388608): B = 77391988551442 (mod 79164837199872), clock 43, endpoint 276104697833 + 282429536481 z. -/
def route1493 : Chain :=
  ⟨⟨77391988551442, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77391988551442 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 8200839 (mod 8388608): B = 77392828460818 (mod 79164837199872), clock 43, endpoint 92035898102 + 94143178827 z. -/
def route1494 : Chain :=
  ⟨⟨77392828460818, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77392828460818 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 8200876 (mod 8388608): B = 77393177636626 (mod 79164837199872), clock 43, endpoint 276108940028 + 282429536481 z. -/
def route1495 : Chain :=
  ⟨⟨77393177636626, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77393177636626 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 8201117 (mod 8388608): B = 77395451997970 (mod 79164837199872), clock 43, endpoint 92039018024 + 94143178827 z. -/
def route1496 : Chain :=
  ⟨⟨77395451997970, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77395451997970 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 8201453 (mod 8388608): B = 77398622891794 (mod 79164837199872), clock 43, endpoint 30680929622 + 31381059609 z. -/
def route1497 : Chain :=
  ⟨⟨77398622891794, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77398622891794 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 8201530 (mod 8388608): B = 77399349554962 (mod 79164837199872), clock 43, endpoint 276130959047 + 282429536481 z. -/
def route1498 : Chain :=
  ⟨⟨77399349554962, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77399349554962 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 8201534 (mod 8388608): B = 77399387303698 (mod 79164837199872), clock 43, endpoint 92043697907 + 94143178827 z. -/
def route1499 : Chain :=
  ⟨⟨77399387303698, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77399387303698 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 8201577 (mod 8388608): B = 77399793102610 (mod 79164837199872), clock 43, endpoint 92044180487 + 94143178827 z. -/
def route1500 : Chain :=
  ⟨⟨77399793102610, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77399793102610 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 8201641 (mod 8388608): B = 77400397082386 (mod 79164837199872), clock 43, endpoint 92044898741 + 94143178827 z. -/
def route1501 : Chain :=
  ⟨⟨77400397082386, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77400397082386 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 8201828 (mod 8388608): B = 77402161835794 (mod 79164837199872), clock 43, endpoint 276140992178 + 282429536481 z. -/
def route1502 : Chain :=
  ⟨⟨77402161835794, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77402161835794 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 8202026 (mod 8388608): B = 77404030398226 (mod 79164837199872), clock 43, endpoint 92049219497 + 94143178827 z. -/
def route1503 : Chain :=
  ⟨⟨77404030398226, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77404030398226 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 8202056 (mod 8388608): B = 77404313513746 (mod 79164837199872), clock 43, endpoint 92049556178 + 94143178827 z. -/
def route1504 : Chain :=
  ⟨⟨77404313513746, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77404313513746 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 8202497 (mod 8388608): B = 77408475311890 (mod 79164837199872), clock 43, endpoint 30684835136 + 31381059609 z. -/
def route1505 : Chain :=
  ⟨⟨77408475311890, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77408475311890 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 8202511 (mod 8388608): B = 77408607432466 (mod 79164837199872), clock 43, endpoint 10228295837 + 10460353203 z. -/
def route1506 : Chain :=
  ⟨⟨77408607432466, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77408607432466 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 8202564 (mod 8388608): B = 77409107603218 (mod 79164837199872), clock 43, endpoint 828497315972 + 847288609443 z. -/
def route1507 : Chain :=
  ⟨⟨77409107603218, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77409107603218 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 8202671 (mod 8388608): B = 77410117381906 (mod 79164837199872), clock 43, endpoint 3409498451 + 3486784401 z. -/
def route1508 : Chain :=
  ⟨⟨77410117381906, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77410117381906 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 8202679 (mod 8388608): B = 77410192879378 (mod 79164837199872), clock 43, endpoint 276169643837 + 282429536481 z. -/
def route1509 : Chain :=
  ⟨⟨77410192879378, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77410192879378 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 8202750 (mod 8388608): B = 77410862919442 (mod 79164837199872), clock 43, endpoint 828516102842 + 847288609443 z. -/
def route1510 : Chain :=
  ⟨⟨77410862919442, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77410862919442 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 8203047 (mod 8388608): B = 77413665763090 (mod 79164837199872), clock 43, endpoint 276182033744 + 282429536481 z. -/
def route1511 : Chain :=
  ⟨⟨77413665763090, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77413665763090 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 8203191 (mod 8388608): B = 77415024717586 (mod 79164837199872), clock 43, endpoint 828560645903 + 847288609443 z. -/
def route1512 : Chain :=
  ⟨⟨77415024717586, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77415024717586 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 8203487 (mod 8388608): B = 77417818124050 (mod 79164837199872), clock 43, endpoint 92065615922 + 94143178827 z. -/
def route1513 : Chain :=
  ⟨⟨77417818124050, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77417818124050 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 8203516 (mod 8388608): B = 77418091802386 (mod 79164837199872), clock 43, endpoint 828593472422 + 847288609443 z. -/
def route1514 : Chain :=
  ⟨⟨77418091802386, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77418091802386 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 8203539 (mod 8388608): B = 77418308857618 (mod 79164837199872), clock 43, endpoint 828595795529 + 847288609443 z. -/
def route1515 : Chain :=
  ⟨⟨77418308857618, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77418308857618 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 8204264 (mod 8388608): B = 77425150816018 (mod 79164837199872), clock 43, endpoint 2486007071750 + 2541865828329 z. -/
def route1516 : Chain :=
  ⟨⟨77425150816018, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77425150816018 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 8204439 (mod 8388608): B = 77426802323218 (mod 79164837199872), clock 43, endpoint 276228899912 + 282429536481 z. -/
def route1517 : Chain :=
  ⟨⟨77426802323218, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77426802323218 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 8205839 (mod 8388608): B = 77440014380818 (mod 79164837199872), clock 43, endpoint 30697337270 + 31381059609 z. -/
def route1518 : Chain :=
  ⟨⟨77440014380818, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77440014380818 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 8206025 (mod 8388608): B = 77441769697042 (mod 79164837199872), clock 43, endpoint 92094099239 + 94143178827 z. -/
def route1519 : Chain :=
  ⟨⟨77441769697042, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77441769697042 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 8206049 (mod 8388608): B = 77441996189458 (mod 79164837199872), clock 43, endpoint 30698122862 + 31381059609 z. -/
def route1520 : Chain :=
  ⟨⟨77441996189458, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77441996189458 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 8206076 (mod 8388608): B = 77442250993426 (mod 79164837199872), clock 43, endpoint 828852044384 + 847288609443 z. -/
def route1521 : Chain :=
  ⟨⟨77442250993426, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77442250993426 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 8206140 (mod 8388608): B = 77442854973202 (mod 79164837199872), clock 43, endpoint 2486575526048 + 2541865828329 z. -/
def route1522 : Chain :=
  ⟨⟨77442854973202, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77442854973202 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 8206338 (mod 8388608): B = 77444723535634 (mod 79164837199872), clock 43, endpoint 92097611957 + 94143178827 z. -/
def route1523 : Chain :=
  ⟨⟨77444723535634, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77444723535634 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 8206718 (mod 8388608): B = 77448309665554 (mod 79164837199872), clock 43, endpoint 7460252004458 + 7625597484987 z. -/
def route1524 : Chain :=
  ⟨⟨77448309665554, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77448309665554 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 8206881 (mod 8388608): B = 77449847926546 (mod 79164837199872), clock 43, endpoint 828933353147 + 847288609443 z. -/
def route1525 : Chain :=
  ⟨⟨77449847926546, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77449847926546 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 8207190 (mod 8388608): B = 77452764016402 (mod 79164837199872), clock 43, endpoint 828964563590 + 847288609443 z. -/
def route1526 : Chain :=
  ⟨⟨77452764016402, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77452764016402 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 8207407 (mod 8388608): B = 77454811885330 (mod 79164837199872), clock 43, endpoint 3411467003 + 3486784401 z. -/
def route1527 : Chain :=
  ⟨⟨77454811885330, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77454811885330 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 8207560 (mod 8388608): B = 77456255774482 (mod 79164837199872), clock 43, endpoint 276333978440 + 282429536481 z. -/
def route1528 : Chain :=
  ⟨⟨77456255774482, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77456255774482 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 8207615 (mod 8388608): B = 77456774819602 (mod 79164837199872), clock 43, endpoint 30703981133 + 31381059609 z. -/
def route1529 : Chain :=
  ⟨⟨77456774819602, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77456774819602 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 8207972 (mod 8388608): B = 77460143894290 (mod 79164837199872), clock 43, endpoint 829043549246 + 847288609443 z. -/
def route1530 : Chain :=
  ⟨⟨77460143894290, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77460143894290 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 8208009 (mod 8388608): B = 77460493070098 (mod 79164837199872), clock 43, endpoint 92116365158 + 94143178827 z. -/
def route1531 : Chain :=
  ⟨⟨77460493070098, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77460493070098 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 8208061 (mod 8388608): B = 77460983803666 (mod 79164837199872), clock 43, endpoint 276350846222 + 282429536481 z. -/
def route1532 : Chain :=
  ⟨⟨77460983803666, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77460983803666 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 8208137 (mod 8388608): B = 77461701029650 (mod 79164837199872), clock 43, endpoint 30705933890 + 31381059609 z. -/
def route1533 : Chain :=
  ⟨⟨77461701029650, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77461701029650 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 8208368 (mod 8388608): B = 77463881019154 (mod 79164837199872), clock 43, endpoint 2487250641284 + 2541865828329 z. -/
def route1534 : Chain :=
  ⟨⟨77463881019154, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77463881019154 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 8208384 (mod 8388608): B = 77464032014098 (mod 79164837199872), clock 43, endpoint 276361721057 + 282429536481 z. -/
def route1535 : Chain :=
  ⟨⟨77464032014098, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77464032014098 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 8208605 (mod 8388608): B = 77466117631762 (mod 79164837199872), clock 43, endpoint 92123053913 + 94143178827 z. -/
def route1536 : Chain :=
  ⟨⟨77466117631762, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77466117631762 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 8208652 (mod 8388608): B = 77466561179410 (mod 79164837199872), clock 43, endpoint 829112232422 + 847288609443 z. -/
def route1537 : Chain :=
  ⟨⟨77466561179410, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77466561179410 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 8208670 (mod 8388608): B = 77466731048722 (mod 79164837199872), clock 43, endpoint 92123783390 + 94143178827 z. -/
def route1538 : Chain :=
  ⟨⟨77466731048722, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77466731048722 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 8208775 (mod 8388608): B = 77467721953042 (mod 79164837199872), clock 43, endpoint 92124961778 + 94143178827 z. -/
def route1539 : Chain :=
  ⟨⟨77467721953042, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77467721953042 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 8209115 (mod 8388608): B = 77470930595602 (mod 79164837199872), clock 43, endpoint 276386332529 + 282429536481 z. -/
def route1540 : Chain :=
  ⟨⟨77470930595602, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77470930595602 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 8209359 (mod 8388608): B = 77473233268498 (mod 79164837199872), clock 43, endpoint 30710505287 + 31381059609 z. -/
def route1541 : Chain :=
  ⟨⟨77473233268498, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77473233268498 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 8209428 (mod 8388608): B = 77473884434194 (mod 79164837199872), clock 43, endpoint 276396870683 + 282429536481 z. -/
def route1542 : Chain :=
  ⟨⟨77473884434194, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77473884434194 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 8209703 (mod 8388608): B = 77476479659794 (mod 79164837199872), clock 43, endpoint 30711792161 + 31381059609 z. -/
def route1543 : Chain :=
  ⟨⟨77476479659794, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77476479659794 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 8210047 (mod 8388608): B = 77479726051090 (mod 79164837199872), clock 43, endpoint 276417711317 + 282429536481 z. -/
def route1544 : Chain :=
  ⟨⟨77479726051090, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77479726051090 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 8210273 (mod 8388608): B = 77481858854674 (mod 79164837199872), clock 43, endpoint 92141773445 + 94143178827 z. -/
def route1545 : Chain :=
  ⟨⟨77481858854674, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77481858854674 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 8210304 (mod 8388608): B = 77482151407378 (mod 79164837199872), clock 43, endpoint 829279092143 + 847288609443 z. -/
def route1546 : Chain :=
  ⟨⟨77482151407378, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77482151407378 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 8210391 (mod 8388608): B = 77482972442386 (mod 79164837199872), clock 43, endpoint 2487863638649 + 2541865828329 z. -/
def route1547 : Chain :=
  ⟨⟨77482972442386, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77482972442386 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 8210446 (mod 8388608): B = 77483491487506 (mod 79164837199872), clock 43, endpoint 92143714979 + 94143178827 z. -/
def route1548 : Chain :=
  ⟨⟨77483491487506, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77483491487506 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 8210625 (mod 8388608): B = 77485180743442 (mod 79164837199872), clock 43, endpoint 829311514643 + 847288609443 z. -/
def route1549 : Chain :=
  ⟨⟨77485180743442, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77485180743442 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 8210639 (mod 8388608): B = 77485312864018 (mod 79164837199872), clock 43, endpoint 276437642906 + 282429536481 z. -/
def route1550 : Chain :=
  ⟨⟨77485312864018, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77485312864018 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 8210670 (mod 8388608): B = 77485605416722 (mod 79164837199872), clock 43, endpoint 276438686618 + 282429536481 z. -/
def route1551 : Chain :=
  ⟨⟨77485605416722, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77485605416722 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 8210747 (mod 8388608): B = 77486332079890 (mod 79164837199872), clock 43, endpoint 30715697675 + 31381059609 z. -/
def route1552 : Chain :=
  ⟨⟨77486332079890, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77486332079890 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 8210756 (mod 8388608): B = 77486417014546 (mod 79164837199872), clock 43, endpoint 7463922716288 + 7625597484987 z. -/
def route1553 : Chain :=
  ⟨⟨77486417014546, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77486417014546 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 8210858 (mod 8388608): B = 77487379607314 (mod 79164837199872), clock 43, endpoint 30716112917 + 31381059609 z. -/
def route1554 : Chain :=
  ⟨⟨77487379607314, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77487379607314 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 8211457 (mod 8388608): B = 77493032480530 (mod 79164837199872), clock 43, endpoint 92155061171 + 94143178827 z. -/
def route1555 : Chain :=
  ⟨⟨77493032480530, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77493032480530 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 8211630 (mod 8388608): B = 77494665113362 (mod 79164837199872), clock 43, endpoint 92157002705 + 94143178827 z. -/
def route1556 : Chain :=
  ⟨⟨77494665113362, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77494665113362 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 8211678 (mod 8388608): B = 77495118098194 (mod 79164837199872), clock 43, endpoint 829417872563 + 847288609443 z. -/
def route1557 : Chain :=
  ⟨⟨77495118098194, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77495118098194 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 8212430 (mod 8388608): B = 77502214860562 (mod 79164837199872), clock 43, endpoint 92165980898 + 94143178827 z. -/
def route1558 : Chain :=
  ⟨⟨77502214860562, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77502214860562 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 8212558 (mod 8388608): B = 77503422820114 (mod 79164837199872), clock 43, endpoint 30722472470 + 31381059609 z. -/
def route1559 : Chain :=
  ⟨⟨77503422820114, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77503422820114 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 8212631 (mod 8388608): B = 77504111734546 (mod 79164837199872), clock 43, endpoint 276504710006 + 282429536481 z. -/
def route1560 : Chain :=
  ⟨⟨77504111734546, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77504111734546 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 8212724 (mod 8388608): B = 77504989392658 (mod 79164837199872), clock 43, endpoint 276507841151 + 282429536481 z. -/
def route1561 : Chain :=
  ⟨⟨77504989392658, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77504989392658 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 8212980 (mod 8388608): B = 77507405311762 (mod 79164837199872), clock 43, endpoint 7465944425825 + 7625597484987 z. -/
def route1562 : Chain :=
  ⟨⟨77507405311762, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77507405311762 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 8214656 (mod 8388608): B = 77523222032146 (mod 79164837199872), clock 43, endpoint 829718664482 + 847288609443 z. -/
def route1563 : Chain :=
  ⟨⟨77523222032146, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77523222032146 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 8214941 (mod 8388608): B = 77525911629586 (mod 79164837199872), clock 43, endpoint 276582483605 + 282429536481 z. -/
def route1564 : Chain :=
  ⟨⟨77525911629586, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77525911629586 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 8215279 (mod 8388608): B = 77529101397778 (mod 79164837199872), clock 43, endpoint 30732651497 + 31381059609 z. -/
def route1565 : Chain :=
  ⟨⟨77529101397778, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77529101397778 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 8215484 (mod 8388608): B = 77531036020498 (mod 79164837199872), clock 43, endpoint 829802296349 + 847288609443 z. -/
def route1566 : Chain :=
  ⟨⟨77531036020498, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77531036020498 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 8216043 (mod 8388608): B = 77536311406354 (mod 79164837199872), clock 43, endpoint 30735509555 + 31381059609 z. -/
def route1567 : Chain :=
  ⟨⟨77536311406354, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77536311406354 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 8216048 (mod 8388608): B = 77536358592274 (mod 79164837199872), clock 43, endpoint 829859262986 + 847288609443 z. -/
def route1568 : Chain :=
  ⟨⟨77536358592274, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77536358592274 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 8216502 (mod 8388608): B = 77540643073810 (mod 79164837199872), clock 43, endpoint 829905119111 + 847288609443 z. -/
def route1569 : Chain :=
  ⟨⟨77540643073810, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77540643073810 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 8217167 (mod 8388608): B = 77546918801170 (mod 79164837199872), clock 43, endpoint 92219143025 + 94143178827 z. -/
def route1570 : Chain :=
  ⟨⟨77546918801170, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77546918801170 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 8217239 (mod 8388608): B = 77547598278418 (mod 79164837199872), clock 43, endpoint 829979559551 + 847288609443 z. -/
def route1571 : Chain :=
  ⟨⟨77547598278418, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77547598278418 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 8217338 (mod 8388608): B = 77548532559634 (mod 79164837199872), clock 43, endpoint 92221062113 + 94143178827 z. -/
def route1572 : Chain :=
  ⟨⟨77548532559634, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77548532559634 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 8217444 (mod 8388608): B = 77549532901138 (mod 79164837199872), clock 43, endpoint 92222251724 + 94143178827 z. -/
def route1573 : Chain :=
  ⟨⟨77549532901138, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77549532901138 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 8218612 (mod 8388608): B = 77560555532050 (mod 79164837199872), clock 43, endpoint 830118238967 + 847288609443 z. -/
def route1574 : Chain :=
  ⟨⟨77560555532050, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77560555532050 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 8219009 (mod 8388608): B = 77564302094098 (mod 79164837199872), clock 43, endpoint 92239815314 + 94143178827 z. -/
def route1575 : Chain :=
  ⟨⟨77564302094098, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77564302094098 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 8219425 (mod 8388608): B = 77568227962642 (mod 79164837199872), clock 43, endpoint 830200355768 + 847288609443 z. -/
def route1576 : Chain :=
  ⟨⟨77568227962642, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77568227962642 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 8219547 (mod 8388608): B = 77569379299090 (mod 79164837199872), clock 43, endpoint 276737559446 + 282429536481 z. -/
def route1577 : Chain :=
  ⟨⟨77569379299090, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77569379299090 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 8219661 (mod 8388608): B = 77570455138066 (mod 79164837199872), clock 43, endpoint 10249681394 + 10460353203 z. -/
def route1578 : Chain :=
  ⟨⟨77570455138066, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77570455138066 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 8220144 (mod 8388608): B = 77575013297938 (mod 79164837199872), clock 43, endpoint 830272978127 + 847288609443 z. -/
def route1579 : Chain :=
  ⟨⟨77575013297938, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77575013297938 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 8220210 (mod 8388608): B = 77575636152082 (mod 79164837199872), clock 43, endpoint 276759881480 + 282429536481 z. -/
def route1580 : Chain :=
  ⟨⟨77575636152082, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77575636152082 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 8220707 (mod 8388608): B = 77580326432530 (mod 79164837199872), clock 43, endpoint 276776614586 + 282429536481 z. -/
def route1581 : Chain :=
  ⟨⟨77580326432530, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77580326432530 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 8220916 (mod 8388608): B = 77582298803986 (mod 79164837199872), clock 43, endpoint 276783651245 + 282429536481 z. -/
def route1582 : Chain :=
  ⟨⟨77582298803986, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77582298803986 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 8221184 (mod 8388608): B = 77584827969298 (mod 79164837199872), clock 43, endpoint 276792674330 + 282429536481 z. -/
def route1583 : Chain :=
  ⟨⟨77584827969298, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77584827969298 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 8221410 (mod 8388608): B = 77586960772882 (mod 79164837199872), clock 43, endpoint 830400850046 + 847288609443 z. -/
def route1584 : Chain :=
  ⟨⟨77586960772882, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77586960772882 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 8221571 (mod 8388608): B = 77588480159506 (mod 79164837199872), clock 43, endpoint 830417111795 + 847288609443 z. -/
def route1585 : Chain :=
  ⟨⟨77588480159506, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77588480159506 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 8221776 (mod 8388608): B = 77590414782226 (mod 79164837199872), clock 43, endpoint 276812605919 + 282429536481 z. -/
def route1586 : Chain :=
  ⟨⟨77590414782226, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77590414782226 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 8221843 (mod 8388608): B = 77591047073554 (mod 79164837199872), clock 43, endpoint 830444585066 + 847288609443 z. -/
def route1587 : Chain :=
  ⟨⟨77591047073554, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77591047073554 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 8222064 (mod 8388608): B = 77593132691218 (mod 79164837199872), clock 43, endpoint 2491400721296 + 2541865828329 z. -/
def route1588 : Chain :=
  ⟨⟨77593132691218, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77593132691218 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 8222631 (mod 8388608): B = 77598483574546 (mod 79164837199872), clock 43, endpoint 30760154696 + 31381059609 z. -/
def route1589 : Chain :=
  ⟨⟨77598483574546, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77598483574546 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 8222634 (mod 8388608): B = 77598511886098 (mod 79164837199872), clock 43, endpoint 276841493255 + 282429536481 z. -/
def route1590 : Chain :=
  ⟨⟨77598511886098, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77598511886098 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 8222699 (mod 8388608): B = 77599125303058 (mod 79164837199872), clock 43, endpoint 830531045072 + 847288609443 z. -/
def route1591 : Chain :=
  ⟨⟨77599125303058, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77599125303058 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 8222830 (mod 8388608): B = 77600361574162 (mod 79164837199872), clock 43, endpoint 2491632830036 + 2541865828329 z. -/
def route1592 : Chain :=
  ⟨⟨77600361574162, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77600361574162 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 8222931 (mod 8388608): B = 77601314729746 (mod 79164837199872), clock 43, endpoint 30761276969 + 31381059609 z. -/
def route1593 : Chain :=
  ⟨⟨77601314729746, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77601314729746 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 8223568 (mod 8388608): B = 77607326215954 (mod 79164837199872), clock 43, endpoint 830618818130 + 847288609443 z. -/
def route1594 : Chain :=
  ⟨⟨77607326215954, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77607326215954 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 8223969 (mod 8388608): B = 77611110526738 (mod 79164837199872), clock 43, endpoint 276886440335 + 282429536481 z. -/
def route1595 : Chain :=
  ⟨⟨77611110526738, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77611110526738 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 8224003 (mod 8388608): B = 77611431390994 (mod 79164837199872), clock 43, endpoint 276887585054 + 282429536481 z. -/
def route1596 : Chain :=
  ⟨⟨77611431390994, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77611431390994 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 8224128 (mod 8388608): B = 77612611038994 (mod 79164837199872), clock 43, endpoint 92297264528 + 94143178827 z. -/
def route1597 : Chain :=
  ⟨⟨77612611038994, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77612611038994 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 8224192 (mod 8388608): B = 77613215018770 (mod 79164837199872), clock 43, endpoint 276893948348 + 282429536481 z. -/
def route1598 : Chain :=
  ⟨⟨77613215018770, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77613215018770 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 8224432 (mod 8388608): B = 77615479942930 (mod 79164837199872), clock 43, endpoint 276902028722 + 282429536481 z. -/
def route1599 : Chain :=
  ⟨⟨77615479942930, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77615479942930 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 8224606 (mod 8388608): B = 77617122012946 (mod 79164837199872), clock 43, endpoint 276907886993 + 282429536481 z. -/
def route1600 : Chain :=
  ⟨⟨77617122012946, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77617122012946 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 8224780 (mod 8388608): B = 77618764082962 (mod 79164837199872), clock 43, endpoint 276913745264 + 282429536481 z. -/
def route1601 : Chain :=
  ⟨⟨77618764082962, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77618764082962 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 8225761 (mod 8388608): B = 77628021960466 (mod 79164837199872), clock 43, endpoint 830840321378 + 847288609443 z. -/
def route1602 : Chain :=
  ⟨⟨77628021960466, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77628021960466 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 8225799 (mod 8388608): B = 77628380573458 (mod 79164837199872), clock 43, endpoint 92316017729 + 94143178827 z. -/
def route1603 : Chain :=
  ⟨⟨77628380573458, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77628380573458 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 8226290 (mod 8388608): B = 77633014230802 (mod 79164837199872), clock 43, endpoint 830893752848 + 847288609443 z. -/
def route1604 : Chain :=
  ⟨⟨77633014230802, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77633014230802 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 8226669 (mod 8388608): B = 77636590923538 (mod 79164837199872), clock 43, endpoint 10258420169 + 10460353203 z. -/
def route1605 : Chain :=
  ⟨⟨77636590923538, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77636590923538 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 8226727 (mod 8388608): B = 77637138280210 (mod 79164837199872), clock 43, endpoint 10258492493 + 10460353203 z. -/
def route1606 : Chain :=
  ⟨⟨77637138280210, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77637138280210 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 8226776 (mod 8388608): B = 77637600702226 (mod 79164837199872), clock 43, endpoint 92326982348 + 94143178827 z. -/
def route1607 : Chain :=
  ⟨⟨77637600702226, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77637600702226 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 8226834 (mod 8388608): B = 77638148058898 (mod 79164837199872), clock 43, endpoint 276982899797 + 282429536481 z. -/
def route1608 : Chain :=
  ⟨⟨77638148058898, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77638148058898 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 8226932 (mod 8388608): B = 77639072902930 (mod 79164837199872), clock 43, endpoint 830958597848 + 847288609443 z. -/
def route1609 : Chain :=
  ⟨⟨77639072902930, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77639072902930 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 8227081 (mod 8388608): B = 77640479043346 (mod 79164837199872), clock 43, endpoint 30776801762 + 31381059609 z. -/
def route1610 : Chain :=
  ⟨⟨77640479043346, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77640479043346 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 8228103 (mod 8388608): B = 77650123845394 (mod 79164837199872), clock 43, endpoint 92341874927 + 94143178827 z. -/
def route1611 : Chain :=
  ⟨⟨77650123845394, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77650123845394 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 8228510 (mod 8388608): B = 77653964779282 (mod 79164837199872), clock 43, endpoint 831117983222 + 847288609443 z. -/
def route1612 : Chain :=
  ⟨⟨77653964779282, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77653964779282 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 8229062 (mod 8388608): B = 77659174104850 (mod 79164837199872), clock 43, endpoint 277057912601 + 282429536481 z. -/
def route1613 : Chain :=
  ⟨⟨77659174104850, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77659174104850 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 8229245 (mod 8388608): B = 77660901109522 (mod 79164837199872), clock 43, endpoint 92354691296 + 94143178827 z. -/
def route1614 : Chain :=
  ⟨⟨77660901109522, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77660901109522 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 8229508 (mod 8388608): B = 77663383088914 (mod 79164837199872), clock 43, endpoint 831218785886 + 847288609443 z. -/
def route1615 : Chain :=
  ⟨⟨77663383088914, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77663383088914 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 8229696 (mod 8388608): B = 77665157279506 (mod 79164837199872), clock 43, endpoint 92359752752 + 94143178827 z. -/
def route1616 : Chain :=
  ⟨⟨77665157279506, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77665157279506 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 8229891 (mod 8388608): B = 77666997530386 (mod 79164837199872), clock 43, endpoint 831257470676 + 847288609443 z. -/
def route1617 : Chain :=
  ⟨⟨77666997530386, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77666997530386 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 8230013 (mod 8388608): B = 77668148866834 (mod 79164837199872), clock 43, endpoint 92363310362 + 94143178827 z. -/
def route1618 : Chain :=
  ⟨⟨77668148866834, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77668148866834 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 8230221 (mod 8388608): B = 77670111801106 (mod 79164837199872), clock 43, endpoint 10262849411 + 10460353203 z. -/
def route1619 : Chain :=
  ⟨⟨77670111801106, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77670111801106 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 8230268 (mod 8388608): B = 77670555348754 (mod 79164837199872), clock 43, endpoint 2493886648313 + 2541865828329 z. -/
def route1620 : Chain :=
  ⟨⟨77670555348754, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77670555348754 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 8230882 (mod 8388608): B = 77676349779730 (mod 79164837199872), clock 43, endpoint 92373062924 + 94143178827 z. -/
def route1621 : Chain :=
  ⟨⟨77676349779730, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77676349779730 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 8230985 (mod 8388608): B = 77677321809682 (mod 79164837199872), clock 43, endpoint 92374218866 + 94143178827 z. -/
def route1622 : Chain :=
  ⟨⟨77677321809682, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77677321809682 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 8231105 (mod 8388608): B = 77678454271762 (mod 79164837199872), clock 43, endpoint 277126696784 + 282429536481 z. -/
def route1623 : Chain :=
  ⟨⟨77678454271762, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77678454271762 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 8231140 (mod 8388608): B = 77678784573202 (mod 79164837199872), clock 43, endpoint 277127875172 + 282429536481 z. -/
def route1624 : Chain :=
  ⟨⟨77678784573202, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77678784573202 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 8231197 (mod 8388608): B = 77679322492690 (mod 79164837199872), clock 43, endpoint 92376598088 + 94143178827 z. -/
def route1625 : Chain :=
  ⟨⟨77679322492690, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77679322492690 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 8231682 (mod 8388608): B = 77683899526930 (mod 79164837199872), clock 43, endpoint 10264671236 + 10460353203 z. -/
def route1626 : Chain :=
  ⟨⟨77683899526930, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77683899526930 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 8232065 (mod 8388608): B = 77687513968402 (mod 79164837199872), clock 43, endpoint 30795446477 + 31381059609 z. -/
def route1627 : Chain :=
  ⟨⟨77687513968402, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77687513968402 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 8232084 (mod 8388608): B = 77687693274898 (mod 79164837199872), clock 43, endpoint 831478973924 + 847288609443 z. -/
def route1628 : Chain :=
  ⟨⟨77687693274898, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77687693274898 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 8232508 (mod 8388608): B = 77691694640914 (mod 79164837199872), clock 43, endpoint 277173933302 + 282429536481 z. -/
def route1629 : Chain :=
  ⟨⟨77691694640914, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77691694640914 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 8232752 (mod 8388608): B = 77693997313810 (mod 79164837199872), clock 43, endpoint 277182148349 + 282429536481 z. -/
def route1630 : Chain :=
  ⟨⟨77693997313810, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77693997313810 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 8232973 (mod 8388608): B = 77696082931474 (mod 79164837199872), clock 43, endpoint 92396529677 + 94143178827 z. -/
def route1631 : Chain :=
  ⟨⟨77696082931474, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77696082931474 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 8233167 (mod 8388608): B = 77697913745170 (mod 79164837199872), clock 43, endpoint 30799568963 + 31381059609 z. -/
def route1632 : Chain :=
  ⟨⟨77697913745170, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77697913745170 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 8233732 (mod 8388608): B = 77703245754130 (mod 79164837199872), clock 43, endpoint 831645429626 + 847288609443 z. -/
def route1633 : Chain :=
  ⟨⟨77703245754130, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77703245754130 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 8233831 (mod 8388608): B = 77704180035346 (mod 79164837199872), clock 43, endpoint 10267350977 + 10460353203 z. -/
def route1634 : Chain :=
  ⟨⟨77704180035346, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77704180035346 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 8233985 (mod 8388608): B = 77705633361682 (mod 79164837199872), clock 43, endpoint 92407887092 + 94143178827 z. -/
def route1635 : Chain :=
  ⟨⟨77705633361682, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77705633361682 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 8234326 (mod 8388608): B = 77708851441426 (mod 79164837199872), clock 43, endpoint 92411714045 + 94143178827 z. -/
def route1636 : Chain :=
  ⟨⟨77708851441426, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77708851441426 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 8234846 (mod 8388608): B = 77713758777106 (mod 79164837199872), clock 43, endpoint 831757948832 + 847288609443 z. -/
def route1637 : Chain :=
  ⟨⟨77713758777106, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77713758777106 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 8235124 (mod 8388608): B = 77716382314258 (mod 79164837199872), clock 43, endpoint 7486074253172 + 7625597484987 z. -/
def route1638 : Chain :=
  ⟨⟨77716382314258, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77716382314258 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 8235325 (mod 8388608): B = 77718279188242 (mod 79164837199872), clock 43, endpoint 30807641855 + 31381059609 z. -/
def route1639 : Chain :=
  ⟨⟨77718279188242, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77718279188242 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 8235503 (mod 8388608): B = 77719959006994 (mod 79164837199872), clock 43, endpoint 30808307738 + 31381059609 z. -/
def route1640 : Chain :=
  ⟨⟨77719959006994, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77719959006994 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 8235858 (mod 8388608): B = 77723309207314 (mod 79164837199872), clock 43, endpoint 92428907285 + 94143178827 z. -/
def route1641 : Chain :=
  ⟨⟨77723309207314, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77723309207314 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 8236187 (mod 8388608): B = 77726414040850 (mod 79164837199872), clock 43, endpoint 277297798700 + 282429536481 z. -/
def route1642 : Chain :=
  ⟨⟨77726414040850, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77726414040850 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 8236210 (mod 8388608): B = 77726631096082 (mod 79164837199872), clock 43, endpoint 92432857691 + 94143178827 z. -/
def route1643 : Chain :=
  ⟨⟨77726631096082, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77726631096082 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 8236257 (mod 8388608): B = 77727074643730 (mod 79164837199872), clock 43, endpoint 277300155476 + 282429536481 z. -/
def route1644 : Chain :=
  ⟨⟨77727074643730, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77727074643730 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 8236555 (mod 8388608): B = 77729886924562 (mod 79164837199872), clock 43, endpoint 92436729536 + 94143178827 z. -/
def route1645 : Chain :=
  ⟨⟨77729886924562, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77729886924562 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 8236779 (mod 8388608): B = 77732000853778 (mod 79164837199872), clock 43, endpoint 277317730289 + 282429536481 z. -/
def route1646 : Chain :=
  ⟨⟨77732000853778, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77732000853778 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 8236964 (mod 8388608): B = 77733746732818 (mod 79164837199872), clock 43, endpoint 277323958910 + 282429536481 z. -/
def route1647 : Chain :=
  ⟨⟨77733746732818, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77733746732818 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 8237654 (mod 8388608): B = 77740258389778 (mod 79164837199872), clock 43, endpoint 832041569954 + 847288609443 z. -/
def route1648 : Chain :=
  ⟨⟨77740258389778, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77740258389778 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 8237776 (mod 8388608): B = 77741409726226 (mod 79164837199872), clock 43, endpoint 92450432504 + 94143178827 z. -/
def route1649 : Chain :=
  ⟨⟨77741409726226, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77741409726226 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 8237983 (mod 8388608): B = 77743363223314 (mod 79164837199872), clock 43, endpoint 92452755611 + 94143178827 z. -/
def route1650 : Chain :=
  ⟨⟨77743363223314, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77743363223314 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 8238034 (mod 8388608): B = 77743844519698 (mod 79164837199872), clock 43, endpoint 277359983912 + 282429536481 z. -/
def route1651 : Chain :=
  ⟨⟨77743844519698, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77743844519698 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 8238311 (mod 8388608): B = 77746458619666 (mod 79164837199872), clock 43, endpoint 2496323790083 + 2541865828329 z. -/
def route1652 : Chain :=
  ⟨⟨77746458619666, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77746458619666 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 8239024 (mod 8388608): B = 77753187331858 (mod 79164837199872), clock 43, endpoint 832179946358 + 847288609443 z. -/
def route1653 : Chain :=
  ⟨⟨77753187331858, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77753187331858 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 8239041 (mod 8388608): B = 77753347763986 (mod 79164837199872), clock 43, endpoint 277393887812 + 282429536481 z. -/
def route1654 : Chain :=
  ⟨⟨77753347763986, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77753347763986 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 8239348 (mod 8388608): B = 77756244979474 (mod 79164837199872), clock 43, endpoint 832212671870 + 847288609443 z. -/
def route1655 : Chain :=
  ⟨⟨77756244979474, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77756244979474 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 8239437 (mod 8388608): B = 77757084888850 (mod 79164837199872), clock 43, endpoint 30823024493 + 31381059609 z. -/
def route1656 : Chain :=
  ⟨⟨77757084888850, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77757084888850 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 8239762 (mod 8388608): B = 77760151973650 (mod 79164837199872), clock 43, endpoint 92472720869 + 94143178827 z. -/
def route1657 : Chain :=
  ⟨⟨77760151973650, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77760151973650 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 8239792 (mod 8388608): B = 77760435089170 (mod 79164837199872), clock 43, endpoint 2496772553834 + 2541865828329 z. -/
def route1658 : Chain :=
  ⟨⟨77760435089170, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77760435089170 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 8240029 (mod 8388608): B = 77762671701778 (mod 79164837199872), clock 43, endpoint 30825239114 + 31381059609 z. -/
def route1659 : Chain :=
  ⟨⟨77762671701778, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77762671701778 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 8240383 (mod 8388608): B = 77766012464914 (mod 79164837199872), clock 43, endpoint 832317211712 + 847288609443 z. -/
def route1660 : Chain :=
  ⟨⟨77766012464914, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77766012464914 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 8240816 (mod 8388608): B = 77770098765586 (mod 79164837199872), clock 43, endpoint 2497082840192 + 2541865828329 z. -/
def route1661 : Chain :=
  ⟨⟨77770098765586, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77770098765586 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 8240930 (mod 8388608): B = 77771174604562 (mod 79164837199872), clock 43, endpoint 30828609677 + 31381059609 z. -/
def route1662 : Chain :=
  ⟨⟨77771174604562, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77771174604562 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 8241207 (mod 8388608): B = 77773788704530 (mod 79164837199872), clock 43, endpoint 30829645910 + 31381059609 z. -/
def route1663 : Chain :=
  ⟨⟨77773788704530, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77773788704530 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 8241723 (mod 8388608): B = 77778658291474 (mod 79164837199872), clock 43, endpoint 277484185991 + 282429536481 z. -/
def route1664 : Chain :=
  ⟨⟨77778658291474, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77778658291474 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 8241724 (mod 8388608): B = 77778667728658 (mod 79164837199872), clock 43, endpoint 832452658973 + 847288609443 z. -/
def route1665 : Chain :=
  ⟨⟨77778667728658, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77778667728658 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 8242194 (mod 8388608): B = 77783103205138 (mod 79164837199872), clock 43, endpoint 92500014575 + 94143178827 z. -/
def route1666 : Chain :=
  ⟨⟨77783103205138, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77783103205138 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 8242235 (mod 8388608): B = 77783490129682 (mod 79164837199872), clock 43, endpoint 92500474709 + 94143178827 z. -/
def route1667 : Chain :=
  ⟨⟨77783490129682, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77783490129682 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 8243018 (mod 8388608): B = 77790879444754 (mod 79164837199872), clock 43, endpoint 30836420705 + 31381059609 z. -/
def route1668 : Chain :=
  ⟨⟨77790879444754, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77790879444754 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 8243282 (mod 8388608): B = 77793370861330 (mod 79164837199872), clock 43, endpoint 832610024255 + 847288609443 z. -/
def route1669 : Chain :=
  ⟨⟨77793370861330, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77793370861330 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 8243470 (mod 8388608): B = 77795145051922 (mod 79164837199872), clock 43, endpoint 30838111598 + 31381059609 z. -/
def route1670 : Chain :=
  ⟨⟨77795145051922, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77795145051922 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 8244112 (mod 8388608): B = 77801203724050 (mod 79164837199872), clock 43, endpoint 277564619378 + 282429536481 z. -/
def route1671 : Chain :=
  ⟨⟨77801203724050, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77801203724050 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 8244969 (mod 8388608): B = 77809291390738 (mod 79164837199872), clock 43, endpoint 30843719228 + 31381059609 z. -/
def route1672 : Chain :=
  ⟨⟨77809291390738, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77809291390738 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 8245138 (mod 8388608): B = 77810886274834 (mod 79164837199872), clock 43, endpoint 277599162980 + 282429536481 z. -/
def route1673 : Chain :=
  ⟨⟨77810886274834, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77810886274834 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 8245453 (mod 8388608): B = 77813858987794 (mod 79164837199872), clock 43, endpoint 277609768472 + 282429536481 z. -/
def route1674 : Chain :=
  ⟨⟨77813858987794, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77813858987794 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 8245469 (mod 8388608): B = 77814009982738 (mod 79164837199872), clock 43, endpoint 92536769054 + 94143178827 z. -/
def route1675 : Chain :=
  ⟨⟨77814009982738, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77814009982738 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 8245634 (mod 8388608): B = 77815567118098 (mod 79164837199872), clock 43, endpoint 30846206936 + 31381059609 z. -/
def route1676 : Chain :=
  ⟨⟨77815567118098, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77815567118098 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 8246178 (mod 8388608): B = 77820700946194 (mod 79164837199872), clock 43, endpoint 277634177930 + 282429536481 z. -/
def route1677 : Chain :=
  ⟨⟨77820700946194, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77820700946194 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 8246844 (mod 8388608): B = 77826986110738 (mod 79164837199872), clock 43, endpoint 832969802900 + 847288609443 z. -/
def route1678 : Chain :=
  ⟨⟨77826986110738, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77826986110738 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 8247095 (mod 8388608): B = 77829354843922 (mod 79164837199872), clock 43, endpoint 30851672411 + 31381059609 z. -/
def route1679 : Chain :=
  ⟨⟨77829354843922, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77829354843922 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 8247107 (mod 8388608): B = 77829468090130 (mod 79164837199872), clock 43, endpoint 832996367129 + 847288609443 z. -/
def route1680 : Chain :=
  ⟨⟨77829468090130, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77829468090130 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 8247664 (mod 8388608): B = 77834724601618 (mod 79164837199872), clock 43, endpoint 833052626732 + 847288609443 z. -/
def route1681 : Chain :=
  ⟨⟨77834724601618, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77834724601618 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 8247703 (mod 8388608): B = 77835092651794 (mod 79164837199872), clock 43, endpoint 833056565915 + 847288609443 z. -/
def route1682 : Chain :=
  ⟨⟨77835092651794, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77835092651794 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 8248009 (mod 8388608): B = 77837980430098 (mod 79164837199872), clock 43, endpoint 92565274817 + 94143178827 z. -/
def route1683 : Chain :=
  ⟨⟨77837980430098, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77837980430098 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 8248041 (mod 8388608): B = 77838282419986 (mod 79164837199872), clock 43, endpoint 7497816349484 + 7625597484987 z. -/
def route1684 : Chain :=
  ⟨⟨77838282419986, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77838282419986 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 8248278 (mod 8388608): B = 77840519032594 (mod 79164837199872), clock 43, endpoint 277704881201 + 282429536481 z. -/
def route1685 : Chain :=
  ⟨⟨77840519032594, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77840519032594 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 8248881 (mod 8388608): B = 77846209654546 (mod 79164837199872), clock 43, endpoint 92575061048 + 94143178827 z. -/
def route1686 : Chain :=
  ⟨⟨77846209654546, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77846209654546 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 8248905 (mod 8388608): B = 77846436146962 (mod 79164837199872), clock 43, endpoint 277725991178 + 282429536481 z. -/
def route1687 : Chain :=
  ⟨⟨77846436146962, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77846436146962 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 8249276 (mod 8388608): B = 77849937342226 (mod 79164837199872), clock 43, endpoint 277738482089 + 282429536481 z. -/
def route1688 : Chain :=
  ⟨⟨77849937342226, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77849937342226 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 8249531 (mod 8388608): B = 77852343824146 (mod 79164837199872), clock 43, endpoint 277747067486 + 282429536481 z. -/
def route1689 : Chain :=
  ⟨⟨77852343824146, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77852343824146 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 8250080 (mod 8388608): B = 77857524838162 (mod 79164837199872), clock 43, endpoint 277765551341 + 282429536481 z. -/
def route1690 : Chain :=
  ⟨⟨77857524838162, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77857524838162 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 8250208 (mod 8388608): B = 77858732797714 (mod 79164837199872), clock 43, endpoint 92589953627 + 94143178827 z. -/
def route1691 : Chain :=
  ⟨⟨77858732797714, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77858732797714 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 8250222 (mod 8388608): B = 77858864918290 (mod 79164837199872), clock 43, endpoint 833310996686 + 847288609443 z. -/
def route1692 : Chain :=
  ⟨⟨77858864918290, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77858864918290 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 8250436 (mod 8388608): B = 77860884475666 (mod 79164837199872), clock 43, endpoint 277777537229 + 282429536481 z. -/
def route1693 : Chain :=
  ⟨⟨77860884475666, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77860884475666 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 8250746 (mod 8388608): B = 77863810002706 (mod 79164837199872), clock 43, endpoint 30865330487 + 31381059609 z. -/
def route1694 : Chain :=
  ⟨⟨77863810002706, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77863810002706 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 8250759 (mod 8388608): B = 77863932686098 (mod 79164837199872), clock 43, endpoint 92596137356 + 94143178827 z. -/
def route1695 : Chain :=
  ⟨⟨77863932686098, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77863932686098 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 8250819 (mod 8388608): B = 77864498917138 (mod 79164837199872), clock 43, endpoint 277790432159 + 282429536481 z. -/
def route1696 : Chain :=
  ⟨⟨77864498917138, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77864498917138 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 8250862 (mod 8388608): B = 77864904716050 (mod 79164837199872), clock 43, endpoint 92597293298 + 94143178827 z. -/
def route1697 : Chain :=
  ⟨⟨77864904716050, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77864904716050 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 8251038 (mod 8388608): B = 77866565660434 (mod 79164837199872), clock 43, endpoint 833393416499 + 847288609443 z. -/
def route1698 : Chain :=
  ⟨⟨77866565660434, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77866565660434 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 8251523 (mod 8388608): B = 77871142694674 (mod 79164837199872), clock 43, endpoint 92604711530 + 94143178827 z. -/
def route1699 : Chain :=
  ⟨⟨77871142694674, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77871142694674 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 8251678 (mod 8388608): B = 77872605458194 (mod 79164837199872), clock 43, endpoint 277819353164 + 282429536481 z. -/
def route1700 : Chain :=
  ⟨⟨77872605458194, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77872605458194 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 8252052 (mod 8388608): B = 77876134965010 (mod 79164837199872), clock 43, endpoint 2500487505713 + 2541865828329 z. -/
def route1701 : Chain :=
  ⟨⟨77876134965010, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77876134965010 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 8252494 (mod 8388608): B = 77880306200338 (mod 79164837199872), clock 43, endpoint 277846826435 + 282429536481 z. -/
def route1702 : Chain :=
  ⟨⟨77880306200338, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77880306200338 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 8252627 (mod 8388608): B = 77881561345810 (mod 79164837199872), clock 43, endpoint 30872367146 + 31381059609 z. -/
def route1703 : Chain :=
  ⟨⟨77881561345810, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77881561345810 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 8252697 (mod 8388608): B = 77882221948690 (mod 79164837199872), clock 43, endpoint 30872629010 + 31381059609 z. -/
def route1704 : Chain :=
  ⟨⟨77882221948690, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77882221948690 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 8252723 (mod 8388608): B = 77882467315474 (mod 79164837199872), clock 43, endpoint 277854536459 + 282429536481 z. -/
def route1705 : Chain :=
  ⟨⟨77882467315474, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77882467315474 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 8252939 (mod 8388608): B = 77884505747218 (mod 79164837199872), clock 43, endpoint 30873534311 + 31381059609 z. -/
def route1706 : Chain :=
  ⟨⟨77884505747218, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77884505747218 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 8253233 (mod 8388608): B = 77887280279314 (mod 79164837199872), clock 43, endpoint 10291544714 + 10460353203 z. -/
def route1707 : Chain :=
  ⟨⟨77887280279314, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77887280279314 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 8253384 (mod 8388608): B = 77888705294098 (mod 79164837199872), clock 43, endpoint 277876791155 + 282429536481 z. -/
def route1708 : Chain :=
  ⟨⟨77888705294098, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77888705294098 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 8253511 (mod 8388608): B = 77889903816466 (mod 79164837199872), clock 43, endpoint 277881067019 + 282429536481 z. -/
def route1709 : Chain :=
  ⟨⟨77889903816466, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77889903816466 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 8253614 (mod 8388608): B = 77890875846418 (mod 79164837199872), clock 43, endpoint 92628178283 + 94143178827 z. -/
def route1710 : Chain :=
  ⟨⟨77890875846418, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77890875846418 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 8253674 (mod 8388608): B = 77891442077458 (mod 79164837199872), clock 43, endpoint 30876283883 + 31381059609 z. -/
def route1711 : Chain :=
  ⟨⟨77891442077458, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77891442077458 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 8254718 (mod 8388608): B = 77901294497554 (mod 79164837199872), clock 43, endpoint 277921704566 + 282429536481 z. -/
def route1712 : Chain :=
  ⟨⟨77901294497554, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77901294497554 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 8255102 (mod 8388608): B = 77904918376210 (mod 79164837199872), clock 43, endpoint 833803899491 + 847288609443 z. -/
def route1713 : Chain :=
  ⟨⟨77904918376210, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77904918376210 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 8255791 (mod 8388608): B = 77911420595986 (mod 79164837199872), clock 43, endpoint 10294734467 + 10460353203 z. -/
def route1714 : Chain :=
  ⟨⟨77911420595986, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77911420595986 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 8255823 (mod 8388608): B = 77911722585874 (mod 79164837199872), clock 43, endpoint 277958907956 + 282429536481 z. -/
def route1715 : Chain :=
  ⟨⟨77911722585874, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77911722585874 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 8255840 (mod 8388608): B = 77911883018002 (mod 79164837199872), clock 43, endpoint 92653160105 + 94143178827 z. -/
def route1716 : Chain :=
  ⟨⟨77911883018002, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77911883018002 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 8256170 (mod 8388608): B = 77914997288722 (mod 79164837199872), clock 43, endpoint 277970590829 + 282429536481 z. -/
def route1717 : Chain :=
  ⟨⟨77914997288722, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77914997288722 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 8256281 (mod 8388608): B = 77916044816146 (mod 79164837199872), clock 43, endpoint 30886036445 + 31381059609 z. -/
def route1718 : Chain :=
  ⟨⟨77916044816146, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77916044816146 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 8256483 (mod 8388608): B = 77917951127314 (mod 79164837199872), clock 43, endpoint 833943386945 + 847288609443 z. -/
def route1719 : Chain :=
  ⟨⟨77917951127314, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77917951127314 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 8257007 (mod 8388608): B = 77922896211730 (mod 79164837199872), clock 43, endpoint 277998771134 + 282429536481 z. -/
def route1720 : Chain :=
  ⟨⟨77922896211730, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77922896211730 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 8257058 (mod 8388608): B = 77923377508114 (mod 79164837199872), clock 43, endpoint 92666829404 + 94143178827 z. -/
def route1721 : Chain :=
  ⟨⟨77923377508114, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77923377508114 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 8257325 (mod 8388608): B = 77925897236242 (mod 79164837199872), clock 43, endpoint 30889941959 + 31381059609 z. -/
def route1722 : Chain :=
  ⟨⟨77925897236242, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77925897236242 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 8257392 (mod 8388608): B = 77926529527570 (mod 79164837199872), clock 43, endpoint 834035200193 + 847288609443 z. -/
def route1723 : Chain :=
  ⟨⟨77926529527570, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77926529527570 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 8257406 (mod 8388608): B = 77926661648146 (mod 79164837199872), clock 43, endpoint 92670734918 + 94143178827 z. -/
def route1724 : Chain :=
  ⟨⟨77926661648146, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77926661648146 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 8257468 (mod 8388608): B = 77927246753554 (mod 79164837199872), clock 43, endpoint 278014292183 + 282429536481 z. -/
def route1725 : Chain :=
  ⟨⟨77927246753554, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77927246753554 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 8257566 (mod 8388608): B = 77928171597586 (mod 79164837199872), clock 43, endpoint 834052775006 + 847288609443 z. -/
def route1726 : Chain :=
  ⟨⟨77928171597586, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77928171597586 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 8257613 (mod 8388608): B = 77928615145234 (mod 79164837199872), clock 43, endpoint 3432335483 + 3486784401 z. -/
def route1727 : Chain :=
  ⟨⟨77928615145234, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77928615145234 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 8257752 (mod 8388608): B = 77929926913810 (mod 79164837199872), clock 43, endpoint 7506644056886 + 7625597484987 z. -/
def route1728 : Chain :=
  ⟨⟨77929926913810, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77929926913810 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 8258409 (mod 8388608): B = 77936127143698 (mod 79164837199872), clock 43, endpoint 10297999037 + 10460353203 z. -/
def route1729 : Chain :=
  ⟨⟨77936127143698, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77936127143698 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 8258765 (mod 8388608): B = 77939486781202 (mod 79164837199872), clock 43, endpoint 92685986624 + 94143178827 z. -/
def route1730 : Chain :=
  ⟨⟨77939486781202, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77939486781202 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 8258952 (mod 8388608): B = 77941251534610 (mod 79164837199872), clock 43, endpoint 834192767483 + 847288609443 z. -/
def route1731 : Chain :=
  ⟨⟨77941251534610, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77941251534610 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 8259300 (mod 8388608): B = 77944535674642 (mod 79164837199872), clock 43, endpoint 834227917109 + 847288609443 z. -/
def route1732 : Chain :=
  ⟨⟨77944535674642, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77944535674642 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 8260050 (mod 8388608): B = 77951613562642 (mod 79164837199872), clock 43, endpoint 834303670616 + 847288609443 z. -/
def route1733 : Chain :=
  ⟨⟨77951613562642, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77951613562642 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 8260734 (mod 8388608): B = 77958068596498 (mod 79164837199872), clock 43, endpoint 834372757811 + 847288609443 z. -/
def route1734 : Chain :=
  ⟨⟨77958068596498, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77958068596498 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 8261147 (mod 8388608): B = 77961966153490 (mod 79164837199872), clock 43, endpoint 278138157581 + 282429536481 z. -/
def route1735 : Chain :=
  ⟨⟨77961966153490, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77961966153490 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 8261154 (mod 8388608): B = 77962032213778 (mod 79164837199872), clock 43, endpoint 30904265918 + 31381059609 z. -/
def route1736 : Chain :=
  ⟨⟨77962032213778, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77962032213778 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 8262095 (mod 8388608): B = 77970912603922 (mod 79164837199872), clock 43, endpoint 10302595373 + 10460353203 z. -/
def route1737 : Chain :=
  ⟨⟨77970912603922, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77970912603922 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 8262653 (mod 8388608): B = 77976178552594 (mod 79164837199872), clock 43, endpoint 30909873548 + 31381059609 z. -/
def route1738 : Chain :=
  ⟨⟨77976178552594, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77976178552594 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 8263035 (mod 8388608): B = 77979783556882 (mod 79164837199872), clock 43, endpoint 30911302577 + 31381059609 z. -/
def route1739 : Chain :=
  ⟨⟨77979783556882, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77979783556882 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 8263691 (mod 8388608): B = 77985974349586 (mod 79164837199872), clock 43, endpoint 278223809546 + 282429536481 z. -/
def route1740 : Chain :=
  ⟨⟨77985974349586, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77985974349586 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 8264192 (mod 8388608): B = 77990702378770 (mod 79164837199872), clock 43, endpoint 834722031971 + 847288609443 z. -/
def route1741 : Chain :=
  ⟨⟨77990702378770, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77990702378770 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 8264372 (mod 8388608): B = 77992401071890 (mod 79164837199872), clock 43, endpoint 278246737604 + 282429536481 z. -/
def route1742 : Chain :=
  ⟨⟨77992401071890, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77992401071890 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 8264891 (mod 8388608): B = 77997298970386 (mod 79164837199872), clock 43, endpoint 92754737138 + 94143178827 z. -/
def route1743 : Chain :=
  ⟨⟨77997298970386, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77997298970386 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 8265065 (mod 8388608): B = 77998941040402 (mod 79164837199872), clock 43, endpoint 30918896633 + 31381059609 z. -/
def route1744 : Chain :=
  ⟨⟨77998941040402, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77998941040402 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 8265088 (mod 8388608): B = 77999158095634 (mod 79164837199872), clock 43, endpoint 30918982673 + 31381059609 z. -/
def route1745 : Chain :=
  ⟨⟨77999158095634, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77999158095634 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 8265311 (mod 8388608): B = 78001262587666 (mod 79164837199872), clock 43, endpoint 92759450690 + 94143178827 z. -/
def route1746 : Chain :=
  ⟨⟨78001262587666, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78001262587666 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 8265437 (mod 8388608): B = 78002451672850 (mod 79164837199872), clock 43, endpoint 10306762751 + 10460353203 z. -/
def route1747 : Chain :=
  ⟨⟨78002451672850, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78002451672850 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 8265584 (mod 8388608): B = 78003838938898 (mod 79164837199872), clock 43, endpoint 7513763674277 + 7625597484987 z. -/
def route1748 : Chain :=
  ⟨⟨78003838938898, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78003838938898 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 8265890 (mod 8388608): B = 78006726717202 (mod 79164837199872), clock 43, endpoint 30921982886 + 31381059609 z. -/
def route1749 : Chain :=
  ⟨⟨78006726717202, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78006726717202 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 8266722 (mod 8388608): B = 78014578454290 (mod 79164837199872), clock 43, endpoint 834977573795 + 847288609443 z. -/
def route1750 : Chain :=
  ⟨⟨78014578454290, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78014578454290 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 8266875 (mod 8388608): B = 78016022343442 (mod 79164837199872), clock 43, endpoint 92777003057 + 94143178827 z. -/
def route1751 : Chain :=
  ⟨⟨78016022343442, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78016022343442 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 8267042 (mod 8388608): B = 78017598353170 (mod 79164837199872), clock 43, endpoint 30926292419 + 31381059609 z. -/
def route1752 : Chain :=
  ⟨⟨78017598353170, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78017598353170 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 8267074 (mod 8388608): B = 78017900343058 (mod 79164837199872), clock 43, endpoint 30926412128 + 31381059609 z. -/
def route1753 : Chain :=
  ⟨⟨78017900343058, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78017900343058 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 8267250 (mod 8388608): B = 78019561287442 (mod 79164837199872), clock 43, endpoint 278343634754 + 282429536481 z. -/
def route1754 : Chain :=
  ⟨⟨78019561287442, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78019561287442 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 8267275 (mod 8388608): B = 78019797217042 (mod 79164837199872), clock 43, endpoint 278344476461 + 282429536481 z. -/
def route1755 : Chain :=
  ⟨⟨78019797217042, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78019797217042 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 8267762 (mod 8388608): B = 78024393125650 (mod 79164837199872), clock 43, endpoint 278360872886 + 282429536481 z. -/
def route1756 : Chain :=
  ⟨⟨78024393125650, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78024393125650 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 8267772 (mod 8388608): B = 78024487497490 (mod 79164837199872), clock 43, endpoint 278361209567 + 282429536481 z. -/
def route1757 : Chain :=
  ⟨⟨78024487497490, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78024487497490 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 8268144 (mod 8388608): B = 78027998129938 (mod 79164837199872), clock 43, endpoint 278373734147 + 282429536481 z. -/
def route1758 : Chain :=
  ⟨⟨78027998129938, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78027998129938 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 8268153 (mod 8388608): B = 78028083064594 (mod 79164837199872), clock 43, endpoint 30930448574 + 31381059609 z. -/
def route1759 : Chain :=
  ⟨⟨78028083064594, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78028083064594 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 8268172 (mod 8388608): B = 78028262371090 (mod 79164837199872), clock 43, endpoint 835124030570 + 847288609443 z. -/
def route1760 : Chain :=
  ⟨⟨78028262371090, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78028262371090 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 8268480 (mod 8388608): B = 78031169023762 (mod 79164837199872), clock 43, endpoint 278385046670 + 282429536481 z. -/
def route1761 : Chain :=
  ⟨⟨78031169023762, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78031169023762 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 8268841 (mod 8388608): B = 78034575847186 (mod 79164837199872), clock 43, endpoint 278397200900 + 282429536481 z. -/
def route1762 : Chain :=
  ⟨⟨78034575847186, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78034575847186 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 8269251 (mod 8388608): B = 78038445092626 (mod 79164837199872), clock 43, endpoint 835233014612 + 847288609443 z. -/
def route1763 : Chain :=
  ⟨⟨78038445092626, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78038445092626 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 8269571 (mod 8388608): B = 78041464991506 (mod 79164837199872), clock 43, endpoint 278421778703 + 282429536481 z. -/
def route1764 : Chain :=
  ⟨⟨78041464991506, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78041464991506 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 8269695 (mod 8388608): B = 78042635202322 (mod 79164837199872), clock 43, endpoint 92808651188 + 94143178827 z. -/
def route1765 : Chain :=
  ⟨⟨78042635202322, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78042635202322 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 8269929 (mod 8388608): B = 78044843503378 (mod 79164837199872), clock 43, endpoint 30937092437 + 31381059609 z. -/
def route1766 : Chain :=
  ⟨⟨78044843503378, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78044843503378 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 8270008 (mod 8388608): B = 78045589040914 (mod 79164837199872), clock 43, endpoint 92812163906 + 94143178827 z. -/
def route1767 : Chain :=
  ⟨⟨78045589040914, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78045589040914 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 8270671 (mod 8388608): B = 78051845893906 (mod 79164837199872), clock 43, endpoint 92819604584 + 94143178827 z. -/
def route1768 : Chain :=
  ⟨⟨78051845893906, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78051845893906 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 8270706 (mod 8388608): B = 78052176195346 (mod 79164837199872), clock 43, endpoint 92819997380 + 94143178827 z. -/
def route1769 : Chain :=
  ⟨⟨78052176195346, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78052176195346 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 8270860 (mod 8388608): B = 78053629521682 (mod 79164837199872), clock 43, endpoint 835395531131 + 847288609443 z. -/
def route1770 : Chain :=
  ⟨⟨78053629521682, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78053629521682 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 8270864 (mod 8388608): B = 78053667270418 (mod 79164837199872), clock 43, endpoint 835395935150 + 847288609443 z. -/
def route1771 : Chain :=
  ⟨⟨78053667270418, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78053667270418 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 8270894 (mod 8388608): B = 78053950385938 (mod 79164837199872), clock 43, endpoint 278466321764 + 282429536481 z. -/
def route1772 : Chain :=
  ⟨⟨78053950385938, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78053950385938 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 8271010 (mod 8388608): B = 78055045099282 (mod 79164837199872), clock 43, endpoint 278470227278 + 282429536481 z. -/
def route1773 : Chain :=
  ⟨⟨78055045099282, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78055045099282 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 8271053 (mod 8388608): B = 78055450898194 (mod 79164837199872), clock 43, endpoint 835415025041 + 847288609443 z. -/
def route1774 : Chain :=
  ⟨⟨78055450898194, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78055450898194 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 8271158 (mod 8388608): B = 78056441802514 (mod 79164837199872), clock 43, endpoint 92825070059 + 94143178827 z. -/
def route1775 : Chain :=
  ⟨⟨78056441802514, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78056441802514 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 8271578 (mod 8388608): B = 78060405419794 (mod 79164837199872), clock 43, endpoint 92829783611 + 94143178827 z. -/
def route1776 : Chain :=
  ⟨⟨78060405419794, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78060405419794 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 8271679 (mod 8388608): B = 78061358575378 (mod 79164837199872), clock 43, endpoint 92830917107 + 94143178827 z. -/
def route1777 : Chain :=
  ⟨⟨78061358575378, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78061358575378 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 8271834 (mod 8388608): B = 78062821338898 (mod 79164837199872), clock 43, endpoint 278497969895 + 282429536481 z. -/
def route1778 : Chain :=
  ⟨⟨78062821338898, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78062821338898 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 8271883 (mod 8388608): B = 78063283760914 (mod 79164837199872), clock 43, endpoint 30944402183 + 31381059609 z. -/
def route1779 : Chain :=
  ⟨⟨78063283760914, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78063283760914 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 8272272 (mod 8388608): B = 78066954825490 (mod 79164837199872), clock 43, endpoint 92837572193 + 94143178827 z. -/
def route1780 : Chain :=
  ⟨⟨78066954825490, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78066954825490 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 8272375 (mod 8388608): B = 78067926855442 (mod 79164837199872), clock 43, endpoint 92838728135 + 94143178827 z. -/
def route1781 : Chain :=
  ⟨⟨78067926855442, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78067926855442 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 8272751 (mod 8388608): B = 78071475236626 (mod 79164837199872), clock 43, endpoint 10315883099 + 10460353203 z. -/
def route1782 : Chain :=
  ⟨⟨78071475236626, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78071475236626 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 8273559 (mod 8388608): B = 78079100481298 (mod 79164837199872), clock 43, endpoint 92852015861 + 94143178827 z. -/
def route1783 : Chain :=
  ⟨⟨78079100481298, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78079100481298 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 8273714 (mod 8388608): B = 78080563244818 (mod 79164837199872), clock 43, endpoint 278561266157 + 282429536481 z. -/
def route1784 : Chain :=
  ⟨⟨78080563244818, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78080563244818 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 8273965 (mod 8388608): B = 78082931978002 (mod 79164837199872), clock 43, endpoint 30952190765 + 31381059609 z. -/
def route1785 : Chain :=
  ⟨⟨78082931978002, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78082931978002 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 8274046 (mod 8388608): B = 78083696389906 (mod 79164837199872), clock 43, endpoint 92857481336 + 94143178827 z. -/
def route1786 : Chain :=
  ⟨⟨78083696389906, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78083696389906 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 8274089 (mod 8388608): B = 78084102188818 (mod 79164837199872), clock 43, endpoint 92857963916 + 94143178827 z. -/
def route1787 : Chain :=
  ⟨⟨78084102188818, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78084102188818 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 8274295 (mod 8388608): B = 78086046248722 (mod 79164837199872), clock 43, endpoint 835742482184 + 847288609443 z. -/
def route1788 : Chain :=
  ⟨⟨78086046248722, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78086046248722 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 8274640 (mod 8388608): B = 78089302077202 (mod 79164837199872), clock 43, endpoint 92864147645 + 94143178827 z. -/
def route1789 : Chain :=
  ⟨⟨78089302077202, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78089302077202 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 8274673 (mod 8388608): B = 78089613504274 (mod 79164837199872), clock 43, endpoint 92864517995 + 94143178827 z. -/
def route1790 : Chain :=
  ⟨⟨78089613504274, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78089613504274 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 8274724 (mod 8388608): B = 78090094800658 (mod 79164837199872), clock 43, endpoint 835785813188 + 847288609443 z. -/
def route1791 : Chain :=
  ⟨⟨78090094800658, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78090094800658 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 8274767 (mod 8388608): B = 78090500599570 (mod 79164837199872), clock 43, endpoint 30955190978 + 31381059609 z. -/
def route1792 : Chain :=
  ⟨⟨78090500599570, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78090500599570 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 8275127 (mod 8388608): B = 78093897985810 (mod 79164837199872), clock 43, endpoint 92869613120 + 94143178827 z. -/
def route1793 : Chain :=
  ⟨⟨78093897985810, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78093897985810 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 8275149 (mod 8388608): B = 78094105603858 (mod 79164837199872), clock 43, endpoint 30956620007 + 31381059609 z. -/
def route1794 : Chain :=
  ⟨⟨78094105603858, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78094105603858 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 8275601 (mod 8388608): B = 78098371211026 (mod 79164837199872), clock 43, endpoint 30958310900 + 31381059609 z. -/
def route1795 : Chain :=
  ⟨⟨78098371211026, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78098371211026 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 8275646 (mod 8388608): B = 78098795884306 (mod 79164837199872), clock 43, endpoint 835878939500 + 847288609443 z. -/
def route1796 : Chain :=
  ⟨⟨78098795884306, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78098795884306 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 8276420 (mod 8388608): B = 78106100264722 (mod 79164837199872), clock 43, endpoint 2507871351341 + 2541865828329 z. -/
def route1797 : Chain :=
  ⟨⟨78106100264722, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78106100264722 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 8276552 (mod 8388608): B = 78107345973010 (mod 79164837199872), clock 43, endpoint 30961868510 + 31381059609 z. -/
def route1798 : Chain :=
  ⟨⟨78107345973010, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78107345973010 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 8277231 (mod 8388608): B = 78113753820946 (mod 79164837199872), clock 43, endpoint 2508117095729 + 2541865828329 z. -/
def route1799 : Chain :=
  ⟨⟨78113753820946, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78113753820946 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 8277355 (mod 8388608): B = 78114924031762 (mod 79164837199872), clock 43, endpoint 92894617388 + 94143178827 z. -/
def route1800 : Chain :=
  ⟨⟨78114924031762, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78114924031762 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 8277482 (mod 8388608): B = 78116122554130 (mod 79164837199872), clock 43, endpoint 30965347559 + 31381059609 z. -/
def route1801 : Chain :=
  ⟨⟨78116122554130, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78116122554130 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 8278379 (mod 8388608): B = 78124587708178 (mod 79164837199872), clock 43, endpoint 278718328424 + 282429536481 z. -/
def route1802 : Chain :=
  ⟨⟨78124587708178, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78124587708178 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 8278796 (mod 8388608): B = 78128523013906 (mod 79164837199872), clock 43, endpoint 278732368073 + 282429536481 z. -/
def route1803 : Chain :=
  ⟨⟨78128523013906, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78128523013906 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 8278900 (mod 8388608): B = 78129504481042 (mod 79164837199872), clock 43, endpoint 278735869568 + 282429536481 z. -/
def route1804 : Chain :=
  ⟨⟨78129504481042, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78129504481042 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 8279073 (mod 8388608): B = 78131137113874 (mod 79164837199872), clock 43, endpoint 836225082512 + 847288609443 z. -/
def route1805 : Chain :=
  ⟨⟨78131137113874, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78131137113874 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 8279086 (mod 8388608): B = 78131259797266 (mod 79164837199872), clock 43, endpoint 278742131858 + 282429536481 z. -/
def route1806 : Chain :=
  ⟨⟨78131259797266, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78131259797266 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 8279180 (mod 8388608): B = 78132146892562 (mod 79164837199872), clock 43, endpoint 836235890012 + 847288609443 z. -/
def route1807 : Chain :=
  ⟨⟨78132146892562, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78132146892562 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 8279354 (mod 8388608): B = 78133788962578 (mod 79164837199872), clock 43, endpoint 278751154943 + 282429536481 z. -/
def route1808 : Chain :=
  ⟨⟨78133788962578, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78133788962578 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 8279579 (mod 8388608): B = 78135912328978 (mod 79164837199872), clock 43, endpoint 836276190878 + 847288609443 z. -/
def route1809 : Chain :=
  ⟨⟨78135912328978, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78135912328978 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 8279850 (mod 8388608): B = 78138469805842 (mod 79164837199872), clock 43, endpoint 30974206043 + 31381059609 z. -/
def route1810 : Chain :=
  ⟨⟨78138469805842, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78138469805842 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 8280188 (mod 8388608): B = 78141659574034 (mod 79164837199872), clock 43, endpoint 278779234241 + 282429536481 z. -/
def route1811 : Chain :=
  ⟨⟨78141659574034, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78141659574034 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 8280467 (mod 8388608): B = 78144292548370 (mod 79164837199872), clock 43, endpoint 278788627676 + 282429536481 z. -/
def route1812 : Chain :=
  ⟨⟨78144292548370, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78144292548370 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 8280664 (mod 8388608): B = 78146151673618 (mod 79164837199872), clock 43, endpoint 278795260316 + 282429536481 z. -/
def route1813 : Chain :=
  ⟨⟨78146151673618, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78146151673618 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 8280753 (mod 8388608): B = 78146991582994 (mod 79164837199872), clock 43, endpoint 10325861363 + 10460353203 z. -/
def route1814 : Chain :=
  ⟨⟨78146991582994, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78146991582994 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 8281289 (mod 8388608): B = 78152049913618 (mod 79164837199872), clock 43, endpoint 92938767653 + 94143178827 z. -/
def route1815 : Chain :=
  ⟨⟨78152049913618, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78152049913618 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 8281327 (mod 8388608): B = 78152408526610 (mod 79164837199872), clock 43, endpoint 92939194118 + 94143178827 z. -/
def route1816 : Chain :=
  ⟨⟨78152408526610, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78152408526610 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 8281594 (mod 8388608): B = 78154928254738 (mod 79164837199872), clock 43, endpoint 30980730197 + 31381059609 z. -/
def route1817 : Chain :=
  ⟨⟨78154928254738, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78154928254738 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 8282287 (mod 8388608): B = 78161468223250 (mod 79164837199872), clock 43, endpoint 3442591406 + 3486784401 z. -/
def route1818 : Chain :=
  ⟨⟨78161468223250, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78161468223250 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 8282679 (mod 8388608): B = 78165167599378 (mod 79164837199872), clock 43, endpoint 92954367263 + 94143178827 z. -/
def route1819 : Chain :=
  ⟨⟨78165167599378, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78165167599378 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 8282941 (mod 8388608): B = 78167640141586 (mod 79164837199872), clock 43, endpoint 278871922865 + 282429536481 z. -/
def route1820 : Chain :=
  ⟨⟨78167640141586, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78167640141586 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 8282958 (mod 8388608): B = 78167800573714 (mod 79164837199872), clock 43, endpoint 92957498408 + 94143178827 z. -/
def route1821 : Chain :=
  ⟨⟨78167800573714, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78167800573714 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 8283011 (mod 8388608): B = 78168300744466 (mod 79164837199872), clock 43, endpoint 2509868516744 + 2541865828329 z. -/
def route1822 : Chain :=
  ⟨⟨78168300744466, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78168300744466 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 8283482 (mod 8388608): B = 78172745658130 (mod 79164837199872), clock 43, endpoint 92963379125 + 94143178827 z. -/
def route1823 : Chain :=
  ⟨⟨78172745658130, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78172745658130 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 8283969 (mod 8388608): B = 78177341566738 (mod 79164837199872), clock 43, endpoint 92968844600 + 94143178827 z. -/
def route1824 : Chain :=
  ⟨⟨78177341566738, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78177341566738 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 8284087 (mod 8388608): B = 78178455154450 (mod 79164837199872), clock 43, endpoint 2510194559834 + 2541865828329 z. -/
def route1825 : Chain :=
  ⟨⟨78178455154450, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78178455154450 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 8284336 (mod 8388608): B = 78180805013266 (mod 79164837199872), clock 43, endpoint 836756670107 + 847288609443 z. -/
def route1826 : Chain :=
  ⟨⟨78180805013266, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78180805013266 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 8284611 (mod 8388608): B = 78183400238866 (mod 79164837199872), clock 43, endpoint 2510353339175 + 2541865828329 z. -/
def route1827 : Chain :=
  ⟨⟨78183400238866, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78183400238866 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 8285080 (mod 8388608): B = 78187826278162 (mod 79164837199872), clock 43, endpoint 836831817587 + 847288609443 z. -/
def route1828 : Chain :=
  ⟨⟨78187826278162, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78187826278162 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 8285526 (mod 8388608): B = 78192035262226 (mod 79164837199872), clock 43, endpoint 278958955223 + 282429536481 z. -/
def route1829 : Chain :=
  ⟨⟨78192035262226, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78192035262226 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 8285627 (mod 8388608): B = 78192988417810 (mod 79164837199872), clock 43, endpoint 30995817302 + 31381059609 z. -/
def route1830 : Chain :=
  ⟨⟨78192988417810, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78192988417810 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 8285847 (mod 8388608): B = 78195064598290 (mod 79164837199872), clock 43, endpoint 92989920908 + 94143178827 z. -/
def route1831 : Chain :=
  ⟨⟨78195064598290, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78195064598290 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 8286038 (mod 8388608): B = 78196867100434 (mod 79164837199872), clock 43, endpoint 278976193355 + 282429536481 z. -/
def route1832 : Chain :=
  ⟨⟨78196867100434, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78196867100434 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 8286208 (mod 8388608): B = 78198471421714 (mod 79164837199872), clock 43, endpoint 836945750855 + 847288609443 z. -/
def route1833 : Chain :=
  ⟨⟨78198471421714, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78198471421714 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 8286547 (mod 8388608): B = 78201670627090 (mod 79164837199872), clock 43, endpoint 278993330480 + 282429536481 z. -/
def route1834 : Chain :=
  ⟨⟨78201670627090, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78201670627090 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 8287446 (mod 8388608): B = 78210154655506 (mod 79164837199872), clock 43, endpoint 837070794641 + 847288609443 z. -/
def route1835 : Chain :=
  ⟨⟨78210154655506, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78210154655506 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 8287453 (mod 8388608): B = 78210220715794 (mod 79164837199872), clock 43, endpoint 279023833892 + 282429536481 z. -/
def route1836 : Chain :=
  ⟨⟨78210220715794, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78210220715794 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 8288195 (mod 8388608): B = 78217223106322 (mod 79164837199872), clock 43, endpoint 279048815714 + 282429536481 z. -/
def route1837 : Chain :=
  ⟨⟨78217223106322, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78217223106322 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 8288495 (mod 8388608): B = 78220054261522 (mod 79164837199872), clock 43, endpoint 93019638728 + 94143178827 z. -/
def route1838 : Chain :=
  ⟨⟨78220054261522, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78220054261522 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 8288546 (mod 8388608): B = 78220535557906 (mod 79164837199872), clock 43, endpoint 279060633263 + 282429536481 z. -/
def route1839 : Chain :=
  ⟨⟨78220535557906, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78220535557906 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 8288659 (mod 8388608): B = 78221601959698 (mod 79164837199872), clock 43, endpoint 279064437770 + 282429536481 z. -/
def route1840 : Chain :=
  ⟨⟨78221601959698, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78221601959698 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 8289771 (mod 8388608): B = 78232096108306 (mod 79164837199872), clock 43, endpoint 31011319649 + 31381059609 z. -/
def route1841 : Chain :=
  ⟨⟨78232096108306, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78232096108306 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 8290222 (mod 8388608): B = 78236352278290 (mod 79164837199872), clock 43, endpoint 3445889645 + 3486784401 z. -/
def route1842 : Chain :=
  ⟨⟨78236352278290, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78236352278290 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 8290397 (mod 8388608): B = 78238003785490 (mod 79164837199872), clock 43, endpoint 10337887154 + 10460353203 z. -/
def route1843 : Chain :=
  ⟨⟨78238003785490, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78238003785490 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 8290504 (mod 8388608): B = 78239013564178 (mod 79164837199872), clock 43, endpoint 279126555644 + 282429536481 z. -/
def route1844 : Chain :=
  ⟨⟨78239013564178, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78239013564178 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 8291057 (mod 8388608): B = 78244232326930 (mod 79164837199872), clock 43, endpoint 31016130464 + 31381059609 z. -/
def route1845 : Chain :=
  ⟨⟨78244232326930, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78244232326930 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 8291591 (mod 8388608): B = 78249271783186 (mod 79164837199872), clock 43, endpoint 31018128113 + 31381059609 z. -/
def route1846 : Chain :=
  ⟨⟨78249271783186, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78249271783186 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 8292130 (mod 8388608): B = 78254358425362 (mod 79164837199872), clock 43, endpoint 279181300178 + 282429536481 z. -/
def route1847 : Chain :=
  ⟨⟨78254358425362, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78254358425362 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 8292173 (mod 8388608): B = 78254764224274 (mod 79164837199872), clock 43, endpoint 10340101775 + 10460353203 z. -/
def route1848 : Chain :=
  ⟨⟨78254764224274, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78254764224274 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 8292313 (mod 8388608): B = 78256085430034 (mod 79164837199872), clock 43, endpoint 3446758784 + 3486784401 z. -/
def route1849 : Chain :=
  ⟨⟨78256085430034, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78256085430034 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 8292372 (mod 8388608): B = 78256642223890 (mod 79164837199872), clock 43, endpoint 279189447887 + 282429536481 z. -/
def route1850 : Chain :=
  ⟨⟨78256642223890, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78256642223890 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 8292830 (mod 8388608): B = 78260964454162 (mod 79164837199872), clock 43, endpoint 837614603801 + 847288609443 z. -/
def route1851 : Chain :=
  ⟨⟨78260964454162, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78260964454162 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 8293785 (mod 8388608): B = 78269976964882 (mod 79164837199872), clock 43, endpoint 93079007030 + 94143178827 z. -/
def route1852 : Chain :=
  ⟨⟨78269976964882, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78269976964882 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 8293995 (mod 8388608): B = 78271958773522 (mod 79164837199872), clock 43, endpoint 93081363806 + 94143178827 z. -/
def route1853 : Chain :=
  ⟨⟨78271958773522, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78271958773522 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 8294130 (mod 8388608): B = 78273232793362 (mod 79164837199872), clock 43, endpoint 837745909877 + 847288609443 z. -/
def route1854 : Chain :=
  ⟨⟨78273232793362, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78273232793362 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 8294288 (mod 8388608): B = 78274723868434 (mod 79164837199872), clock 43, endpoint 279253956206 + 282429536481 z. -/
def route1855 : Chain :=
  ⟨⟨78274723868434, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78274723868434 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 8294292 (mod 8388608): B = 78274761617170 (mod 79164837199872), clock 43, endpoint 837762272633 + 847288609443 z. -/
def route1856 : Chain :=
  ⟨⟨78274761617170, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78274761617170 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 8294652 (mod 8388608): B = 78278159003410 (mod 79164837199872), clock 43, endpoint 837798634316 + 847288609443 z. -/
def route1857 : Chain :=
  ⟨⟨78278159003410, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78278159003410 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 8294655 (mod 8388608): B = 78278187314962 (mod 79164837199872), clock 43, endpoint 93088770815 + 94143178827 z. -/
def route1858 : Chain :=
  ⟨⟨78278187314962, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78278187314962 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 8294675 (mod 8388608): B = 78278376058642 (mod 79164837199872), clock 43, endpoint 837800957423 + 847288609443 z. -/
def route1859 : Chain :=
  ⟨⟨78278376058642, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78278376058642 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 8294857 (mod 8388608): B = 78280093626130 (mod 79164837199872), clock 43, endpoint 31030345937 + 31381059609 z. -/
def route1860 : Chain :=
  ⟨⟨78280093626130, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78280093626130 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 8294889 (mod 8388608): B = 78280395616018 (mod 79164837199872), clock 43, endpoint 31030465646 + 31381059609 z. -/
def route1861 : Chain :=
  ⟨⟨78280395616018, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78280395616018 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 8295247 (mod 8388608): B = 78283774127890 (mod 79164837199872), clock 43, endpoint 93095414678 + 94143178827 z. -/
def route1862 : Chain :=
  ⟨⟨78283774127890, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78283774127890 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 8295351 (mod 8388608): B = 78284755595026 (mod 79164837199872), clock 43, endpoint 93096581843 + 94143178827 z. -/
def route1863 : Chain :=
  ⟨⟨78284755595026, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78284755595026 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 8295705 (mod 8388608): B = 78288096358162 (mod 79164837199872), clock 43, endpoint 10344506078 + 10460353203 z. -/
def route1864 : Chain :=
  ⟨⟨78288096358162, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78288096358162 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 8296155 (mod 8388608): B = 78292343090962 (mod 79164837199872), clock 43, endpoint 279316814780 + 282429536481 z. -/
def route1865 : Chain :=
  ⟨⟨78292343090962, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78292343090962 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 8296387 (mod 8388608): B = 78294532517650 (mod 79164837199872), clock 43, endpoint 279324625808 + 282429536481 z. -/
def route1866 : Chain :=
  ⟨⟨78294532517650, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78294532517650 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 8296910 (mod 8388608): B = 78299468164882 (mod 79164837199872), clock 43, endpoint 31038026033 + 31381059609 z. -/
def route1867 : Chain :=
  ⟨⟨78299468164882, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78299468164882 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 8297143 (mod 8388608): B = 78301667028754 (mod 79164837199872), clock 43, endpoint 279350078987 + 282429536481 z. -/
def route1868 : Chain :=
  ⟨⟨78301667028754, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78301667028754 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 8297335 (mod 8388608): B = 78303478968082 (mod 79164837199872), clock 43, endpoint 93118847762 + 94143178827 z. -/
def route1869 : Chain :=
  ⟨⟨78303478968082, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78303478968082 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 8297824 (mod 8388608): B = 78308093751058 (mod 79164837199872), clock 43, endpoint 93124335683 + 94143178827 z. -/
def route1870 : Chain :=
  ⟨⟨78308093751058, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78308093751058 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 8297855 (mod 8388608): B = 78308386303762 (mod 79164837199872), clock 43, endpoint 838122152285 + 847288609443 z. -/
def route1871 : Chain :=
  ⟨⟨78308386303762, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78308386303762 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 8298409 (mod 8388608): B = 78313614503698 (mod 79164837199872), clock 43, endpoint 31043633663 + 31381059609 z. -/
def route1872 : Chain :=
  ⟨⟨78313614503698, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78313614503698 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 8298615 (mod 8388608): B = 78315558563602 (mod 79164837199872), clock 43, endpoint 279399638612 + 282429536481 z. -/
def route1873 : Chain :=
  ⟨⟨78315558563602, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78315558563602 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 8299131 (mod 8388608): B = 78320428150546 (mod 79164837199872), clock 43, endpoint 838251034247 + 847288609443 z. -/
def route1874 : Chain :=
  ⟨⟨78320428150546, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78320428150546 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 8299520 (mod 8388608): B = 78324099215122 (mod 79164837199872), clock 43, endpoint 279430108355 + 282429536481 z. -/
def route1875 : Chain :=
  ⟨⟨78324099215122, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78324099215122 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 8299716 (mod 8388608): B = 78325948903186 (mod 79164837199872), clock 43, endpoint 838310121980 + 847288609443 z. -/
def route1876 : Chain :=
  ⟨⟨78325948903186, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78325948903186 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 8299938 (mod 8388608): B = 78328043958034 (mod 79164837199872), clock 43, endpoint 279444181673 + 282429536481 z. -/
def route1877 : Chain :=
  ⟨⟨78328043958034, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78328043958034 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 8299997 (mod 8388608): B = 78328600751890 (mod 79164837199872), clock 43, endpoint 279446168099 + 282429536481 z. -/
def route1878 : Chain :=
  ⟨⟨78328600751890, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78328600751890 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 8300240 (mod 8388608): B = 78330893987602 (mod 79164837199872), clock 43, endpoint 279454349477 + 282429536481 z. -/
def route1879 : Chain :=
  ⟨⟨78330893987602, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78330893987602 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 8300988 (mod 8388608): B = 78337953001234 (mod 79164837199872), clock 43, endpoint 838438599926 + 847288609443 z. -/
def route1880 : Chain :=
  ⟨⟨78337953001234, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78337953001234 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 8301164 (mod 8388608): B = 78339613945618 (mod 79164837199872), clock 43, endpoint 93161819639 + 94143178827 z. -/
def route1881 : Chain :=
  ⟨⟨78339613945618, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78339613945618 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 8301527 (mod 8388608): B = 78343039643410 (mod 79164837199872), clock 43, endpoint 2515479124331 + 2541865828329 z. -/
def route1882 : Chain :=
  ⟨⟨78343039643410, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78343039643410 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 8301758 (mod 8388608): B = 78345219632914 (mod 79164837199872), clock 43, endpoint 93168485948 + 94143178827 z. -/
def route1883 : Chain :=
  ⟨⟨78345219632914, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78345219632914 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 8301885 (mod 8388608): B = 78346418155282 (mod 79164837199872), clock 43, endpoint 31056637079 + 31381059609 z. -/
def route1884 : Chain :=
  ⟨⟨78346418155282, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78346418155282 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 8301981 (mod 8388608): B = 78347324124946 (mod 79164837199872), clock 43, endpoint 2515616692706 + 2541865828329 z. -/
def route1885 : Chain :=
  ⟨⟨78347324124946, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78347324124946 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 8302051 (mod 8388608): B = 78347984727826 (mod 79164837199872), clock 43, endpoint 838545967892 + 847288609443 z. -/
def route1886 : Chain :=
  ⟨⟨78347984727826, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78347984727826 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 8302102 (mod 8388608): B = 78348466024210 (mod 79164837199872), clock 43, endpoint 838551119132 + 847288609443 z. -/
def route1887 : Chain :=
  ⟨⟨78348466024210, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78348466024210 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 8302955 (mod 8388608): B = 78356515942162 (mod 79164837199872), clock 43, endpoint 2515911828356 + 2541865828329 z. -/
def route1888 : Chain :=
  ⟨⟨78356515942162, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78356515942162 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 8303007 (mod 8388608): B = 78357006675730 (mod 79164837199872), clock 43, endpoint 3451203821 + 3486784401 z. -/
def route1889 : Chain :=
  ⟨⟨78357006675730, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78357006675730 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 8303188 (mod 8388608): B = 78358714806034 (mod 79164837199872), clock 43, endpoint 838660810205 + 847288609443 z. -/
def route1890 : Chain :=
  ⟨⟨78358714806034, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78358714806034 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 8303325 (mod 8388608): B = 78360007700242 (mod 79164837199872), clock 43, endpoint 10354007999 + 10460353203 z. -/
def route1891 : Chain :=
  ⟨⟨78360007700242, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78360007700242 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 8303547 (mod 8388608): B = 78362102755090 (mod 79164837199872), clock 43, endpoint 279565690295 + 282429536481 z. -/
def route1892 : Chain :=
  ⟨⟨78362102755090, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78362102755090 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 8303881 (mod 8388608): B = 78365254774546 (mod 79164837199872), clock 43, endpoint 93192311828 + 94143178827 z. -/
def route1893 : Chain :=
  ⟨⟨78365254774546, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78365254774546 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 8304150 (mod 8388608): B = 78367793377042 (mod 79164837199872), clock 43, endpoint 279585992234 + 282429536481 z. -/
def route1894 : Chain :=
  ⟨⟨78367793377042, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78367793377042 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 8304600 (mod 8388608): B = 78372040109842 (mod 79164837199872), clock 43, endpoint 31066793660 + 31381059609 z. -/
def route1895 : Chain :=
  ⟨⟨78372040109842, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78372040109842 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 8304626 (mod 8388608): B = 78372285476626 (mod 79164837199872), clock 43, endpoint 2516418164783 + 2541865828329 z. -/
def route1896 : Chain :=
  ⟨⟨78372285476626, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78372285476626 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 8304801 (mod 8388608): B = 78373936983826 (mod 79164837199872), clock 43, endpoint 279607910249 + 282429536481 z. -/
def route1897 : Chain :=
  ⟨⟨78373936983826, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78373936983826 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 8305087 (mod 8388608): B = 78376636018450 (mod 79164837199872), clock 43, endpoint 31068615485 + 31381059609 z. -/
def route1898 : Chain :=
  ⟨⟨78376636018450, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78376636018450 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 8305200 (mod 8388608): B = 78377702420242 (mod 79164837199872), clock 43, endpoint 838864031609 + 847288609443 z. -/
def route1899 : Chain :=
  ⟨⟨78377702420242, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78377702420242 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 8305246 (mod 8388608): B = 78378136530706 (mod 79164837199872), clock 43, endpoint 838868677823 + 847288609443 z. -/
def route1900 : Chain :=
  ⟨⟨78378136530706, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78378136530706 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 8305427 (mod 8388608): B = 78379844661010 (mod 79164837199872), clock 43, endpoint 279628986557 + 282429536481 z. -/
def route1901 : Chain :=
  ⟨⟨78379844661010, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78379844661010 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 8305438 (mod 8388608): B = 78379948470034 (mod 79164837199872), clock 43, endpoint 279629356907 + 282429536481 z. -/
def route1902 : Chain :=
  ⟨⟨78379948470034, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78379948470034 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 8306026 (mod 8388608): B = 78385497534226 (mod 79164837199872), clock 43, endpoint 31072128203 + 31381059609 z. -/
def route1903 : Chain :=
  ⟨⟨78385497534226, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78385497534226 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 8306142 (mod 8388608): B = 78386592247570 (mod 79164837199872), clock 43, endpoint 93217686446 + 94143178827 z. -/
def route1904 : Chain :=
  ⟨⟨78386592247570, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78386592247570 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 8306302 (mod 8388608): B = 78388102197010 (mod 79164837199872), clock 43, endpoint 838975338758 + 847288609443 z. -/
def route1905 : Chain :=
  ⟨⟨78388102197010, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78388102197010 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 8306337 (mod 8388608): B = 78388432498450 (mod 79164837199872), clock 43, endpoint 838978873922 + 847288609443 z. -/
def route1906 : Chain :=
  ⟨⟨78388432498450, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78388432498450 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 8306343 (mod 8388608): B = 78388489121554 (mod 79164837199872), clock 43, endpoint 10357771358 + 10460353203 z. -/
def route1907 : Chain :=
  ⟨⟨78388489121554, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78388489121554 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 8306481 (mod 8388608): B = 78389791452946 (mod 79164837199872), clock 43, endpoint 31073830319 + 31381059609 z. -/
def route1908 : Chain :=
  ⟨⟨78389791452946, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78389791452946 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 8306649 (mod 8388608): B = 78391376899858 (mod 79164837199872), clock 43, endpoint 93223376381 + 94143178827 z. -/
def route1909 : Chain :=
  ⟨⟨78391376899858, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78391376899858 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 8306940 (mod 8388608): B = 78394123120402 (mod 79164837199872), clock 43, endpoint 7551358017653 + 7625597484987 z. -/
def route1910 : Chain :=
  ⟨⟨78394123120402, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78394123120402 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 8307169 (mod 8388608): B = 78396284235538 (mod 79164837199872), clock 43, endpoint 279687636605 + 282429536481 z. -/
def route1911 : Chain :=
  ⟨⟨78396284235538, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78396284235538 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 8307179 (mod 8388608): B = 78396378607378 (mod 79164837199872), clock 43, endpoint 279687973286 + 282429536481 z. -/
def route1912 : Chain :=
  ⟨⟨78396378607378, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78396378607378 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 8307794 (mod 8388608): B = 78402182475538 (mod 79164837199872), clock 43, endpoint 279708679244 + 282429536481 z. -/
def route1913 : Chain :=
  ⟨⟨78402182475538, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78402182475538 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 8308324 (mod 8388608): B = 78407184183058 (mod 79164837199872), clock 43, endpoint 31080724823 + 31381059609 z. -/
def route1914 : Chain :=
  ⟨⟨78407184183058, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78407184183058 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 8308432 (mod 8388608): B = 78408203398930 (mod 79164837199872), clock 43, endpoint 279730159571 + 282429536481 z. -/
def route1915 : Chain :=
  ⟨⟨78408203398930, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78408203398930 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 8308500 (mod 8388608): B = 78408845127442 (mod 79164837199872), clock 43, endpoint 839197347029 + 847288609443 z. -/
def route1916 : Chain :=
  ⟨⟨78408845127442, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78408845127442 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 8308736 (mod 8388608): B = 78411072302866 (mod 79164837199872), clock 43, endpoint 839221184132 + 847288609443 z. -/
def route1917 : Chain :=
  ⟨⟨78411072302866, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78411072302866 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 8309231 (mod 8388608): B = 78415743708946 (mod 79164837199872), clock 43, endpoint 31084117832 + 31381059609 z. -/
def route1918 : Chain :=
  ⟨⟨78415743708946, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78415743708946 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 8309431 (mod 8388608): B = 78417631145746 (mod 79164837199872), clock 43, endpoint 279763794128 + 282429536481 z. -/
def route1919 : Chain :=
  ⟨⟨78417631145746, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78417631145746 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 8309543 (mod 8388608): B = 78418688110354 (mod 79164837199872), clock 43, endpoint 31085284997 + 31381059609 z. -/
def route1920 : Chain :=
  ⟨⟨78418688110354, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78418688110354 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 8309906 (mod 8388608): B = 78422113808146 (mod 79164837199872), clock 43, endpoint 93259928846 + 94143178827 z. -/
def route1921 : Chain :=
  ⟨⟨78422113808146, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78422113808146 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 8310416 (mod 8388608): B = 78426926771986 (mod 79164837199872), clock 43, endpoint 279796957328 + 282429536481 z. -/
def route1922 : Chain :=
  ⟨⟨78426926771986, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78426926771986 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 8310546 (mod 8388608): B = 78428153605906 (mod 79164837199872), clock 43, endpoint 279801334199 + 282429536481 z. -/
def route1923 : Chain :=
  ⟨⟨78428153605906, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78428153605906 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 8311423 (mod 8388608): B = 78436430016274 (mod 79164837199872), clock 43, endpoint 10364105972 + 10460353203 z. -/
def route1924 : Chain :=
  ⟨⟨78436430016274, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78436430016274 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 8311666 (mod 8388608): B = 78438723251986 (mod 79164837199872), clock 43, endpoint 31093226957 + 31381059609 z. -/
def route1925 : Chain :=
  ⟨⟨78438723251986, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78438723251986 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 8311739 (mod 8388608): B = 78439412166418 (mod 79164837199872), clock 43, endpoint 279841500389 + 282429536481 z. -/
def route1926 : Chain :=
  ⟨⟨78439412166418, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78439412166418 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 8311886 (mod 8388608): B = 78440799432466 (mod 79164837199872), clock 43, endpoint 93282149873 + 94143178827 z. -/
def route1927 : Chain :=
  ⟨⟨78440799432466, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78440799432466 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 8311887 (mod 8388608): B = 78440808869650 (mod 79164837199872), clock 43, endpoint 93282161096 + 94143178827 z. -/
def route1928 : Chain :=
  ⟨⟨78440808869650, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78440808869650 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 8311972 (mod 8388608): B = 78441611030290 (mod 79164837199872), clock 43, endpoint 279849345086 + 282429536481 z. -/
def route1929 : Chain :=
  ⟨⟨78441611030290, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78441611030290 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 8312153 (mod 8388608): B = 78443319160594 (mod 79164837199872), clock 43, endpoint 31095048782 + 31381059609 z. -/
def route1930 : Chain :=
  ⟨⟨78443319160594, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78443319160594 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 8312215 (mod 8388608): B = 78443904266002 (mod 79164837199872), clock 43, endpoint 279857526464 + 282429536481 z. -/
def route1931 : Chain :=
  ⟨⟨78443904266002, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78443904266002 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 8312339 (mod 8388608): B = 78445074476818 (mod 79164837199872), clock 43, endpoint 93287233775 + 94143178827 z. -/
def route1932 : Chain :=
  ⟨⟨78445074476818, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78445074476818 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 8312575 (mod 8388608): B = 78447301652242 (mod 79164837199872), clock 43, endpoint 279869647025 + 282429536481 z. -/
def route1933 : Chain :=
  ⟨⟨78447301652242, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78447301652242 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 8312706 (mod 8388608): B = 78448537923346 (mod 79164837199872), clock 43, endpoint 279874057562 + 282429536481 z. -/
def route1934 : Chain :=
  ⟨⟨78448537923346, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78448537923346 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 8312955 (mod 8388608): B = 78450887782162 (mod 79164837199872), clock 43, endpoint 839647322849 + 847288609443 z. -/
def route1935 : Chain :=
  ⟨⟨78450887782162, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78450887782162 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 8313040 (mod 8388608): B = 78451689942802 (mod 79164837199872), clock 43, endpoint 839655908246 + 847288609443 z. -/
def route1936 : Chain :=
  ⟨⟨78451689942802, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78451689942802 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 8313207 (mod 8388608): B = 78453265952530 (mod 79164837199872), clock 43, endpoint 839672776028 + 847288609443 z. -/
def route1937 : Chain :=
  ⟨⟨78453265952530, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78453265952530 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 8313447 (mod 8388608): B = 78455530876690 (mod 79164837199872), clock 43, endpoint 10366629842 + 10460353203 z. -/
def route1938 : Chain :=
  ⟨⟨78455530876690, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78455530876690 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 8313967 (mod 8388608): B = 78460438212370 (mod 79164837199872), clock 43, endpoint 31101834800 + 31381059609 z. -/
def route1939 : Chain :=
  ⟨⟨78460438212370, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78460438212370 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 8313999 (mod 8388608): B = 78460740202258 (mod 79164837199872), clock 43, endpoint 31101954509 + 31381059609 z. -/
def route1940 : Chain :=
  ⟨⟨78460740202258, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78460740202258 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 8314164 (mod 8388608): B = 78462297337618 (mod 79164837199872), clock 43, endpoint 279923145833 + 282429536481 z. -/
def route1941 : Chain :=
  ⟨⟨78462297337618, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78462297337618 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 8314286 (mod 8388608): B = 78463448674066 (mod 79164837199872), clock 43, endpoint 839781760070 + 847288609443 z. -/
def route1942 : Chain :=
  ⟨⟨78463448674066, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78463448674066 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 8314756 (mod 8388608): B = 78467884150546 (mod 79164837199872), clock 43, endpoint 279943077422 + 282429536481 z. -/
def route1943 : Chain :=
  ⟨⟨78467884150546, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78467884150546 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 8315298 (mod 8388608): B = 78472999104274 (mod 79164837199872), clock 43, endpoint 93320441867 + 94143178827 z. -/
def route1944 : Chain :=
  ⟨⟨78472999104274, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78472999104274 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 8315339 (mod 8388608): B = 78473386028818 (mod 79164837199872), clock 43, endpoint 93320902001 + 94143178827 z. -/
def route1945 : Chain :=
  ⟨⟨78473386028818, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78473386028818 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 8315611 (mod 8388608): B = 78475952942866 (mod 79164837199872), clock 43, endpoint 93323954585 + 94143178827 z. -/
def route1946 : Chain :=
  ⟨⟨78475952942866, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78475952942866 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 8315890 (mod 8388608): B = 78478585917202 (mod 79164837199872), clock 43, endpoint 93327085730 + 94143178827 z. -/
def route1947 : Chain :=
  ⟨⟨78478585917202, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78478585917202 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 8316285 (mod 8388608): B = 78482313604882 (mod 79164837199872), clock 43, endpoint 93331518713 + 94143178827 z. -/
def route1948 : Chain :=
  ⟨⟨78482313604882, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78482313604882 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 8316307 (mod 8388608): B = 78482521222930 (mod 79164837199872), clock 43, endpoint 93331765613 + 94143178827 z. -/
def route1949 : Chain :=
  ⟨⟨78482521222930, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78482521222930 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 8316502 (mod 8388608): B = 78484361473810 (mod 79164837199872), clock 43, endpoint 840005586425 + 847288609443 z. -/
def route1950 : Chain :=
  ⟨⟨78484361473810, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78484361473810 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 8316535 (mod 8388608): B = 78484672900882 (mod 79164837199872), clock 43, endpoint 280002973193 + 282429536481 z. -/
def route1951 : Chain :=
  ⟨⟨78484672900882, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78484672900882 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 8316760 (mod 8388608): B = 78486796267282 (mod 79164837199872), clock 43, endpoint 93336849515 + 94143178827 z. -/
def route1952 : Chain :=
  ⟨⟨78486796267282, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78486796267282 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 8317129 (mod 8388608): B = 78490278588178 (mod 79164837199872), clock 43, endpoint 840068916356 + 847288609443 z. -/
def route1953 : Chain :=
  ⟨⟨78490278588178, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78490278588178 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 8317577 (mod 8388608): B = 78494506446610 (mod 79164837199872), clock 43, endpoint 280038055484 + 282429536481 z. -/
def route1954 : Chain :=
  ⟨⟨78494506446610, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78494506446610 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 8317863 (mod 8388608): B = 78497205481234 (mod 79164837199872), clock 43, endpoint 31116409400 + 31381059609 z. -/
def route1955 : Chain :=
  ⟨⟨78497205481234, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78497205481234 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 8317943 (mod 8388608): B = 78497960455954 (mod 79164837199872), clock 43, endpoint 93350126018 + 94143178827 z. -/
def route1956 : Chain :=
  ⟨⟨78497960455954, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78497960455954 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 8317965 (mod 8388608): B = 78498168074002 (mod 79164837199872), clock 43, endpoint 280051118759 + 282429536481 z. -/
def route1957 : Chain :=
  ⟨⟨78498168074002, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78498168074002 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 8317987 (mod 8388608): B = 78498375692050 (mod 79164837199872), clock 43, endpoint 840155578364 + 847288609443 z. -/
def route1958 : Chain :=
  ⟨⟨78498375692050, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78498375692050 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 8318772 (mod 8388608): B = 78505783881490 (mod 79164837199872), clock 43, endpoint 840234867032 + 847288609443 z. -/
def route1959 : Chain :=
  ⟨⟨78505783881490, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78505783881490 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 8318850 (mod 8388608): B = 78506519981842 (mod 79164837199872), clock 43, endpoint 93360305045 + 94143178827 z. -/
def route1960 : Chain :=
  ⟨⟨78506519981842, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78506519981842 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 8319282 (mod 8388608): B = 78510596845330 (mod 79164837199872), clock 43, endpoint 2520859138247 + 2541865828329 z. -/
def route1961 : Chain :=
  ⟨⟨78510596845330, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78510596845330 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 8319289 (mod 8388608): B = 78510662905618 (mod 79164837199872), clock 43, endpoint 31121743943 + 31381059609 z. -/
def route1962 : Chain :=
  ⟨⟨78510662905618, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78510662905618 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 8319442 (mod 8388608): B = 78512106794770 (mod 79164837199872), clock 43, endpoint 93366948908 + 94143178827 z. -/
def route1963 : Chain :=
  ⟨⟨78512106794770, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78512106794770 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 8319510 (mod 8388608): B = 78512748523282 (mod 79164837199872), clock 43, endpoint 93367712054 + 94143178827 z. -/
def route1964 : Chain :=
  ⟨⟨78512748523282, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78512748523282 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 8319645 (mod 8388608): B = 78514022543122 (mod 79164837199872), clock 43, endpoint 31123075709 + 31381059609 z. -/
def route1965 : Chain :=
  ⟨⟨78514022543122, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78514022543122 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 8320137 (mod 8388608): B = 78518665637650 (mod 79164837199872), clock 43, endpoint 93374748713 + 94143178827 z. -/
def route1966 : Chain :=
  ⟨⟨78518665637650, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78518665637650 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 8320231 (mod 8388608): B = 78519552732946 (mod 79164837199872), clock 43, endpoint 31125267884 + 31381059609 z. -/
def route1967 : Chain :=
  ⟨⟨78519552732946, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78519552732946 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 8320366 (mod 8388608): B = 78520826752786 (mod 79164837199872), clock 43, endpoint 840395868482 + 847288609443 z. -/
def route1968 : Chain :=
  ⟨⟨78520826752786, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78520826752786 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 8320728 (mod 8388608): B = 78524243013394 (mod 79164837199872), clock 43, endpoint 93381381353 + 94143178827 z. -/
def route1969 : Chain :=
  ⟨⟨78524243013394, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78524243013394 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 8320763 (mod 8388608): B = 78524573314834 (mod 79164837199872), clock 43, endpoint 93381774149 + 94143178827 z. -/
def route1970 : Chain :=
  ⟨⟨78524573314834, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78524573314834 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 8320768 (mod 8388608): B = 78524620500754 (mod 79164837199872), clock 43, endpoint 840436472360 + 847288609443 z. -/
def route1971 : Chain :=
  ⟨⟨78524620500754, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78524620500754 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 8320918 (mod 8388608): B = 78526036078354 (mod 79164837199872), clock 43, endpoint 280150541021 + 282429536481 z. -/
def route1972 : Chain :=
  ⟨⟨78526036078354, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78526036078354 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 8321076 (mod 8388608): B = 78527527153426 (mod 79164837199872), clock 43, endpoint 93385286867 + 94143178827 z. -/
def route1973 : Chain :=
  ⟨⟨78527527153426, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78527527153426 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 8321449 (mod 8388608): B = 78531047223058 (mod 79164837199872), clock 43, endpoint 10376608106 + 10460353203 z. -/
def route1974 : Chain :=
  ⟨⟨78531047223058, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78531047223058 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 8321646 (mod 8388608): B = 78532906348306 (mod 79164837199872), clock 43, endpoint 840525154463 + 847288609443 z. -/
def route1975 : Chain :=
  ⟨⟨78532906348306, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78532906348306 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 8321998 (mod 8388608): B = 78536228237074 (mod 79164837199872), clock 43, endpoint 280186902704 + 282429536481 z. -/
def route1976 : Chain :=
  ⟨⟨78536228237074, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78536228237074 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 8322354 (mod 8388608): B = 78539587874578 (mod 79164837199872), clock 43, endpoint 840596665772 + 847288609443 z. -/
def route1977 : Chain :=
  ⟨⟨78539587874578, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78539587874578 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 8322832 (mod 8388608): B = 78544098848530 (mod 79164837199872), clock 43, endpoint 280214982002 + 282429536481 z. -/
def route1978 : Chain :=
  ⟨⟨78544098848530, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78544098848530 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 8323169 (mod 8388608): B = 78547279179538 (mod 79164837199872), clock 43, endpoint 93408776066 + 94143178827 z. -/
def route1979 : Chain :=
  ⟨⟨78547279179538, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78547279179538 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 8323374 (mod 8388608): B = 78549213802258 (mod 79164837199872), clock 43, endpoint 93411076727 + 94143178827 z. -/
def route1980 : Chain :=
  ⟨⟨78549213802258, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78549213802258 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 8323401 (mod 8388608): B = 78549468606226 (mod 79164837199872), clock 43, endpoint 280234139222 + 282429536481 z. -/
def route1981 : Chain :=
  ⟨⟨78549468606226, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78549468606226 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 8323703 (mod 8388608): B = 78552318635794 (mod 79164837199872), clock 43, endpoint 280244307026 + 282429536481 z. -/
def route1982 : Chain :=
  ⟨⟨78552318635794, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78552318635794 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 8323817 (mod 8388608): B = 78553394474770 (mod 79164837199872), clock 43, endpoint 10379560934 + 10460353203 z. -/
def route1983 : Chain :=
  ⟨⟨78553394474770, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78553394474770 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 8323896 (mod 8388608): B = 78554140012306 (mod 79164837199872), clock 43, endpoint 93416934998 + 94143178827 z. -/
def route1984 : Chain :=
  ⟨⟨78554140012306, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78554140012306 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 8324523 (mod 8388608): B = 78560057126674 (mod 79164837199872), clock 43, endpoint 93423971657 + 94143178827 z. -/
def route1985 : Chain :=
  ⟨⟨78560057126674, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78560057126674 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 8324735 (mod 8388608): B = 78562057809682 (mod 79164837199872), clock 43, endpoint 93426350879 + 94143178827 z. -/
def route1986 : Chain :=
  ⟨⟨78562057809682, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78562057809682 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 8324824 (mod 8388608): B = 78562897719058 (mod 79164837199872), clock 43, endpoint 31142449901 + 31381059609 z. -/
def route1987 : Chain :=
  ⟨⟨78562897719058, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78562897719058 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 8324957 (mod 8388608): B = 78564152864530 (mod 79164837199872), clock 43, endpoint 280286526980 + 282429536481 z. -/
def route1988 : Chain :=
  ⟨⟨78564152864530, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78564152864530 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 8325246 (mod 8388608): B = 78566880210706 (mod 79164837199872), clock 43, endpoint 280296257096 + 282429536481 z. -/
def route1989 : Chain :=
  ⟨⟨78566880210706, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78566880210706 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 8325251 (mod 8388608): B = 78566927396626 (mod 79164837199872), clock 43, endpoint 7568003486792 + 7625597484987 z. -/
def route1990 : Chain :=
  ⟨⟨78566927396626, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78566927396626 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 8325327 (mod 8388608): B = 78567644622610 (mod 79164837199872), clock 43, endpoint 93432994742 + 94143178827 z. -/
def route1991 : Chain :=
  ⟨⟨78567644622610, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78567644622610 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 8325626 (mod 8388608): B = 78570466340626 (mod 79164837199872), clock 43, endpoint 31145450114 + 31381059609 z. -/
def route1992 : Chain :=
  ⟨⟨78570466340626, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78570466340626 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 8325897 (mod 8388608): B = 78573023817490 (mod 79164837199872), clock 43, endpoint 280318175111 + 282429536481 z. -/
def route1993 : Chain :=
  ⟨⟨78573023817490, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78573023817490 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 8326116 (mod 8388608): B = 78575090560786 (mod 79164837199872), clock 43, endpoint 280325548451 + 282429536481 z. -/
def route1994 : Chain :=
  ⟨⟨78575090560786, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78575090560786 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 8326126 (mod 8388608): B = 78575184932626 (mod 79164837199872), clock 43, endpoint 93441961712 + 94143178827 z. -/
def route1995 : Chain :=
  ⟨⟨78575184932626, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78575184932626 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 8326635 (mod 8388608): B = 78579988459282 (mod 79164837199872), clock 43, endpoint 31149224696 + 31381059609 z. -/
def route1996 : Chain :=
  ⟨⟨78579988459282, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78579988459282 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 8328457 (mod 8388608): B = 78597183008530 (mod 79164837199872), clock 43, endpoint 93468121922 + 94143178827 z. -/
def route1997 : Chain :=
  ⟨⟨78597183008530, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78597183008530 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 8328500 (mod 8388608): B = 78597588807442 (mod 79164837199872), clock 43, endpoint 841217440493 + 847288609443 z. -/
def route1998 : Chain :=
  ⟨⟨78597588807442, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78597588807442 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 8328532 (mod 8388608): B = 78597890797330 (mod 79164837199872), clock 43, endpoint 841220672642 + 847288609443 z. -/
def route1999 : Chain :=
  ⟨⟨78597890797330, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78597890797330 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 8328630 (mod 8388608): B = 78598815641362 (mod 79164837199872), clock 43, endpoint 93470063456 + 94143178827 z. -/
def route2000 : Chain :=
  ⟨⟨78598815641362, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78598815641362 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 8328663 (mod 8388608): B = 78599127068434 (mod 79164837199872), clock 43, endpoint 841233904256 + 847288609443 z. -/
def route2001 : Chain :=
  ⟨⟨78599127068434, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78599127068434 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 8328736 (mod 8388608): B = 78599815982866 (mod 79164837199872), clock 43, endpoint 93471253067 + 94143178827 z. -/
def route2002 : Chain :=
  ⟨⟨78599815982866, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78599815982866 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 8328758 (mod 8388608): B = 78600023600914 (mod 79164837199872), clock 43, endpoint 31157166656 + 31381059609 z. -/
def route2003 : Chain :=
  ⟨⟨78600023600914, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78600023600914 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 8328793 (mod 8388608): B = 78600353902354 (mod 79164837199872), clock 43, endpoint 31157297588 + 31381059609 z. -/
def route2004 : Chain :=
  ⟨⟨78600353902354, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78600353902354 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 8328944 (mod 8388608): B = 78601778917138 (mod 79164837199872), clock 43, endpoint 93473587397 + 94143178827 z. -/
def route2005 : Chain :=
  ⟨⟨78601778917138, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78601778917138 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 8329020 (mod 8388608): B = 78602496143122 (mod 79164837199872), clock 43, endpoint 2523809888768 + 2541865828329 z. -/
def route2006 : Chain :=
  ⟨⟨78602496143122, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78602496143122 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 8329168 (mod 8388608): B = 78603892846354 (mod 79164837199872), clock 43, endpoint 280428303872 + 282429536481 z. -/
def route2007 : Chain :=
  ⟨⟨78603892846354, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78603892846354 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 8329594 (mod 8388608): B = 78607913086738 (mod 79164837199872), clock 43, endpoint 10386764687 + 10460353203 z. -/
def route2008 : Chain :=
  ⟨⟨78607913086738, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78607913086738 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 8329920 (mod 8388608): B = 78610989608722 (mod 79164837199872), clock 43, endpoint 93484540793 + 94143178827 z. -/
def route2009 : Chain :=
  ⟨⟨78610989608722, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78610989608722 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 8330615 (mod 8388608): B = 78617548451602 (mod 79164837199872), clock 43, endpoint 93492340598 + 94143178827 z. -/
def route2010 : Chain :=
  ⟨⟨78617548451602, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78617548451602 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 8330712 (mod 8388608): B = 78618463858450 (mod 79164837199872), clock 43, endpoint 31164476402 + 31381059609 z. -/
def route2011 : Chain :=
  ⟨⟨78618463858450, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78618463858450 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 8330897 (mod 8388608): B = 78620209737490 (mod 79164837199872), clock 43, endpoint 280486516232 + 282429536481 z. -/
def route2012 : Chain :=
  ⟨⟨78620209737490, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78620209737490 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 8331248 (mod 8388608): B = 78623522189074 (mod 79164837199872), clock 43, endpoint 2524485004004 + 2541865828329 z. -/
def route2013 : Chain :=
  ⟨⟨78623522189074, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78623522189074 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 8331276 (mod 8388608): B = 78623786430226 (mod 79164837199872), clock 43, endpoint 93499758830 + 94143178827 z. -/
def route2014 : Chain :=
  ⟨⟨78623786430226, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78623786430226 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 8331312 (mod 8388608): B = 78624126168850 (mod 79164837199872), clock 43, endpoint 841501465634 + 847288609443 z. -/
def route2015 : Chain :=
  ⟨⟨78624126168850, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78624126168850 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 8331521 (mod 8388608): B = 78626098540306 (mod 79164837199872), clock 43, endpoint 93502508402 + 94143178827 z. -/
def route2016 : Chain :=
  ⟨⟨78626098540306, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78626098540306 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 8331823 (mod 8388608): B = 78628948569874 (mod 79164837199872), clock 43, endpoint 31168632557 + 31381059609 z. -/
def route2017 : Chain :=
  ⟨⟨78628948569874, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78628948569874 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 8331838 (mod 8388608): B = 78629090127634 (mod 79164837199872), clock 43, endpoint 841554594092 + 847288609443 z. -/
def route2018 : Chain :=
  ⟨⟨78629090127634, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78629090127634 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 8332150 (mod 8388608): B = 78632034529042 (mod 79164837199872), clock 43, endpoint 280528702517 + 282429536481 z. -/
def route2019 : Chain :=
  ⟨⟨78632034529042, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78632034529042 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 8332511 (mod 8388608): B = 78635441352466 (mod 79164837199872), clock 43, endpoint 280540856747 + 282429536481 z. -/
def route2020 : Chain :=
  ⟨⟨78635441352466, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78635441352466 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 8332868 (mod 8388608): B = 78638810427154 (mod 79164837199872), clock 43, endpoint 841658628905 + 847288609443 z. -/
def route2021 : Chain :=
  ⟨⟨78638810427154, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78638810427154 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 8333102 (mod 8388608): B = 78641018728210 (mod 79164837199872), clock 43, endpoint 280560754667 + 282429536481 z. -/
def route2022 : Chain :=
  ⟨⟨78641018728210, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78641018728210 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 8333185 (mod 8388608): B = 78641802014482 (mod 79164837199872), clock 43, endpoint 31173727682 + 31381059609 z. -/
def route2023 : Chain :=
  ⟨⟨78641802014482, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78641802014482 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 8333738 (mod 8388608): B = 78647020777234 (mod 79164837199872), clock 43, endpoint 10391932136 + 10460353203 z. -/
def route2024 : Chain :=
  ⟨⟨78647020777234, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78647020777234 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 8333889 (mod 8388608): B = 78648445792018 (mod 79164837199872), clock 43, endpoint 93529083854 + 94143178827 z. -/
def route2025 : Chain :=
  ⟨⟨78648445792018, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78648445792018 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 8334564 (mod 8388608): B = 78654815891218 (mod 79164837199872), clock 43, endpoint 280609977611 + 282429536481 z. -/
def route2026 : Chain :=
  ⟨⟨78654815891218, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78654815891218 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 8334656 (mod 8388608): B = 78655684112146 (mod 79164837199872), clock 43, endpoint 93537691697 + 94143178827 z. -/
def route2027 : Chain :=
  ⟨⟨78655684112146, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78655684112146 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 8334680 (mod 8388608): B = 78655910604562 (mod 79164837199872), clock 43, endpoint 280613883125 + 282429536481 z. -/
def route2028 : Chain :=
  ⟨⟨78655910604562, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78655910604562 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 8334955 (mod 8388608): B = 78658505830162 (mod 79164837199872), clock 43, endpoint 31180349099 + 31381059609 z. -/
def route2029 : Chain :=
  ⟨⟨78658505830162, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78658505830162 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 8335017 (mod 8388608): B = 78659090935570 (mod 79164837199872), clock 43, endpoint 280625229317 + 282429536481 z. -/
def route2030 : Chain :=
  ⟨⟨78659090935570, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78659090935570 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 8335068 (mod 8388608): B = 78659572231954 (mod 79164837199872), clock 43, endpoint 841880839187 + 847288609443 z. -/
def route2031 : Chain :=
  ⟨⟨78659572231954, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78659572231954 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 8335105 (mod 8388608): B = 78659921407762 (mod 79164837199872), clock 43, endpoint 93542730707 + 94143178827 z. -/
def route2032 : Chain :=
  ⟨⟨78659921407762, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78659921407762 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 8335165 (mod 8388608): B = 78660487638802 (mod 79164837199872), clock 43, endpoint 31181134691 + 31381059609 z. -/
def route2033 : Chain :=
  ⟨⟨78660487638802, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78660487638802 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 8335385 (mod 8388608): B = 78662563819282 (mod 79164837199872), clock 43, endpoint 93545873075 + 94143178827 z. -/
def route2034 : Chain :=
  ⟨⟨78662563819282, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78662563819282 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 8335407 (mod 8388608): B = 78662771437330 (mod 79164837199872), clock 43, endpoint 10394013332 + 10460353203 z. -/
def route2035 : Chain :=
  ⟨⟨78662771437330, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78662771437330 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 8335558 (mod 8388608): B = 78664196452114 (mod 79164837199872), clock 43, endpoint 93547814609 + 94143178827 z. -/
def route2036 : Chain :=
  ⟨⟨78664196452114, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78664196452114 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 8335945 (mod 8388608): B = 78667848642322 (mod 79164837199872), clock 43, endpoint 93552157811 + 94143178827 z. -/
def route2037 : Chain :=
  ⟨⟨78667848642322, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78667848642322 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 8336079 (mod 8388608): B = 78669113224978 (mod 79164837199872), clock 43, endpoint 841982954915 + 847288609443 z. -/
def route2038 : Chain :=
  ⟨⟨78669113224978, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78669113224978 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 8336115 (mod 8388608): B = 78669452963602 (mod 79164837199872), clock 43, endpoint 93554065676 + 94143178827 z. -/
def route2039 : Chain :=
  ⟨⟨78669452963602, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78669452963602 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 8336268 (mod 8388608): B = 78670896852754 (mod 79164837199872), clock 43, endpoint 842002044794 + 847288609443 z. -/
def route2040 : Chain :=
  ⟨⟨78670896852754, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78670896852754 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 8336317 (mod 8388608): B = 78671359274770 (mod 79164837199872), clock 43, endpoint 31185444224 + 31381059609 z. -/
def route2041 : Chain :=
  ⟨⟨78671359274770, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78671359274770 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 8336384 (mod 8388608): B = 78671991566098 (mod 79164837199872), clock 43, endpoint 842013761336 + 847288609443 z. -/
def route2042 : Chain :=
  ⟨⟨78671991566098, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78671991566098 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 8336444 (mod 8388608): B = 78672557797138 (mod 79164837199872), clock 43, endpoint 280673273873 + 282429536481 z. -/
def route2043 : Chain :=
  ⟨⟨78672557797138, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78672557797138 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 8336580 (mod 8388608): B = 78673841254162 (mod 79164837199872), clock 43, endpoint 842033558252 + 847288609443 z. -/
def route2044 : Chain :=
  ⟨⟨78673841254162, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78673841254162 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 8336699 (mod 8388608): B = 78674964279058 (mod 79164837199872), clock 43, endpoint 31186873253 + 31381059609 z. -/
def route2045 : Chain :=
  ⟨⟨78674964279058, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78674964279058 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 8337047 (mod 8388608): B = 78678248419090 (mod 79164837199872), clock 43, endpoint 280693575812 + 282429536481 z. -/
def route2046 : Chain :=
  ⟨⟨78678248419090, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78678248419090 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 8337662 (mod 8388608): B = 78684052287250 (mod 79164837199872), clock 43, endpoint 280714281770 + 282429536481 z. -/
def route2047 : Chain :=
  ⟨⟨78684052287250, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78684052287250 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 8337716 (mod 8388608): B = 78684561895186 (mod 79164837199872), clock 43, endpoint 93572033285 + 94143178827 z. -/
def route2048 : Chain :=
  ⟨⟨78684561895186, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78684561895186 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 8337759 (mod 8388608): B = 78684967694098 (mod 79164837199872), clock 43, endpoint 93572515865 + 94143178827 z. -/
def route2049 : Chain :=
  ⟨⟨78684967694098, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78684967694098 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 8337979 (mod 8388608): B = 78687043874578 (mod 79164837199872), clock 43, endpoint 280724954600 + 282429536481 z. -/
def route2050 : Chain :=
  ⟨⟨78687043874578, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78687043874578 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 8338159 (mod 8388608): B = 78688742567698 (mod 79164837199872), clock 43, endpoint 10397444996 + 10460353203 z. -/
def route2051 : Chain :=
  ⟨⟨78688742567698, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78688742567698 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 8338323 (mod 8388608): B = 78690290265874 (mod 79164837199872), clock 43, endpoint 2526628828196 + 2541865828329 z. -/
def route2052 : Chain :=
  ⟨⟨78690290265874, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78690290265874 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 8338343 (mod 8388608): B = 78690479009554 (mod 79164837199872), clock 43, endpoint 93579069944 + 94143178827 z. -/
def route2053 : Chain :=
  ⟨⟨78690479009554, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78690479009554 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 8338603 (mod 8388608): B = 78692932677394 (mod 79164837199872), clock 43, endpoint 280745963570 + 282429536481 z. -/
def route2054 : Chain :=
  ⟨⟨78692932677394, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78692932677394 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 8338683 (mod 8388608): B = 78693687652114 (mod 79164837199872), clock 43, endpoint 280748657027 + 282429536481 z. -/
def route2055 : Chain :=
  ⟨⟨78693687652114, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78693687652114 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 8338784 (mod 8388608): B = 78694640807698 (mod 79164837199872), clock 43, endpoint 31194673058 + 31381059609 z. -/
def route2056 : Chain :=
  ⟨⟨78694640807698, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78694640807698 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 8339421 (mod 8388608): B = 78700652293906 (mod 79164837199872), clock 43, endpoint 842320512533 + 847288609443 z. -/
def route2057 : Chain :=
  ⟨⟨78700652293906, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78700652293906 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 8339535 (mod 8388608): B = 78701728132882 (mod 79164837199872), clock 43, endpoint 93592447454 + 94143178827 z. -/
def route2058 : Chain :=
  ⟨⟨78701728132882, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78701728132882 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 8339739 (mod 8388608): B = 78703653318418 (mod 79164837199872), clock 43, endpoint 280784210672 + 282429536481 z. -/
def route2059 : Chain :=
  ⟨⟨78703653318418, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78703653318418 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 8339785 (mod 8388608): B = 78704087428882 (mod 79164837199872), clock 43, endpoint 2527071834692 + 2541865828329 z. -/
def route2060 : Chain :=
  ⟨⟨78704087428882, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78704087428882 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 8339841 (mod 8388608): B = 78704615911186 (mod 79164837199872), clock 43, endpoint 93595881611 + 94143178827 z. -/
def route2061 : Chain :=
  ⟨⟨78704615911186, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78704615911186 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 8339945 (mod 8388608): B = 78705597378322 (mod 79164837199872), clock 43, endpoint 31199016260 + 31381059609 z. -/
def route2062 : Chain :=
  ⟨⟨78705597378322, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78705597378322 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 8340656 (mod 8388608): B = 78712307216146 (mod 79164837199872), clock 43, endpoint 280815084434 + 282429536481 z. -/
def route2063 : Chain :=
  ⟨⟨78712307216146, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78712307216146 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 8340843 (mod 8388608): B = 78714071969554 (mod 79164837199872), clock 43, endpoint 31202375600 + 31381059609 z. -/
def route2064 : Chain :=
  ⟨⟨78714071969554, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78714071969554 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 8341120 (mod 8388608): B = 78716686069522 (mod 79164837199872), clock 43, endpoint 280830706490 + 282429536481 z. -/
def route2065 : Chain :=
  ⟨⟨78716686069522, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78716686069522 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 8341362 (mod 8388608): B = 78718969868050 (mod 79164837199872), clock 43, endpoint 31204317134 + 31381059609 z. -/
def route2066 : Chain :=
  ⟨⟨78718969868050, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78718969868050 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 8341458 (mod 8388608): B = 78719875837714 (mod 79164837199872), clock 43, endpoint 280842086351 + 282429536481 z. -/
def route2067 : Chain :=
  ⟨⟨78719875837714, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78719875837714 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 8342049 (mod 8388608): B = 78725453213458 (mod 79164837199872), clock 43, endpoint 280861984271 + 282429536481 z. -/
def route2068 : Chain :=
  ⟨⟨78725453213458, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78725453213458 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 8342104 (mod 8388608): B = 78725972258578 (mod 79164837199872), clock 43, endpoint 93621278675 + 94143178827 z. -/
def route2069 : Chain :=
  ⟨⟨78725972258578, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78725972258578 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 8342190 (mod 8388608): B = 78726783856402 (mod 79164837199872), clock 43, endpoint 280866731492 + 282429536481 z. -/
def route2070 : Chain :=
  ⟨⟨78726783856402, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78726783856402 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 8342281 (mod 8388608): B = 78727642640146 (mod 79164837199872), clock 43, endpoint 280869795299 + 282429536481 z. -/
def route2071 : Chain :=
  ⟨⟨78727642640146, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78727642640146 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 8342500 (mod 8388608): B = 78729709383442 (mod 79164837199872), clock 43, endpoint 2527894517753 + 2541865828329 z. -/
def route2072 : Chain :=
  ⟨⟨78729709383442, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78729709383442 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 8342756 (mod 8388608): B = 78732125302546 (mod 79164837199872), clock 43, endpoint 280885787705 + 282429536481 z. -/
def route2073 : Chain :=
  ⟨⟨78732125302546, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78732125302546 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 8342814 (mod 8388608): B = 78732672659218 (mod 79164837199872), clock 43, endpoint 280887740462 + 282429536481 z. -/
def route2074 : Chain :=
  ⟨⟨78732672659218, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78732672659218 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 8342893 (mod 8388608): B = 78733418196754 (mod 79164837199872), clock 43, endpoint 31210044473 + 31381059609 z. -/
def route2075 : Chain :=
  ⟨⟨78733418196754, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78733418196754 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 8342908 (mod 8388608): B = 78733559754514 (mod 79164837199872), clock 43, endpoint 842672715824 + 847288609443 z. -/
def route2076 : Chain :=
  ⟨⟨78733559754514, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78733559754514 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 8343460 (mod 8388608): B = 78738769080082 (mod 79164837199872), clock 43, endpoint 93636496712 + 94143178827 z. -/
def route2077 : Chain :=
  ⟨⟨78738769080082, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78738769080082 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 8343670 (mod 8388608): B = 78740750888722 (mod 79164837199872), clock 43, endpoint 93638853488 + 94143178827 z. -/
def route2078 : Chain :=
  ⟨⟨78740750888722, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78740750888722 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 8343794 (mod 8388608): B = 78741921099538 (mod 79164837199872), clock 43, endpoint 842762205965 + 847288609443 z. -/
def route2079 : Chain :=
  ⟨⟨78741921099538, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78741921099538 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 8344262 (mod 8388608): B = 78746337701650 (mod 79164837199872), clock 43, endpoint 93645497351 + 94143178827 z. -/
def route2080 : Chain :=
  ⟨⟨78746337701650, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78746337701650 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 8344400 (mod 8388608): B = 78747640033042 (mod 79164837199872), clock 43, endpoint 93647046089 + 94143178827 z. -/
def route2081 : Chain :=
  ⟨⟨78747640033042, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78747640033042 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 8344435 (mod 8388608): B = 78747970334482 (mod 79164837199872), clock 43, endpoint 93647438885 + 94143178827 z. -/
def route2082 : Chain :=
  ⟨⟨78747970334482, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78747970334482 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 8344590 (mod 8388608): B = 78749433098002 (mod 79164837199872), clock 43, endpoint 280947535229 + 282429536481 z. -/
def route2083 : Chain :=
  ⟨⟨78749433098002, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78749433098002 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 8344922 (mod 8388608): B = 78752566243090 (mod 79164837199872), clock 43, endpoint 93652904360 + 94143178827 z. -/
def route2084 : Chain :=
  ⟨⟨78752566243090, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78752566243090 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 8345514 (mod 8388608): B = 78758153056018 (mod 79164837199872), clock 43, endpoint 93659548223 + 94143178827 z. -/
def route2085 : Chain :=
  ⟨⟨78758153056018, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78758153056018 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 8345616 (mod 8388608): B = 78759115648786 (mod 79164837199872), clock 43, endpoint 2528838709436 + 2541865828329 z. -/
def route2086 : Chain :=
  ⟨⟨78759115648786, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78759115648786 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 8345759 (mod 8388608): B = 78760465166098 (mod 79164837199872), clock 43, endpoint 10406921978 + 10460353203 z. -/
def route2087 : Chain :=
  ⟨⟨78760465166098, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78760465166098 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 8345843 (mod 8388608): B = 78761257889554 (mod 79164837199872), clock 43, endpoint 280989721514 + 282429536481 z. -/
def route2088 : Chain :=
  ⟨⟨78761257889554, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78761257889554 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 8346558 (mod 8388608): B = 78768005476114 (mod 79164837199872), clock 43, endpoint 93671264765 + 94143178827 z. -/
def route2089 : Chain :=
  ⟨⟨78768005476114, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78768005476114 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 8347050 (mod 8388608): B = 78772648570642 (mod 79164837199872), clock 43, endpoint 93676786355 + 94143178827 z. -/
def route2090 : Chain :=
  ⟨⟨78772648570642, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78772648570642 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 8347078 (mod 8388608): B = 78772912811794 (mod 79164837199872), clock 43, endpoint 843093905312 + 847288609443 z. -/
def route2091 : Chain :=
  ⟨⟨78772912811794, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78772912811794 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 8347252 (mod 8388608): B = 78774554881810 (mod 79164837199872), clock 43, endpoint 843111480125 + 847288609443 z. -/
def route2092 : Chain :=
  ⟨⟨78774554881810, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78774554881810 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 8347287 (mod 8388608): B = 78774885183250 (mod 79164837199872), clock 43, endpoint 843115015289 + 847288609443 z. -/
def route2093 : Chain :=
  ⟨⟨78774885183250, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78774885183250 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 8347631 (mod 8388608): B = 78778131574546 (mod 79164837199872), clock 43, endpoint 10409256308 + 10460353203 z. -/
def route2094 : Chain :=
  ⟨⟨78778131574546, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78778131574546 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 8348090 (mod 8388608): B = 78782463242002 (mod 79164837199872), clock 43, endpoint 93688458005 + 94143178827 z. -/
def route2095 : Chain :=
  ⟨⟨78782463242002, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78782463242002 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 8348126 (mod 8388608): B = 78782802980626 (mod 79164837199872), clock 43, endpoint 843199758209 + 847288609443 z. -/
def route2096 : Chain :=
  ⟨⟨78782802980626, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78782802980626 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 8348416 (mod 8388608): B = 78785539763986 (mod 79164837199872), clock 43, endpoint 843229049564 + 847288609443 z. -/
def route2097 : Chain :=
  ⟨⟨78785539763986, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78785539763986 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 8348750 (mod 8388608): B = 78788691783442 (mod 79164837199872), clock 43, endpoint 843262785128 + 847288609443 z. -/
def route2098 : Chain :=
  ⟨⟨78788691783442, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78788691783442 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 8348848 (mod 8388608): B = 78789616627474 (mod 79164837199872), clock 43, endpoint 281090894528 + 282429536481 z. -/
def route2099 : Chain :=
  ⟨⟨78789616627474, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78789616627474 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 8349116 (mod 8388608): B = 78792145792786 (mod 79164837199872), clock 43, endpoint 281099917613 + 282429536481 z. -/
def route2100 : Chain :=
  ⟨⟨78792145792786, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78792145792786 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 8349178 (mod 8388608): B = 78792730898194 (mod 79164837199872), clock 43, endpoint 31233556118 + 31381059609 z. -/
def route2101 : Chain :=
  ⟨⟨78792730898194, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78792730898194 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 8349402 (mod 8388608): B = 78794844827410 (mod 79164837199872), clock 43, endpoint 31234394081 + 31381059609 z. -/
def route2102 : Chain :=
  ⟨⟨78794844827410, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78794844827410 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 8349896 (mod 8388608): B = 78799506796306 (mod 79164837199872), clock 43, endpoint 281126178827 + 282429536481 z. -/
def route2103 : Chain :=
  ⟨⟨78799506796306, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78799506796306 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 8349994 (mod 8388608): B = 78800431640338 (mod 79164837199872), clock 43, endpoint 31236608702 + 31381059609 z. -/
def route2104 : Chain :=
  ⟨⟨78800431640338, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78800431640338 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 8350306 (mod 8388608): B = 78803376041746 (mod 79164837199872), clock 43, endpoint 31237775867 + 31381059609 z. -/
def route2105 : Chain :=
  ⟨⟨78803376041746, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78803376041746 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 8350327 (mod 8388608): B = 78803574222610 (mod 79164837199872), clock 43, endpoint 843422069495 + 847288609443 z. -/
def route2106 : Chain :=
  ⟨⟨78803574222610, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78803574222610 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 8351044 (mod 8388608): B = 78810340683538 (mod 79164837199872), clock 43, endpoint 2530483469534 + 2541865828329 z. -/
def route2107 : Chain :=
  ⟨⟨78810340683538, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78810340683538 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 8351379 (mod 8388608): B = 78813502140178 (mod 79164837199872), clock 43, endpoint 281176108805 + 282429536481 z. -/
def route2108 : Chain :=
  ⟨⟨78813502140178, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78813502140178 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 8352216 (mod 8388608): B = 78821401063186 (mod 79164837199872), clock 43, endpoint 281204289110 + 282429536481 z. -/
def route2109 : Chain :=
  ⟨⟨78821401063186, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78821401063186 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 8352387 (mod 8388608): B = 78823014821650 (mod 79164837199872), clock 43, endpoint 281210046374 + 282429536481 z. -/
def route2110 : Chain :=
  ⟨⟨78823014821650, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78823014821650 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 8353139 (mod 8388608): B = 78830111584018 (mod 79164837199872), clock 43, endpoint 93745121627 + 94143178827 z. -/
def route2111 : Chain :=
  ⟨⟨78830111584018, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78830111584018 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 8353171 (mod 8388608): B = 78830413573906 (mod 79164837199872), clock 43, endpoint 843709326788 + 847288609443 z. -/
def route2112 : Chain :=
  ⟨⟨78830413573906, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78830413573906 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 8353630 (mod 8388608): B = 78834745241362 (mod 79164837199872), clock 43, endpoint 843755687930 + 847288609443 z. -/
def route2113 : Chain :=
  ⟨⟨78834745241362, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78834745241362 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 8353895 (mod 8388608): B = 78837246095122 (mod 79164837199872), clock 43, endpoint 10417067336 + 10460353203 z. -/
def route2114 : Chain :=
  ⟨⟨78837246095122, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78837246095122 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 8353924 (mod 8388608): B = 78837519773458 (mod 79164837199872), clock 43, endpoint 843785383304 + 847288609443 z. -/
def route2115 : Chain :=
  ⟨⟨78837519773458, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78837519773458 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 8353987 (mod 8388608): B = 78838114316050 (mod 79164837199872), clock 43, endpoint 843791746598 + 847288609443 z. -/
def route2116 : Chain :=
  ⟨⟨78838114316050, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78838114316050 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 8354450 (mod 8388608): B = 78842483732242 (mod 79164837199872), clock 43, endpoint 31253278214 + 31381059609 z. -/
def route2117 : Chain :=
  ⟨⟨78842483732242, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78842483732242 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 8354530 (mod 8388608): B = 78843238706962 (mod 79164837199872), clock 43, endpoint 93760732460 + 94143178827 z. -/
def route2118 : Chain :=
  ⟨⟨78843238706962, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78843238706962 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 8355038 (mod 8388608): B = 78848032796434 (mod 79164837199872), clock 43, endpoint 843897902510 + 847288609443 z. -/
def route2119 : Chain :=
  ⟨⟨78848032796434, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78848032796434 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 8355053 (mod 8388608): B = 78848174354194 (mod 79164837199872), clock 43, endpoint 93766601954 + 94143178827 z. -/
def route2120 : Chain :=
  ⟨⟨78848174354194, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78848174354194 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 8355259 (mod 8388608): B = 78850118414098 (mod 79164837199872), clock 43, endpoint 843920224544 + 847288609443 z. -/
def route2121 : Chain :=
  ⟨⟨78850118414098, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78850118414098 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 8355572 (mod 8388608): B = 78853072252690 (mod 79164837199872), clock 43, endpoint 843951839006 + 847288609443 z. -/
def route2122 : Chain :=
  ⟨⟨78853072252690, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78853072252690 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 8355633 (mod 8388608): B = 78853647920914 (mod 79164837199872), clock 43, endpoint 10419234572 + 10460353203 z. -/
def route2123 : Chain :=
  ⟨⟨78853647920914, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78853647920914 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 8355800 (mod 8388608): B = 78855223930642 (mod 79164837199872), clock 43, endpoint 281324956025 + 282429536481 z. -/
def route2124 : Chain :=
  ⟨⟨78855223930642, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78855223930642 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 8355992 (mod 8388608): B = 78857035869970 (mod 79164837199872), clock 43, endpoint 93777140108 + 94143178827 z. -/
def route2125 : Chain :=
  ⟨⟨78857035869970, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78857035869970 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 8356180 (mod 8388608): B = 78858810060562 (mod 79164837199872), clock 43, endpoint 844013249846 + 847288609443 z. -/
def route2126 : Chain :=
  ⟨⟨78858810060562, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78858810060562 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 8356878 (mod 8388608): B = 78865397214994 (mod 79164837199872), clock 43, endpoint 281361250370 + 282429536481 z. -/
def route2127 : Chain :=
  ⟨⟨78865397214994, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78865397214994 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 8356914 (mod 8388608): B = 78865736953618 (mod 79164837199872), clock 43, endpoint 281362462427 + 282429536481 z. -/
def route2128 : Chain :=
  ⟨⟨78865736953618, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78865736953618 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 8357000 (mod 8388608): B = 78866548551442 (mod 79164837199872), clock 43, endpoint 844096073681 + 847288609443 z. -/
def route2129 : Chain :=
  ⟨⟨78866548551442, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78866548551442 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 8357236 (mod 8388608): B = 78868775726866 (mod 79164837199872), clock 43, endpoint 844119910781 + 847288609443 z. -/
def route2130 : Chain :=
  ⟨⟨78868775726866, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78868775726866 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 8357342 (mod 8388608): B = 78869776068370 (mod 79164837199872), clock 43, endpoint 281376872426 + 282429536481 z. -/
def route2131 : Chain :=
  ⟨⟨78869776068370, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78869776068370 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 8357455 (mod 8388608): B = 78870842470162 (mod 79164837199872), clock 43, endpoint 93793558979 + 94143178827 z. -/
def route2132 : Chain :=
  ⟨⟨78870842470162, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78870842470162 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 8357470 (mod 8388608): B = 78870984027922 (mod 79164837199872), clock 43, endpoint 281381181959 + 282429536481 z. -/
def route2133 : Chain :=
  ⟨⟨78870984027922, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78870984027922 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 8357591 (mod 8388608): B = 78872125927186 (mod 79164837199872), clock 43, endpoint 844155767441 + 847288609443 z. -/
def route2134 : Chain :=
  ⟨⟨78872125927186, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78872125927186 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 8357628 (mod 8388608): B = 78872475102994 (mod 79164837199872), clock 43, endpoint 93795500513 + 94143178827 z. -/
def route2135 : Chain :=
  ⟨⟨78872475102994, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78872475102994 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 8357630 (mod 8388608): B = 78872493977362 (mod 79164837199872), clock 43, endpoint 93795522959 + 94143178827 z. -/
def route2136 : Chain :=
  ⟨⟨78872493977362, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78872493977362 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 8357934 (mod 8388608): B = 78875362881298 (mod 79164837199872), clock 43, endpoint 281396804015 + 282429536481 z. -/
def route2137 : Chain :=
  ⟨⟨78875362881298, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78875362881298 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 8358222 (mod 8388608): B = 78878080790290 (mod 79164837199872), clock 43, endpoint 93802166822 + 94143178827 z. -/
def route2138 : Chain :=
  ⟨⟨78878080790290, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78878080790290 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 8358256 (mod 8388608): B = 78878401654546 (mod 79164837199872), clock 43, endpoint 844222935548 + 847288609443 z. -/
def route2139 : Chain :=
  ⟨⟨78878401654546, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78878401654546 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 8358313 (mod 8388608): B = 78878939574034 (mod 79164837199872), clock 43, endpoint 3474192152 + 3486784401 z. -/
def route2140 : Chain :=
  ⟨⟨78878939574034, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78878939574034 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 8358960 (mod 8388608): B = 78885045432082 (mod 79164837199872), clock 43, endpoint 844294042838 + 847288609443 z. -/
def route2141 : Chain :=
  ⟨⟨78885045432082, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78885045432082 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 8359129 (mod 8388608): B = 78886640316178 (mod 79164837199872), clock 43, endpoint 93812345849 + 94143178827 z. -/
def route2142 : Chain :=
  ⟨⟨78886640316178, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78886640316178 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 8359151 (mod 8388608): B = 78886847934226 (mod 79164837199872), clock 43, endpoint 31270864250 + 31381059609 z. -/
def route2143 : Chain :=
  ⟨⟨78886847934226, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78886847934226 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 8359337 (mod 8388608): B = 78888603250450 (mod 79164837199872), clock 43, endpoint 10423853354 + 10460353203 z. -/
def route2144 : Chain :=
  ⟨⟨78888603250450, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78888603250450 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 8359680 (mod 8388608): B = 78891840204562 (mod 79164837199872), clock 43, endpoint 844366766204 + 847288609443 z. -/
def route2145 : Chain :=
  ⟨⟨78891840204562, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78891840204562 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 8359744 (mod 8388608): B = 78892444184338 (mod 79164837199872), clock 43, endpoint 281457743501 + 282429536481 z. -/
def route2146 : Chain :=
  ⟨⟨78892444184338, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78892444184338 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 8360221 (mod 8388608): B = 78896945721106 (mod 79164837199872), clock 43, endpoint 281473803245 + 282429536481 z. -/
def route2147 : Chain :=
  ⟨⟨78896945721106, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78896945721106 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 8360272 (mod 8388608): B = 78897427017490 (mod 79164837199872), clock 43, endpoint 844426560971 + 847288609443 z. -/
def route2148 : Chain :=
  ⟨⟨78897427017490, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78897427017490 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 8360313 (mod 8388608): B = 78897813942034 (mod 79164837199872), clock 43, endpoint 93825633575 + 94143178827 z. -/
def route2149 : Chain :=
  ⟨⟨78897813942034, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78897813942034 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 8360382 (mod 8388608): B = 78898465107730 (mod 79164837199872), clock 43, endpoint 281479223828 + 282429536481 z. -/
def route2150 : Chain :=
  ⟨⟨78898465107730, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78898465107730 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 8360507 (mod 8388608): B = 78899644755730 (mod 79164837199872), clock 43, endpoint 31275936929 + 31381059609 z. -/
def route2151 : Chain :=
  ⟨⟨78899644755730, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78899644755730 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 8360636 (mod 8388608): B = 78900862152466 (mod 79164837199872), clock 43, endpoint 844463326670 + 847288609443 z. -/
def route2152 : Chain :=
  ⟨⟨78900862152466, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78900862152466 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 8360819 (mod 8388608): B = 78902589157138 (mod 79164837199872), clock 43, endpoint 31277104094 + 31381059609 z. -/
def route2153 : Chain :=
  ⟨⟨78902589157138, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78902589157138 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 8360948 (mod 8388608): B = 78903806553874 (mod 79164837199872), clock 43, endpoint 844494840128 + 847288609443 z. -/
def route2154 : Chain :=
  ⟨⟨78903806553874, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78903806553874 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 8361405 (mod 8388608): B = 78908119346962 (mod 79164837199872), clock 43, endpoint 281513666423 + 282429536481 z. -/
def route2155 : Chain :=
  ⟨⟨78908119346962, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78908119346962 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 8361725 (mod 8388608): B = 78911139245842 (mod 79164837199872), clock 43, endpoint 10426831121 + 10460353203 z. -/
def route2156 : Chain :=
  ⟨⟨78911139245842, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78911139245842 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 8361728 (mod 8388608): B = 78911167557394 (mod 79164837199872), clock 43, endpoint 281524541258 + 282429536481 z. -/
def route2157 : Chain :=
  ⟨⟨78911167557394, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78911167557394 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 8361787 (mod 8388608): B = 78911724351250 (mod 79164837199872), clock 43, endpoint 281526527684 + 282429536481 z. -/
def route2158 : Chain :=
  ⟨⟨78911724351250, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78911724351250 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 8361946 (mod 8388608): B = 78913224863506 (mod 79164837199872), clock 43, endpoint 93843960311 + 94143178827 z. -/
def route2159 : Chain :=
  ⟨⟨78913224863506, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78913224863506 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 8362079 (mod 8388608): B = 78914480008978 (mod 79164837199872), clock 43, endpoint 31281817646 + 31381059609 z. -/
def route2160 : Chain :=
  ⟨⟨78914480008978, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78914480008978 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 8362191 (mod 8388608): B = 78915536973586 (mod 79164837199872), clock 43, endpoint 93846709883 + 94143178827 z. -/
def route2161 : Chain :=
  ⟨⟨78915536973586, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78915536973586 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 8362644 (mod 8388608): B = 78919812017938 (mod 79164837199872), clock 43, endpoint 2533998432161 + 2541865828329 z. -/
def route2162 : Chain :=
  ⟨⟨78919812017938, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78919812017938 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 8362900 (mod 8388608): B = 78922227937042 (mod 79164837199872), clock 43, endpoint 281564000417 + 282429536481 z. -/
def route2163 : Chain :=
  ⟨⟨78922227937042, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78922227937042 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 8362909 (mod 8388608): B = 78922312871698 (mod 79164837199872), clock 43, endpoint 10428307535 + 10460353203 z. -/
def route2164 : Chain :=
  ⟨⟨78922312871698, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78922312871698 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 8363022 (mod 8388608): B = 78923379273490 (mod 79164837199872), clock 43, endpoint 844704323822 + 847288609443 z. -/
def route2165 : Chain :=
  ⟨⟨78923379273490, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78923379273490 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 8363198 (mod 8388608): B = 78925040217874 (mod 79164837199872), clock 43, endpoint 93858011183 + 94143178827 z. -/
def route2166 : Chain :=
  ⟨⟨78925040217874, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78925040217874 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 8363268 (mod 8388608): B = 78925700820754 (mod 79164837199872), clock 43, endpoint 93858796775 + 94143178827 z. -/
def route2167 : Chain :=
  ⟨⟨78925700820754, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78925700820754 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 8363703 (mod 8388608): B = 78929805995794 (mod 79164837199872), clock 43, endpoint 281591036003 + 282429536481 z. -/
def route2168 : Chain :=
  ⟨⟨78929805995794, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78929805995794 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 8363778 (mod 8388608): B = 78930513784594 (mod 79164837199872), clock 43, endpoint 10429391153 + 10460353203 z. -/
def route2169 : Chain :=
  ⟨⟨78930513784594, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78930513784594 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 8364084 (mod 8388608): B = 78933401562898 (mod 79164837199872), clock 43, endpoint 281603863595 + 282429536481 z. -/
def route2170 : Chain :=
  ⟨⟨78933401562898, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78933401562898 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 8364414 (mod 8388608): B = 78936515833618 (mod 79164837199872), clock 43, endpoint 844844922326 + 847288609443 z. -/
def route2171 : Chain :=
  ⟨⟨78936515833618, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78936515833618 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 8364417 (mod 8388608): B = 78936544145170 (mod 79164837199872), clock 43, endpoint 93871691705 + 94143178827 z. -/
def route2172 : Chain :=
  ⟨⟨78936544145170, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78936544145170 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 8364734 (mod 8388608): B = 78939535732498 (mod 79164837199872), clock 43, endpoint 93875249315 + 94143178827 z. -/
def route2173 : Chain :=
  ⟨⟨78939535732498, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78939535732498 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 8365078 (mod 8388608): B = 78942782123794 (mod 79164837199872), clock 43, endpoint 93879109937 + 94143178827 z. -/
def route2174 : Chain :=
  ⟨⟨78942782123794, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78942782123794 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 8365479 (mod 8388608): B = 78946566434578 (mod 79164837199872), clock 43, endpoint 281650830770 + 282429536481 z. -/
def route2175 : Chain :=
  ⟨⟨78946566434578, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78946566434578 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 8365686 (mod 8388608): B = 78948519931666 (mod 79164837199872), clock 43, endpoint 281657800091 + 282429536481 z. -/
def route2176 : Chain :=
  ⟨⟨78948519931666, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78948519931666 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 8365696 (mod 8388608): B = 78948614303506 (mod 79164837199872), clock 43, endpoint 2534923230950 + 2541865828329 z. -/
def route2177 : Chain :=
  ⟨⟨78948614303506, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78948614303506 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 8366146 (mod 8388608): B = 78952861036306 (mod 79164837199872), clock 43, endpoint 10432343981 + 10460353203 z. -/
def route2178 : Chain :=
  ⟨⟨78952861036306, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78952861036306 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 8366192 (mod 8388608): B = 78953295146770 (mod 79164837199872), clock 43, endpoint 93891612071 + 94143178827 z. -/
def route2179 : Chain :=
  ⟨⟨78953295146770, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78953295146770 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 8366507 (mod 8388608): B = 78956267859730 (mod 79164837199872), clock 43, endpoint 93895147235 + 94143178827 z. -/
def route2180 : Chain :=
  ⟨⟨78956267859730, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78956267859730 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 8366571 (mod 8388608): B = 78956871839506 (mod 79164837199872), clock 43, endpoint 281687596469 + 282429536481 z. -/
def route2181 : Chain :=
  ⟨⟨78956871839506, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78956871839506 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 8366723 (mod 8388608): B = 78958306291474 (mod 79164837199872), clock 43, endpoint 845078142116 + 847288609443 z. -/
def route2182 : Chain :=
  ⟨⟨78958306291474, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78958306291474 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 8367369 (mod 8388608): B = 78964402712338 (mod 79164837199872), clock 43, endpoint 31301607080 + 31381059609 z. -/
def route2183 : Chain :=
  ⟨⟨78964402712338, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78964402712338 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 8367723 (mod 8388608): B = 78967743475474 (mod 79164837199872), clock 43, endpoint 845179146794 + 847288609443 z. -/
def route2184 : Chain :=
  ⟨⟨78967743475474, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78967743475474 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 8367820 (mod 8388608): B = 78968658882322 (mod 79164837199872), clock 43, endpoint 281729648081 + 282429536481 z. -/
def route2185 : Chain :=
  ⟨⟨78968658882322, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78968658882322 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 8368163 (mod 8388608): B = 78971895836434 (mod 79164837199872), clock 43, endpoint 845223588845 + 847288609443 z. -/
def route2186 : Chain :=
  ⟨⟨78971895836434, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78971895836434 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 8368217 (mod 8388608): B = 78972405444370 (mod 79164837199872), clock 43, endpoint 10434926459 + 10460353203 z. -/
def route2187 : Chain :=
  ⟨⟨78972405444370, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78972405444370 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 8368246 (mod 8388608): B = 78972679122706 (mod 79164837199872), clock 43, endpoint 93914663582 + 94143178827 z. -/
def route2188 : Chain :=
  ⟨⟨78972679122706, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78972679122706 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 8368367 (mod 8388608): B = 78973821021970 (mod 79164837199872), clock 43, endpoint 281748064601 + 282429536481 z. -/
def route2189 : Chain :=
  ⟨⟨78973821021970, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78973821021970 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 8368510 (mod 8388608): B = 78975170539282 (mod 79164837199872), clock 43, endpoint 845258637467 + 847288609443 z. -/
def route2190 : Chain :=
  ⟨⟨78975170539282, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78975170539282 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 8368768 (mod 8388608): B = 78977605332754 (mod 79164837199872), clock 43, endpoint 93920521853 + 94143178827 z. -/
def route2191 : Chain :=
  ⟨⟨78977605332754, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78977605332754 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 8369202 (mod 8388608): B = 78981701070610 (mod 79164837199872), clock 43, endpoint 281776177568 + 282429536481 z. -/
def route2192 : Chain :=
  ⟨⟨78981701070610, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78981701070610 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 8369298 (mod 8388608): B = 78982607040274 (mod 79164837199872), clock 43, endpoint 93926469908 + 94143178827 z. -/
def route2193 : Chain :=
  ⟨⟨78982607040274, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78982607040274 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 8369340 (mod 8388608): B = 78983003402002 (mod 79164837199872), clock 43, endpoint 281780823782 + 282429536481 z. -/
def route2194 : Chain :=
  ⟨⟨78983003402002, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78983003402002 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 8369360 (mod 8388608): B = 78983192145682 (mod 79164837199872), clock 43, endpoint 93927165716 + 94143178827 z. -/
def route2195 : Chain :=
  ⟨⟨78983192145682, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78983192145682 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 8369584 (mod 8388608): B = 78985306074898 (mod 79164837199872), clock 43, endpoint 281789038829 + 282429536481 z. -/
def route2196 : Chain :=
  ⟨⟨78985306074898, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78985306074898 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 8369636 (mod 8388608): B = 78985796808466 (mod 79164837199872), clock 43, endpoint 845372368730 + 847288609443 z. -/
def route2197 : Chain :=
  ⟨⟨78985796808466, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78985796808466 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 8370023 (mod 8388608): B = 78989448998674 (mod 79164837199872), clock 43, endpoint 31311535466 + 31381059609 z. -/
def route2198 : Chain :=
  ⟨⟨78989448998674, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78989448998674 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 8370031 (mod 8388608): B = 78989524496146 (mod 79164837199872), clock 43, endpoint 10437188465 + 10460353203 z. -/
def route2199 : Chain :=
  ⟨⟨78989524496146, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78989524496146 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 8371233 (mod 8388608): B = 79000867991314 (mod 79164837199872), clock 43, endpoint 845533673192 + 847288609443 z. -/
def route2200 : Chain :=
  ⟨⟨79000867991314, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79000867991314 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 8371620 (mod 8388608): B = 79004520181522 (mod 79164837199872), clock 43, endpoint 845572762001 + 847288609443 z. -/
def route2201 : Chain :=
  ⟨⟨79004520181522, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79004520181522 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 8371790 (mod 8388608): B = 79006124502802 (mod 79164837199872), clock 43, endpoint 31318145660 + 31381059609 z. -/
def route2202 : Chain :=
  ⟨⟨79006124502802, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79006124502802 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 8372494 (mod 8388608): B = 79012768280338 (mod 79164837199872), clock 43, endpoint 93962337788 + 94143178827 z. -/
def route2203 : Chain :=
  ⟨⟨79012768280338, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79012768280338 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 8372734 (mod 8388608): B = 79015033204498 (mod 79164837199872), clock 43, endpoint 845685281207 + 847288609443 z. -/
def route2204 : Chain :=
  ⟨⟨79015033204498, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79015033204498 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 8372769 (mod 8388608): B = 79015363505938 (mod 79164837199872), clock 43, endpoint 845688816371 + 847288609443 z. -/
def route2205 : Chain :=
  ⟨⟨79015363505938, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79015363505938 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 8372996 (mod 8388608): B = 79017505746706 (mod 79164837199872), clock 43, endpoint 281903914811 + 282429536481 z. -/
def route2206 : Chain :=
  ⟨⟨79017505746706, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79017505746706 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 8373097 (mod 8388608): B = 79018458902290 (mod 79164837199872), clock 43, endpoint 31323035036 + 31381059609 z. -/
def route2207 : Chain :=
  ⟨⟨79018458902290, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79018458902290 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 8373213 (mod 8388608): B = 79019553615634 (mod 79164837199872), clock 43, endpoint 31323468980 + 31381059609 z. -/
def route2208 : Chain :=
  ⟨⟨79019553615634, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79019553615634 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 8373308 (mod 8388608): B = 79020450148114 (mod 79164837199872), clock 43, endpoint 2537229773666 + 2541865828329 z. -/
def route2209 : Chain :=
  ⟨⟨79020450148114, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79020450148114 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 8373678 (mod 8388608): B = 79023941906194 (mod 79164837199872), clock 43, endpoint 93975625514 + 94143178827 z. -/
def route2210 : Chain :=
  ⟨⟨79023941906194, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79023941906194 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 8374075 (mod 8388608): B = 79027688468242 (mod 79164837199872), clock 43, endpoint 281940242825 + 282429536481 z. -/
def route2211 : Chain :=
  ⟨⟨79027688468242, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79027688468242 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 8374270 (mod 8388608): B = 79029528719122 (mod 79164837199872), clock 43, endpoint 93982269377 + 94143178827 z. -/
def route2212 : Chain :=
  ⟨⟨79029528719122, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79029528719122 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 8374375 (mod 8388608): B = 79030519623442 (mod 79164837199872), clock 43, endpoint 93983447765 + 94143178827 z. -/
def route2213 : Chain :=
  ⟨⟨79030519623442, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79030519623442 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 8374954 (mod 8388608): B = 79035983752978 (mod 79164837199872), clock 43, endpoint 31329981911 + 31381059609 z. -/
def route2214 : Chain :=
  ⟨⟨79035983752978, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79035983752978 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 8375314 (mod 8388608): B = 79039381139218 (mod 79164837199872), clock 43, endpoint 93993985919 + 94143178827 z. -/
def route2215 : Chain :=
  ⟨⟨79039381139218, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79039381139218 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 8375581 (mod 8388608): B = 79041900867346 (mod 79164837199872), clock 43, endpoint 31332327464 + 31381059609 z. -/
def route2216 : Chain :=
  ⟨⟨79041900867346, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79041900867346 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 8375657 (mod 8388608): B = 79042618093330 (mod 79164837199872), clock 43, endpoint 31332611774 + 31381059609 z. -/
def route2217 : Chain :=
  ⟨⟨79042618093330, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79042618093330 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 8375823 (mod 8388608): B = 79044184665874 (mod 79164837199872), clock 43, endpoint 31333232765 + 31381059609 z. -/
def route2218 : Chain :=
  ⟨⟨79044184665874, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79044184665874 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 8375858 (mod 8388608): B = 79044514967314 (mod 79164837199872), clock 43, endpoint 31333363697 + 31381059609 z. -/
def route2219 : Chain :=
  ⟨⟨79044514967314, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79044514967314 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 8376393 (mod 8388608): B = 79049563860754 (mod 79164837199872), clock 43, endpoint 94006095257 + 94143178827 z. -/
def route2220 : Chain :=
  ⟨⟨79049563860754, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79049563860754 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 8377236 (mod 8388608): B = 79057519406866 (mod 79164837199872), clock 43, endpoint 846140004245 + 847288609443 z. -/
def route2221 : Chain :=
  ⟨⟨79057519406866, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79057519406866 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 8377347 (mod 8388608): B = 79058566934290 (mod 79164837199872), clock 43, endpoint 282050405255 + 282429536481 z. -/
def route2222 : Chain :=
  ⟨⟨79058566934290, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79058566934290 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 8377405 (mod 8388608): B = 79059114290962 (mod 79164837199872), clock 43, endpoint 94017452672 + 94143178827 z. -/
def route2223 : Chain :=
  ⟨⟨79059114290962, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79059114290962 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 8377731 (mod 8388608): B = 79062190812946 (mod 79164837199872), clock 43, endpoint 846190001558 + 847288609443 z. -/
def route2224 : Chain :=
  ⟨⟨79062190812946, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79062190812946 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 8377956 (mod 8388608): B = 79064314179346 (mod 79164837199872), clock 43, endpoint 846212727611 + 847288609443 z. -/
def route2225 : Chain :=
  ⟨⟨79064314179346, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79064314179346 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 8378026 (mod 8388608): B = 79064974782226 (mod 79164837199872), clock 43, endpoint 7615978181453 + 7625597484987 z. -/
def route2226 : Chain :=
  ⟨⟨79064974782226, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79064974782226 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 8378586 (mod 8388608): B = 79070259605266 (mod 79164837199872), clock 43, endpoint 94030706729 + 94143178827 z. -/
def route2227 : Chain :=
  ⟨⟨79070259605266, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79070259605266 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 8379178 (mod 8388608): B = 79075846418194 (mod 79164837199872), clock 43, endpoint 94037350592 + 94143178827 z. -/
def route2228 : Chain :=
  ⟨⟨79075846418194, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79075846418194 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 8379838 (mod 8388608): B = 79082074959634 (mod 79164837199872), clock 43, endpoint 94044757601 + 94143178827 z. -/
def route2229 : Chain :=
  ⟨⟨79082074959634, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79082074959634 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 8380279 (mod 8388608): B = 79086236757778 (mod 79164837199872), clock 43, endpoint 31349902277 + 31381059609 z. -/
def route2230 : Chain :=
  ⟨⟨79086236757778, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79086236757778 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 8380365 (mod 8388608): B = 79087048355602 (mod 79164837199872), clock 43, endpoint 94050671987 + 94143178827 z. -/
def route2231 : Chain :=
  ⟨⟨79087048355602, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79087048355602 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 8381247 (mod 8388608): B = 79095371951890 (mod 79164837199872), clock 43, endpoint 282181711331 + 282429536481 z. -/
def route2232 : Chain :=
  ⟨⟨79095371951890, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79095371951890 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 8381281 (mod 8388608): B = 79095692816146 (mod 79164837199872), clock 43, endpoint 282182856050 + 282429536481 z. -/
def route2233 : Chain :=
  ⟨⟨79095692816146, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79095692816146 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 8381981 (mod 8388608): B = 79102298844946 (mod 79164837199872), clock 43, endpoint 282206423807 + 282429536481 z. -/
def route2234 : Chain :=
  ⟨⟨79102298844946, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79102298844946 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 8382151 (mod 8388608): B = 79103903166226 (mod 79164837199872), clock 43, endpoint 2539909326647 + 2541865828329 z. -/
def route2235 : Chain :=
  ⟨⟨79103903166226, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79103903166226 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 8382159 (mod 8388608): B = 79103978663698 (mod 79164837199872), clock 43, endpoint 10452311732 + 10460353203 z. -/
def route2236 : Chain :=
  ⟨⟨79103978663698, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79103978663698 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 8382406 (mod 8388608): B = 79106309648146 (mod 79164837199872), clock 43, endpoint 282220732802 + 282429536481 z. -/
def route2237 : Chain :=
  ⟨⟨79106309648146, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79106309648146 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 8382561 (mod 8388608): B = 79107772411666 (mod 79164837199872), clock 43, endpoint 94075317128 + 94143178827 z. -/
def route2238 : Chain :=
  ⟨⟨79107772411666, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79107772411666 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 8382615 (mod 8388608): B = 79108282019602 (mod 79164837199872), clock 43, endpoint 282227769461 + 282429536481 z. -/
def route2239 : Chain :=
  ⟨⟨79108282019602, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79108282019602 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 8383163 (mod 8388608): B = 79113453596434 (mod 79164837199872), clock 43, endpoint 282246219650 + 282429536481 z. -/
def route2240 : Chain :=
  ⟨⟨79113453596434, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79113453596434 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 8383449 (mod 8388608): B = 79116152631058 (mod 79164837199872), clock 43, endpoint 282255848768 + 282429536481 z. -/
def route2241 : Chain :=
  ⟨⟨79116152631058, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79116152631058 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 8383586 (mod 8388608): B = 79117445525266 (mod 79164837199872), clock 43, endpoint 31362273479 + 31381059609 z. -/
def route2242 : Chain :=
  ⟨⟨79117445525266, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79117445525266 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 8383719 (mod 8388608): B = 79118700670738 (mod 79164837199872), clock 43, endpoint 282264939182 + 282429536481 z. -/
def route2243 : Chain :=
  ⟨⟨79118700670738, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79118700670738 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 8383854 (mod 8388608): B = 79119974690578 (mod 79164837199872), clock 43, endpoint 846808453172 + 847288609443 z. -/
def route2244 : Chain :=
  ⟨⟨79119974690578, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79119974690578 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 8383856 (mod 8388608): B = 79119993564946 (mod 79164837199872), clock 43, endpoint 2540425965545 + 2541865828329 z. -/
def route2245 : Chain :=
  ⟨⟨79119993564946, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79119993564946 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 8383901 (mod 8388608): B = 79120418238226 (mod 79164837199872), clock 43, endpoint 31363451867 + 31381059609 z. -/
def route2246 : Chain :=
  ⟨⟨79120418238226, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79120418238226 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 8384461 (mod 8388608): B = 79125703061266 (mod 79164837199872), clock 43, endpoint 31365546779 + 31381059609 z. -/
def route2247 : Chain :=
  ⟨⟨79125703061266, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79125703061266 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 8384670 (mod 8388608): B = 79127675432722 (mod 79164837199872), clock 43, endpoint 846890872985 + 847288609443 z. -/
def route2248 : Chain :=
  ⟨⟨79127675432722, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79127675432722 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 8384710 (mod 8388608): B = 79128052920082 (mod 79164837199872), clock 43, endpoint 846894913175 + 847288609443 z. -/
def route2249 : Chain :=
  ⟨⟨79128052920082, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79128052920082 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 8384775 (mod 8388608): B = 79128666337042 (mod 79164837199872), clock 43, endpoint 10455573809 + 10460353203 z. -/
def route2250 : Chain :=
  ⟨⟨79128666337042, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79128666337042 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 8384786 (mod 8388608): B = 79128770146066 (mod 79164837199872), clock 43, endpoint 94100287727 + 94143178827 z. -/
def route2251 : Chain :=
  ⟨⟨79128770146066, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79128770146066 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 8384877 (mod 8388608): B = 79129628929810 (mod 79164837199872), clock 43, endpoint 3485233667 + 3486784401 z. -/
def route2252 : Chain :=
  ⟨⟨79129628929810, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79129628929810 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 8384955 (mod 8388608): B = 79130365030162 (mod 79164837199872), clock 43, endpoint 94102184369 + 94143178827 z. -/
def route2253 : Chain :=
  ⟨⟨79130365030162, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79130365030162 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 8385119 (mod 8388608): B = 79131912728338 (mod 79164837199872), clock 43, endpoint 10456002767 + 10460353203 z. -/
def route2254 : Chain :=
  ⟨⟨79131912728338, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79131912728338 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 8385362 (mod 8388608): B = 79134205964050 (mod 79164837199872), clock 43, endpoint 31368917342 + 31381059609 z. -/
def route2255 : Chain :=
  ⟨⟨79134205964050, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79134205964050 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 8385741 (mod 8388608): B = 79137782656786 (mod 79164837199872), clock 43, endpoint 282333016334 + 282429536481 z. -/
def route2256 : Chain :=
  ⟨⟨79137782656786, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79137782656786 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 8385837 (mod 8388608): B = 79138688626450 (mod 79164837199872), clock 43, endpoint 94112082827 + 94143178827 z. -/
def route2257 : Chain :=
  ⟨⟨79138688626450, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79138688626450 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 8386032 (mod 8388608): B = 79140528877330 (mod 79164837199872), clock 43, endpoint 847028441351 + 847288609443 z. -/
def route2258 : Chain :=
  ⟨⟨79140528877330, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79140528877330 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 8386151 (mod 8388608): B = 79141651902226 (mod 79164837199872), clock 43, endpoint 94115606771 + 94143178827 z. -/
def route2259 : Chain :=
  ⟨⟨79141651902226, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79141651902226 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 8386237 (mod 8388608): B = 79142463500050 (mod 79164837199872), clock 43, endpoint 31372190642 + 31381059609 z. -/
def route2260 : Chain :=
  ⟨⟨79142463500050, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79142463500050 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 8386400 (mod 8388608): B = 79144001761042 (mod 79164837199872), clock 43, endpoint 282355203692 + 282429536481 z. -/
def route2261 : Chain :=
  ⟨⟨79144001761042, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79144001761042 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 8386475 (mod 8388608): B = 79144709549842 (mod 79164837199872), clock 43, endpoint 10457693660 + 10460353203 z. -/
def route2262 : Chain :=
  ⟨⟨79144709549842, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79144709549842 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 8386522 (mod 8388608): B = 79145153097490 (mod 79164837199872), clock 43, endpoint 94119770405 + 94143178827 z. -/
def route2263 : Chain :=
  ⟨⟨79145153097490, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79145153097490 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 8386767 (mod 8388608): B = 79147465207570 (mod 79164837199872), clock 43, endpoint 94122519977 + 94143178827 z. -/
def route2264 : Chain :=
  ⟨⟨79147465207570, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79147465207570 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 8386798 (mod 8388608): B = 79147757760274 (mod 79164837199872), clock 43, endpoint 847105810931 + 847288609443 z. -/
def route2265 : Chain :=
  ⟨⟨79147757760274, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79147757760274 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 8387012 (mod 8388608): B = 79149777317650 (mod 79164837199872), clock 43, endpoint 2541382277789 + 2541865828329 z. -/
def route2266 : Chain :=
  ⟨⟨79149777317650, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79149777317650 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 8387071 (mod 8388608): B = 79150334111506 (mod 79164837199872), clock 43, endpoint 282377795069 + 282429536481 z. -/
def route2267 : Chain :=
  ⟨⟨79150334111506, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79150334111506 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 8387106 (mod 8388608): B = 79150664412946 (mod 79164837199872), clock 43, endpoint 31375441496 + 31381059609 z. -/
def route2268 : Chain :=
  ⟨⟨79150664412946, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79150664412946 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 8387151 (mod 8388608): B = 79151089086226 (mod 79164837199872), clock 43, endpoint 94126829510 + 94143178827 z. -/
def route2269 : Chain :=
  ⟨⟨79151089086226, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79151089086226 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 8387378 (mod 8388608): B = 79153231326994 (mod 79164837199872), clock 43, endpoint 847164393641 + 847288609443 z. -/
def route2270 : Chain :=
  ⟨⟨79153231326994, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79153231326994 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 8387730 (mod 8388608): B = 79156553215762 (mod 79164837199872), clock 43, endpoint 31377775826 + 31381059609 z. -/
def route2271 : Chain :=
  ⟨⟨79156553215762, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79156553215762 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 8387930 (mod 8388608): B = 79158440652562 (mod 79164837199872), clock 43, endpoint 282406716074 + 282429536481 z. -/
def route2272 : Chain :=
  ⟨⟨79158440652562, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79158440652562 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 8388051 (mod 8388608): B = 79159582551826 (mod 79164837199872), clock 43, endpoint 847232369786 + 847288609443 z. -/
def route2273 : Chain :=
  ⟨⟨79159582551826, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79159582551826 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 8388123 (mod 8388608): B = 79160262029074 (mod 79164837199872), clock 43, endpoint 94137738014 + 94143178827 z. -/
def route2274 : Chain :=
  ⟨⟨79160262029074, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79160262029074 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 8388193 (mod 8388608): B = 79160922631954 (mod 79164837199872), clock 43, endpoint 94138523606 + 94143178827 z. -/
def route2275 : Chain :=
  ⟨⟨79160922631954, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79160922631954 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 8388386 (mod 8388608): B = 79162744008466 (mod 79164837199872), clock 43, endpoint 282422068787 + 282429536481 z. -/
def route2276 : Chain :=
  ⟨⟨79162744008466, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79162744008466 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 8388605 (mod 8388608): B = 79164810751762 (mod 79164837199872), clock 43, endpoint 31381049126 + 31381059609 z. -/
def route2277 : Chain :=
  ⟨⟨79164810751762, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79164810751762 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23O
