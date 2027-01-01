import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,7) depth 13: 91 merged classes

Row (2,7) is `B = 57106 + 73728 n` (mali's V J map n-70e7a5cbda).
Depth <= 12 merged classes were formalized separately
(UnifiedMergedRow7, UnifiedMergedRow7Deep, UnifiedMergedRow7Depth11,
UnifiedMergedRow7Depth12); these are the minimal equal-clock merged
classes at depth 13 excluding the one subclass of mali's largest paid
class: n = 62 mod 8192, n = 227 mod 8192, n = 288 mod 8192, n = 296 mod 8192, n = 305 mod 8192, n = 395 mod 8192, n = 439 mod 8192, n = 453 mod 8192, n = 472 mod 8192, n = 658 mod 8192, n = 836 mod 8192, n = 1054 mod 8192, n = 1090 mod 8192, n = 1181 mod 8192, n = 1313 mod 8192, n = 1412 mod 8192, n = 1464 mod 8192, n = 1467 mod 8192, n = 1497 mod 8192, n = 1907 mod 8192, n = 2133 mod 8192, n = 2167 mod 8192, n = 2271 mod 8192, n = 2397 mod 8192, n = 2411 mod 8192, n = 2508 mod 8192, n = 2543 mod 8192, n = 2756 mod 8192, n = 2842 mod 8192, n = 2847 mod 8192, n = 2878 mod 8192, n = 2899 mod 8192, n = 2953 mod 8192, n = 3079 mod 8192, n = 3271 mod 8192, n = 3288 mod 8192, n = 3300 mod 8192, n = 3333 mod 8192, n = 3531 mod 8192, n = 3570 mod 8192, n = 3627 mod 8192, n = 3681 mod 8192, n = 3690 mod 8192, n = 3719 mod 8192, n = 3941 mod 8192, n = 3959 mod 8192, n = 4058 mod 8192, n = 4086 mod 8192, n = 4104 mod 8192, n = 4191 mod 8192, n = 4296 mod 8192, n = 4305 mod 8192, n = 4496 mod 8192, n = 4723 mod 8192, n = 4786 mod 8192, n = 4911 mod 8192, n = 4924 mod 8192, n = 5116 mod 8192, n = 5145 mod 8192, n = 5627 mod 8192, n = 5669 mod 8192, n = 5733 mod 8192, n = 5740 mod 8192, n = 5780 mod 8192, n = 5886 mod 8192, n = 6019 mod 8192, n = 6037 mod 8192, n = 6125 mod 8192, n = 6256 mod 8192, n = 6296 mod 8192, n = 6330 mod 8192, n = 6497 mod 8192, n = 6627 mod 8192, n = 6761 mod 8192, n = 6832 mod 8192, n = 7037 mod 8192, n = 7058 mod 8192, n = 7112 mod 8192, n = 7229 mod 8192, n = 7242 mod 8192, n = 7434 mod 8192, n = 7472 mod 8192, n = 7677 mod 8192, n = 7727 mod 8192, n = 7844 mod 8192, n = 7857 mod 8192, n = 7882 mod 8192, n = 7917 mod 8192, n = 7932 mod 8192, n = 8049 mod 8192, n = 8122 mod 8192.
Arms `B` and `9B-1` meet at equal clock 26, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 91/8192 of row parameter,
pairwise disjoint, disjoint from depth <= 12 classes and from mali's
largest paid row-7 class `n = 28 (mod 64)` (the depth-13 minimal class
n = 1116 mod 8192 is a largest subclass and is excluded). No completeness
claim vs mali splitting; ternary overlap not computed. Rest of row,
both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow7Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 62 (mod 8192): B = 4628242 (mod 603979776), clock 26, endpoint 109955 + 14348907 z. -/
def route0 : Chain :=
  ⟨⟨4628242, 603979776⟩, 26, [], 26⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4628242 603979776 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 227 (mod 8192): B = 16793362 (mod 603979776), clock 26, endpoint 1196894 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨16793362, 603979776⟩, 26, [], 26⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16793362 603979776 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 288 (mod 8192): B = 21290770 (mod 603979776), clock 26, endpoint 505811 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨21290770, 603979776⟩, 26, [], 26⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21290770 603979776 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 296 (mod 8192): B = 21880594 (mod 603979776), clock 26, endpoint 519824 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨21880594, 603979776⟩, 26, [], 26⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21880594 603979776 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 305 (mod 8192): B = 22544146 (mod 603979776), clock 26, endpoint 1606763 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨22544146, 603979776⟩, 26, [], 26⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22544146 603979776 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 395 (mod 8192): B = 29179666 (mod 603979776), clock 26, endpoint 6239063 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨29179666, 603979776⟩, 26, [], 26⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29179666 603979776 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 439 (mod 8192): B = 32423698 (mod 603979776), clock 26, endpoint 2310896 + 43046721 z. -/
def route6 : Chain :=
  ⟨⟨32423698, 603979776⟩, 26, [], 26⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32423698 603979776 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 453 (mod 8192): B = 33455890 (mod 603979776), clock 26, endpoint 2384462 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨33455890, 603979776⟩, 26, [], 26⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33455890 603979776 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 472 (mod 8192): B = 34856722 (mod 603979776), clock 26, endpoint 828101 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨34856722, 603979776⟩, 26, [], 26⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34856722 603979776 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 658 (mod 8192): B = 48570130 (mod 603979776), clock 26, endpoint 3461681 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨48570130, 603979776⟩, 26, [], 26⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48570130 603979776 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 836 (mod 8192): B = 61693714 (mod 603979776), clock 26, endpoint 4397024 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨61693714, 603979776⟩, 26, [], 26⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61693714 603979776 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1054 (mod 8192): B = 77766418 (mod 603979776), clock 26, endpoint 5542553 + 43046721 z. -/
def route11 : Chain :=
  ⟨⟨77766418, 603979776⟩, 26, [], 26⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77766418 603979776 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1090 (mod 8192): B = 80420626 (mod 603979776), clock 26, endpoint 17195168 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨80420626, 603979776⟩, 26, [], 26⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80420626 603979776 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1181 (mod 8192): B = 87129874 (mod 603979776), clock 26, endpoint 6209903 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨87129874, 603979776⟩, 26, [], 26⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87129874 603979776 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1313 (mod 8192): B = 96861970 (mod 603979776), clock 26, endpoint 2301176 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨96861970, 603979776⟩, 26, [], 26⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96861970 603979776 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1412 (mod 8192): B = 104161042 (mod 603979776), clock 26, endpoint 824861 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨104161042, 603979776⟩, 26, [], 26⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104161042 603979776 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1464 (mod 8192): B = 107994898 (mod 603979776), clock 26, endpoint 7696991 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨107994898, 603979776⟩, 26, [], 26⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107994898 603979776 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1467 (mod 8192): B = 108216082 (mod 603979776), clock 26, endpoint 23138264 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨108216082, 603979776⟩, 26, [], 26⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108216082 603979776 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1497 (mod 8192): B = 110427922 (mod 603979776), clock 26, endpoint 2623466 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨110427922, 603979776⟩, 26, [], 26⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110427922 603979776 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1907 (mod 8192): B = 140656402 (mod 603979776), clock 26, endpoint 3341612 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨140656402, 603979776⟩, 26, [], 26⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140656402 603979776 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2133 (mod 8192): B = 157318930 (mod 603979776), clock 26, endpoint 3737468 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨157318930, 603979776⟩, 26, [], 26⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157318930 603979776 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2167 (mod 8192): B = 159825682 (mod 603979776), clock 26, endpoint 34173191 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨159825682, 603979776⟩, 26, [], 26⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159825682 603979776 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2271 (mod 8192): B = 167493394 (mod 603979776), clock 26, endpoint 11937557 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨167493394, 603979776⟩, 26, [], 26⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167493394 603979776 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2397 (mod 8192): B = 176783122 (mod 603979776), clock 26, endpoint 12599651 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨176783122, 603979776⟩, 26, [], 26⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176783122 603979776 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2411 (mod 8192): B = 177815314 (mod 603979776), clock 26, endpoint 12673217 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨177815314, 603979776⟩, 26, [], 26⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177815314 603979776 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2508 (mod 8192): B = 184966930 (mod 603979776), clock 26, endpoint 1464770 + 4782969 z. -/
def route25 : Chain :=
  ⟨⟨184966930, 603979776⟩, 26, [], 26⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184966930 603979776 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2543 (mod 8192): B = 187547410 (mod 603979776), clock 26, endpoint 4455614 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨187547410, 603979776⟩, 26, [], 26⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187547410 603979776 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2756 (mod 8192): B = 203251474 (mod 603979776), clock 26, endpoint 4828700 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨203251474, 603979776⟩, 26, [], 26⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203251474 603979776 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 2842 (mod 8192): B = 209592082 (mod 603979776), clock 26, endpoint 14938004 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨209592082, 603979776⟩, 26, [], 26⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209592082 603979776 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 2847 (mod 8192): B = 209960722 (mod 603979776), clock 26, endpoint 1662698 + 4782969 z. -/
def route29 : Chain :=
  ⟨⟨209960722, 603979776⟩, 26, [], 26⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209960722 603979776 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 2878 (mod 8192): B = 212246290 (mod 603979776), clock 26, endpoint 15127175 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨212246290, 603979776⟩, 26, [], 26⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212246290 603979776 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 2899 (mod 8192): B = 213794578 (mod 603979776), clock 26, endpoint 15237524 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨213794578, 603979776⟩, 26, [], 26⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213794578 603979776 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 2953 (mod 8192): B = 217775890 (mod 603979776), clock 26, endpoint 5173760 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨217775890, 603979776⟩, 26, [], 26⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217775890 603979776 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3079 (mod 8192): B = 227065618 (mod 603979776), clock 26, endpoint 48550124 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨227065618, 603979776⟩, 26, [], 26⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227065618 603979776 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3271 (mod 8192): B = 241221394 (mod 603979776), clock 26, endpoint 5730761 + 14348907 z. -/
def route34 : Chain :=
  ⟨⟨241221394, 603979776⟩, 26, [], 26⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241221394 603979776 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3288 (mod 8192): B = 242474770 (mod 603979776), clock 26, endpoint 17281613 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨242474770, 603979776⟩, 26, [], 26⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242474770 603979776 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3300 (mod 8192): B = 243359506 (mod 603979776), clock 26, endpoint 5781557 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨243359506, 603979776⟩, 26, [], 26⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243359506 603979776 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 3333 (mod 8192): B = 245792530 (mod 603979776), clock 26, endpoint 52554224 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨245792530, 603979776⟩, 26, [], 26⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245792530 603979776 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 3531 (mod 8192): B = 260390674 (mod 603979776), clock 26, endpoint 55675532 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨260390674, 603979776⟩, 26, [], 26⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260390674 603979776 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 3570 (mod 8192): B = 263266066 (mod 603979776), clock 26, endpoint 18763445 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨263266066, 603979776⟩, 26, [], 26⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263266066 603979776 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 3627 (mod 8192): B = 267468562 (mod 603979776), clock 26, endpoint 19062965 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨267468562, 603979776⟩, 26, [], 26⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267468562 603979776 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 3681 (mod 8192): B = 271449874 (mod 603979776), clock 26, endpoint 6448907 + 14348907 z. -/
def route41 : Chain :=
  ⟨⟨271449874, 603979776⟩, 26, [], 26⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271449874 603979776 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 3690 (mod 8192): B = 272113426 (mod 603979776), clock 26, endpoint 174546110 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨272113426, 603979776⟩, 26, [], 26⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272113426 603979776 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 3719 (mod 8192): B = 274251538 (mod 603979776), clock 26, endpoint 19546400 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨274251538, 603979776⟩, 26, [], 26⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274251538 603979776 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 3941 (mod 8192): B = 290619154 (mod 603979776), clock 26, endpoint 62138846 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨290619154, 603979776⟩, 26, [], 26⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290619154 603979776 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 3959 (mod 8192): B = 291946258 (mod 603979776), clock 26, endpoint 20807534 + 43046721 z. -/
def route45 : Chain :=
  ⟨⟨291946258, 603979776⟩, 26, [], 26⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291946258 603979776 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 4058 (mod 8192): B = 299245330 (mod 603979776), clock 26, endpoint 21327752 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨299245330, 603979776⟩, 26, [], 26⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299245330 603979776 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 4086 (mod 8192): B = 301309714 (mod 603979776), clock 26, endpoint 21474884 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨301309714, 603979776⟩, 26, [], 26⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301309714 603979776 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 4104 (mod 8192): B = 302636818 (mod 603979776), clock 26, endpoint 64708409 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨302636818, 603979776⟩, 26, [], 26⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302636818 603979776 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 4191 (mod 8192): B = 309051154 (mod 603979776), clock 26, endpoint 7342211 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨309051154, 603979776⟩, 26, [], 26⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309051154 603979776 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 4296 (mod 8192): B = 316792594 (mod 603979776), clock 26, endpoint 7526126 + 14348907 z. -/
def route50 : Chain :=
  ⟨⟨316792594, 603979776⟩, 26, [], 26⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316792594 603979776 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 4305 (mod 8192): B = 317456146 (mod 603979776), clock 26, endpoint 203631023 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨317456146, 603979776⟩, 26, [], 26⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317456146 603979776 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 4496 (mod 8192): B = 331538194 (mod 603979776), clock 26, endpoint 23629322 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨331538194, 603979776⟩, 26, [], 26⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331538194 603979776 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 4723 (mod 8192): B = 348274450 (mod 603979776), clock 26, endpoint 24822146 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨348274450, 603979776⟩, 26, [], 26⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348274450 603979776 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 4786 (mod 8192): B = 352919314 (mod 603979776), clock 26, endpoint 25153193 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨352919314, 603979776⟩, 26, [], 26⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352919314 603979776 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 4911 (mod 8192): B = 362135314 (mod 603979776), clock 26, endpoint 8603345 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨362135314, 603979776⟩, 26, [], 26⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362135314 603979776 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 4924 (mod 8192): B = 363093778 (mod 603979776), clock 26, endpoint 77635037 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨363093778, 603979776⟩, 26, [], 26⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363093778 603979776 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 5116 (mod 8192): B = 377249554 (mod 603979776), clock 26, endpoint 8962418 + 14348907 z. -/
def route57 : Chain :=
  ⟨⟨377249554, 603979776⟩, 26, [], 26⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377249554 603979776 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 5145 (mod 8192): B = 379387666 (mod 603979776), clock 26, endpoint 9013214 + 14348907 z. -/
def route58 : Chain :=
  ⟨⟨379387666, 603979776⟩, 26, [], 26⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379387666 603979776 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 5627 (mod 8192): B = 414924562 (mod 603979776), clock 26, endpoint 29572418 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨414924562, 603979776⟩, 26, [], 26⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414924562 603979776 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 5669 (mod 8192): B = 418021138 (mod 603979776), clock 26, endpoint 268138046 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨418021138, 603979776⟩, 26, [], 26⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418021138 603979776 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 5733 (mod 8192): B = 422739730 (mod 603979776), clock 26, endpoint 30129419 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨422739730, 603979776⟩, 26, [], 26⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422739730 603979776 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 5740 (mod 8192): B = 423255826 (mod 603979776), clock 26, endpoint 271495820 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨423255826, 603979776⟩, 26, [], 26⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423255826 603979776 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 5780 (mod 8192): B = 426204946 (mod 603979776), clock 26, endpoint 3375155 + 4782969 z. -/
def route63 : Chain :=
  ⟨⟨426204946, 603979776⟩, 26, [], 26⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426204946 603979776 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 5886 (mod 8192): B = 434020114 (mod 603979776), clock 26, endpoint 10311131 + 14348907 z. -/
def route64 : Chain :=
  ⟨⟨434020114, 603979776⟩, 26, [], 26⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434020114 603979776 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 6019 (mod 8192): B = 443825938 (mod 603979776), clock 26, endpoint 94896812 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨443825938, 603979776⟩, 26, [], 26⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443825938 603979776 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 6037 (mod 8192): B = 445153042 (mod 603979776), clock 26, endpoint 31726856 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨445153042, 603979776⟩, 26, [], 26⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445153042 603979776 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 6125 (mod 8192): B = 451641106 (mod 603979776), clock 26, endpoint 96567815 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨451641106, 603979776⟩, 26, [], 26⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451641106 603979776 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 6256 (mod 8192): B = 461299474 (mod 603979776), clock 26, endpoint 32877641 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨461299474, 603979776⟩, 26, [], 26⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461299474 603979776 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 6296 (mod 8192): B = 464248594 (mod 603979776), clock 26, endpoint 11029277 + 14348907 z. -/
def route69 : Chain :=
  ⟨⟨464248594, 603979776⟩, 26, [], 26⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464248594 603979776 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 6330 (mod 8192): B = 466755346 (mod 603979776), clock 26, endpoint 99799472 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨466755346, 603979776⟩, 26, [], 26⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466755346 603979776 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 6497 (mod 8192): B = 479067922 (mod 603979776), clock 26, endpoint 34144031 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨479067922, 603979776⟩, 26, [], 26⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479067922 603979776 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 6627 (mod 8192): B = 488652562 (mod 603979776), clock 26, endpoint 104481434 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨488652562, 603979776⟩, 26, [], 26⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488652562 603979776 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 6761 (mod 8192): B = 498532114 (mod 603979776), clock 26, endpoint 959344499 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨498532114, 603979776⟩, 26, [], 26⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498532114 603979776 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 6832 (mod 8192): B = 503766802 (mod 603979776), clock 26, endpoint 107713091 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨503766802, 603979776⟩, 26, [], 26⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503766802 603979776 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 7037 (mod 8192): B = 518881042 (mod 603979776), clock 26, endpoint 110944748 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨518881042, 603979776⟩, 26, [], 26⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518881042 603979776 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 7058 (mod 8192): B = 520429330 (mod 603979776), clock 26, endpoint 111275795 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨520429330, 603979776⟩, 26, [], 26⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520429330 603979776 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 7112 (mod 8192): B = 524410642 (mod 603979776), clock 26, endpoint 37375688 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨524410642, 603979776⟩, 26, [], 26⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524410642 603979776 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 7229 (mod 8192): B = 533036818 (mod 603979776), clock 26, endpoint 12663497 + 14348907 z. -/
def route78 : Chain :=
  ⟨⟨533036818, 603979776⟩, 26, [], 26⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533036818 603979776 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 7242 (mod 8192): B = 533995282 (mod 603979776), clock 26, endpoint 114176405 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨533995282, 603979776⟩, 26, [], 26⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533995282 603979776 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 7434 (mod 8192): B = 548151058 (mod 603979776), clock 26, endpoint 13022570 + 14348907 z. -/
def route80 : Chain :=
  ⟨⟨548151058, 603979776⟩, 26, [], 26⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548151058 603979776 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 7472 (mod 8192): B = 550952722 (mod 603979776), clock 26, endpoint 39267389 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨550952722, 603979776⟩, 26, [], 26⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550952722 603979776 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 7677 (mod 8192): B = 566066962 (mod 603979776), clock 26, endpoint 40344608 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨566066962, 603979776⟩, 26, [], 26⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566066962 603979776 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 7727 (mod 8192): B = 569753362 (mod 603979776), clock 26, endpoint 40607345 + 43046721 z. -/
def route83 : Chain :=
  ⟨⟨569753362, 603979776⟩, 26, [], 26⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569753362 603979776 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 7844 (mod 8192): B = 578379538 (mod 603979776), clock 26, endpoint 13740716 + 14348907 z. -/
def route84 : Chain :=
  ⟨⟨578379538, 603979776⟩, 26, [], 26⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578379538 603979776 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 7857 (mod 8192): B = 579338002 (mod 603979776), clock 26, endpoint 123871376 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨579338002, 603979776⟩, 26, [], 26⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579338002 603979776 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 7882 (mod 8192): B = 581181202 (mod 603979776), clock 26, endpoint 41421827 + 43046721 z. -/
def route86 : Chain :=
  ⟨⟨581181202, 603979776⟩, 26, [], 26⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581181202 603979776 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 7917 (mod 8192): B = 583761682 (mod 603979776), clock 26, endpoint 41605742 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨583761682, 603979776⟩, 26, [], 26⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583761682 603979776 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 7932 (mod 8192): B = 584867602 (mod 603979776), clock 26, endpoint 41684564 + 43046721 z. -/
def route88 : Chain :=
  ⟨⟨584867602, 603979776⟩, 26, [], 26⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584867602 603979776 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 8049 (mod 8192): B = 593493778 (mod 603979776), clock 26, endpoint 14099789 + 14348907 z. -/
def route89 : Chain :=
  ⟨⟨593493778, 603979776⟩, 26, [], 26⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593493778 603979776 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 8122 (mod 8192): B = 598875922 (mod 603979776), clock 26, endpoint 42682961 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨598875922, 603979776⟩, 26, [], 26⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598875922 603979776 :=
  path (face J) hinv route90 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow7Depth13
