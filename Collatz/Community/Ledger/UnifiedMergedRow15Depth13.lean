import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,15) depth 13: thirty-six merged classes

Row (2,15) is `B = 6582034 + 18874368 n` (mali's V J map n-70e7a5cbda).
Depth <= 12 merged classes were formalized separately
(UnifiedMergedRow15, UnifiedMergedRow15Deep, UnifiedMergedRow15Depth12);
these are the minimal equal-clock merged classes at depth 13 outside
mali's largest paid class: n = 144, 165, 488, 600, 892, 1084, 1176, 1461, 1653, 1772, 2092, 2433, 2480, 2917, 3316, 3488, 4125, 4504, 4560, 4684, 4732, 4797, 4861, 4968, 5232, 5493, 6192, 6876, 6885, 6989, 7092, 7196, 7304, 7720, 7840, 7957 mod 8192.
Arms `B` and `9B-1` meet at equal clock 34, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 36/8192 of row parameter,
pairwise disjoint, disjoint from depth <= 12 classes and from mali's
largest paid row-15 class `n = 2 (mod 4)` (the two further depth-13
minimal classes n = 5682, 7746 mod 8192 are largest subclasses,
excluded). Ternary overlap not computed, so no net coverage claimed.
Rest of row, both callbacks, Collatz remain open; Unified Height-1
alone would not prove Collatz. -/

namespace CollatzConjecture.UnifiedMergedRow15Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 144 (mod 8192): B = 2724491026 (mod 154618822656), clock 34, endpoint 6826619 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨2724491026, 154618822656⟩, 34, [], 34⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2724491026 154618822656 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 165 (mod 8192): B = 3120852754 (mod 154618822656), clock 34, endpoint 23459285 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨3120852754, 154618822656⟩, 34, [], 34⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3120852754 154618822656 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 488 (mod 8192): B = 9217273618 (mod 154618822656), clock 34, endpoint 23095253 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨9217273618, 154618822656⟩, 34, [], 34⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9217273618 154618822656 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 600 (mod 8192): B = 11331202834 (mod 154618822656), clock 34, endpoint 9464006 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨11331202834, 154618822656⟩, 34, [], 34⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11331202834 154618822656 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 892 (mod 8192): B = 16842518290 (mod 154618822656), clock 34, endpoint 126604316 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨16842518290, 154618822656⟩, 34, [], 34⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16842518290 154618822656 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1084 (mod 8192): B = 20466396946 (mod 154618822656), clock 34, endpoint 461534456 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨20466396946, 154618822656⟩, 34, [], 34⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20466396946 154618822656 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1176 (mod 8192): B = 22202838802 (mod 154618822656), clock 34, endpoint 55632521 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨22202838802, 154618822656⟩, 34, [], 34⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22202838802 154618822656 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1461 (mod 8192): B = 27582033682 (mod 154618822656), clock 34, endpoint 69110894 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨27582033682, 154618822656⟩, 34, [], 34⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27582033682 154618822656 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1653 (mod 8192): B = 31205912338 (mod 154618822656), clock 34, endpoint 234573185 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨31205912338, 154618822656⟩, 34, [], 34⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31205912338 154618822656 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1772 (mod 8192): B = 33451962130 (mod 154618822656), clock 34, endpoint 83818874 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨33451962130, 154618822656⟩, 34, [], 34⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33451962130 154618822656 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2092 (mod 8192): B = 39491759890 (mod 154618822656), clock 34, endpoint 296857460 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨39491759890, 154618822656⟩, 34, [], 34⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39491759890 154618822656 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2433 (mod 8192): B = 45927919378 (mod 154618822656), clock 34, endpoint 38359748 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨45927919378, 154618822656⟩, 34, [], 34⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45927919378 154618822656 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2480 (mod 8192): B = 46815014674 (mod 154618822656), clock 34, endpoint 351905978 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨46815014674, 154618822656⟩, 34, [], 34⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46815014674 154618822656 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2917 (mod 8192): B = 55063113490 (mod 154618822656), clock 34, endpoint 1241719490 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨55063113490, 154618822656⟩, 34, [], 34⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55063113490 154618822656 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3316 (mod 8192): B = 62593986322 (mod 154618822656), clock 34, endpoint 156838556 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨62593986322, 154618822656⟩, 34, [], 34⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62593986322 154618822656 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3488 (mod 8192): B = 65840377618 (mod 154618822656), clock 34, endpoint 164972873 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨65840377618, 154618822656⟩, 34, [], 34⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65840377618 154618822656 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4125 (mod 8192): B = 77863350034 (mod 154618822656), clock 34, endpoint 585294662 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨77863350034, 154618822656⟩, 34, [], 34⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77863350034 154618822656 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4504 (mod 8192): B = 85016735506 (mod 154618822656), clock 34, endpoint 71007365 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨85016735506, 154618822656⟩, 34, [], 34⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85016735506 154618822656 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4560 (mod 8192): B = 86073700114 (mod 154618822656), clock 34, endpoint 215670476 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨86073700114, 154618822656⟩, 34, [], 34⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86073700114 154618822656 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4684 (mod 8192): B = 88414121746 (mod 154618822656), clock 34, endpoint 664604252 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨88414121746, 154618822656⟩, 34, [], 34⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88414121746 154618822656 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4732 (mod 8192): B = 89320091410 (mod 154618822656), clock 34, endpoint 223804793 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨89320091410, 154618822656⟩, 34, [], 34⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89320091410 154618822656 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4797 (mod 8192): B = 90546925330 (mod 154618822656), clock 34, endpoint 680636423 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨90546925330, 154618822656⟩, 34, [], 34⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90546925330 154618822656 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4861 (mod 8192): B = 91754884882 (mod 154618822656), clock 34, endpoint 2069149772 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨91754884882, 154618822656⟩, 34, [], 34⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91754884882 154618822656 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4968 (mod 8192): B = 93774442258 (mod 154618822656), clock 34, endpoint 704897498 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨93774442258, 154618822656⟩, 34, [], 34⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93774442258 154618822656 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5232 (mod 8192): B = 98757275410 (mod 154618822656), clock 34, endpoint 82483688 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨98757275410, 154618822656⟩, 34, [], 34⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98757275410 154618822656 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5493 (mod 8192): B = 103683485458 (mod 154618822656), clock 34, endpoint 259794416 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨103683485458, 154618822656⟩, 34, [], 34⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103683485458 154618822656 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6192 (mod 8192): B = 116876668690 (mod 154618822656), clock 34, endpoint 292851902 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨116876668690, 154618822656⟩, 34, [], 34⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116876668690 154618822656 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6876 (mod 8192): B = 129786736402 (mod 154618822656), clock 34, endpoint 325199999 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨129786736402, 154618822656⟩, 34, [], 34⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129786736402 154618822656 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6885 (mod 8192): B = 129956605714 (mod 154618822656), clock 34, endpoint 976876895 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨129956605714, 154618822656⟩, 34, [], 34⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129956605714 154618822656 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6989 (mod 8192): B = 131919539986 (mod 154618822656), clock 34, endpoint 991632167 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨131919539986, 154618822656⟩, 34, [], 34⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131919539986 154618822656 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7092 (mod 8192): B = 133863599890 (mod 154618822656), clock 34, endpoint 335415188 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨133863599890, 154618822656⟩, 34, [], 34⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133863599890 154618822656 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7196 (mod 8192): B = 135826534162 (mod 154618822656), clock 34, endpoint 1021000835 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨135826534162, 154618822656⟩, 34, [], 34⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135826534162 154618822656 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7304 (mod 8192): B = 137864965906 (mod 154618822656), clock 34, endpoint 3108970856 + 3486784401 z. -/
def route32 : Chain :=
  ⟨⟨137864965906, 154618822656⟩, 34, [], 34⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137864965906 154618822656 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7720 (mod 8192): B = 145716702994 (mod 154618822656), clock 34, endpoint 121704968 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨145716702994, 154618822656⟩, 34, [], 34⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145716702994 154618822656 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7840 (mod 8192): B = 147981627154 (mod 154618822656), clock 34, endpoint 1112370023 + 1162261467 z. -/
def route34 : Chain :=
  ⟨⟨147981627154, 154618822656⟩, 34, [], 34⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147981627154 154618822656 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7957 (mod 8192): B = 150189928210 (mod 154618822656), clock 34, endpoint 1128969704 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨150189928210, 154618822656⟩, 34, [], 34⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150189928210 154618822656 :=
  path (face J) hinv route35 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow15Depth13
