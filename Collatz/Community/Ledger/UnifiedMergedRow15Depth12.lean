import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,15) depth 12: eighteen merged classes

Row (2,15) is `B = 6582034 + 18874368 n` (mali's V J map n-70e7a5cbda).
Depth <= 11 merged classes were formalized separately
(UnifiedMergedRow15, UnifiedMergedRow15Deep); these are the minimal
equal-clock merged classes at depth 12 outside mali's largest paid
class: n = 136, 629, 1068, 1168, 1456, 1512, 1765, 1789, 2076, 2108, 2200, 2720, 2837, 3120, 3941, 3944, 3964, 4020 mod 4096.
Arms `B` and `9B-1` meet at equal clock 33, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 18/4096 of row parameter,
pairwise disjoint, disjoint from depth <= 11 classes and from mali's
largest paid row-15 class `n = 2 (mod 4)` (the one further depth-12
minimal class n = 2626 mod 4096 is a largest subclass, excluded).
Ternary overlap not computed, so no net coverage claimed. Rest of
row, both callbacks, Collatz remain open; Unified Height-1 alone
would not prove Collatz. -/

namespace CollatzConjecture.UnifiedMergedRow15Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 136 (mod 4096): B = 2573496082 (mod 77309411328), clock 33, endpoint 38689670 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨2573496082, 77309411328⟩, 33, [], 33⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2573496082 77309411328 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 629 (mod 4096): B = 11878559506 (mod 77309411328), clock 33, endpoint 59527001 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨11878559506, 77309411328⟩, 33, [], 33⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11878559506 77309411328 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1068 (mod 4096): B = 20164407058 (mod 77309411328), clock 33, endpoint 101049851 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨20164407058, 77309411328⟩, 33, [], 33⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20164407058 77309411328 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1168 (mod 4096): B = 22051843858 (mod 77309411328), clock 33, endpoint 36836120 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨22051843858, 77309411328⟩, 33, [], 33⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22051843858 77309411328 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1456 (mod 4096): B = 27487661842 (mod 77309411328), clock 33, endpoint 137748863 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨27487661842, 77309411328⟩, 33, [], 33⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27487661842 77309411328 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1512 (mod 4096): B = 28544626450 (mod 77309411328), clock 33, endpoint 47681876 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨28544626450, 77309411328⟩, 33, [], 33⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28544626450 77309411328 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1765 (mod 4096): B = 33319841554 (mod 77309411328), clock 33, endpoint 166975652 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨33319841554, 77309411328⟩, 33, [], 33⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33319841554 77309411328 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1789 (mod 4096): B = 33772826386 (mod 77309411328), clock 33, endpoint 507737081 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨33772826386, 77309411328⟩, 33, [], 33⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33772826386 77309411328 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2076 (mod 4096): B = 39189770002 (mod 77309411328), clock 33, endpoint 196391612 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨39189770002, 77309411328⟩, 33, [], 33⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39189770002 77309411328 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2108 (mod 4096): B = 39793749778 (mod 77309411328), clock 33, endpoint 598255004 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨39793749778, 77309411328⟩, 33, [], 33⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39793749778 77309411328 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2200 (mod 4096): B = 41530191634 (mod 77309411328), clock 33, endpoint 69373388 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨41530191634, 77309411328⟩, 33, [], 33⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41530191634 77309411328 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2720 (mod 4096): B = 51344862994 (mod 77309411328), clock 33, endpoint 257304404 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨51344862994, 77309411328⟩, 33, [], 33⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51344862994 77309411328 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2837 (mod 4096): B = 53553164050 (mod 77309411328), clock 33, endpoint 268370858 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨53553164050, 77309411328⟩, 33, [], 33⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53553164050 77309411328 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3120 (mod 4096): B = 58894610194 (mod 77309411328), clock 33, endpoint 98379479 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨58894610194, 77309411328⟩, 33, [], 33⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58894610194 77309411328 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3941 (mod 4096): B = 74390466322 (mod 77309411328), clock 33, endpoint 1118378360 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨74390466322, 77309411328⟩, 33, [], 33⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74390466322 77309411328 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3944 (mod 4096): B = 74447089426 (mod 77309411328), clock 33, endpoint 373076543 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨74447089426, 77309411328⟩, 33, [], 33⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74447089426 77309411328 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3964 (mod 4096): B = 74824576786 (mod 77309411328), clock 33, endpoint 374968244 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨74824576786, 77309411328⟩, 33, [], 33⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74824576786 77309411328 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4020 (mod 4096): B = 75881541394 (mod 77309411328), clock 33, endpoint 126755003 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨75881541394, 77309411328⟩, 33, [], 33⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75881541394 77309411328 :=
  path (face J) hinv route17 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow15Depth12
