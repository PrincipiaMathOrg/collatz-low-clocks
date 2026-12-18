import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,12) depth 11: twenty-one merged classes

Row (2,12) is `B = 683794 + 2359296 n` (mali's V J map n-70e7a5cbda).
Each class is `n = r (mod 2048)`, arms `B` and `9B-1` meet at equal
clock 29, no helpers, empty-hop chain pays at Unified rank
`WalletUnifiedResidual.V J` via anton's `WalletBottomFork.path`/`face`.
Together 21/2048 of row parameter, pairwise disjoint, disjoint from
depth<=10 classes formalized separately and from mali's largest paid
row-12 class `n = 5 (mod 8)` (three further depth-11 minimal classes
excluded as its subclasses). No completeness claim vs mali splitting;
ternary overlap not computed. Rest of row, both callbacks, Collatz
remain open. -/

namespace CollatzConjecture.UnifiedMergedRow12Depth11
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 41 (mod 2048): B = 97414930 (mod 4831838208), clock 29, endpoint 2603603 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨97414930, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97414930 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 102 (mod 2048): B = 241331986 (mod 4831838208), clock 29, endpoint 2150021 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨241331986, 4831838208⟩, 29, [], 29⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241331986 4831838208 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 132 (mod 2048): B = 312110866 (mod 4831838208), clock 29, endpoint 25025294 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨312110866, 4831838208⟩, 29, [], 29⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312110866 4831838208 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 406 (mod 2048): B = 958557970 (mod 4831838208), clock 29, endpoint 8539769 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨958557970, 4831838208⟩, 29, [], 29⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 958557970 4831838208 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 473 (mod 2048): B = 1116630802 (mod 4831838208), clock 29, endpoint 89532317 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨1116630802, 4831838208⟩, 29, [], 29⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116630802 4831838208 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 489 (mod 2048): B = 1154379538 (mod 4831838208), clock 29, endpoint 10284338 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨1154379538, 4831838208⟩, 29, [], 29⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154379538 4831838208 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 680 (mod 2048): B = 1605005074 (mod 4831838208), clock 29, endpoint 14298950 + 43046721 z. -/
def route6 : Chain :=
  ⟨⟨1605005074, 4831838208⟩, 29, [], 29⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605005074 4831838208 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1020 (mod 2048): B = 2407165714 (mod 4831838208), clock 29, endpoint 64336133 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨2407165714, 4831838208⟩, 29, [], 29⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2407165714 4831838208 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1068 (mod 2048): B = 2520411922 (mod 4831838208), clock 29, endpoint 7484762 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨2520411922, 4831838208⟩, 29, [], 29⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2520411922 4831838208 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1180 (mod 2048): B = 2784653074 (mod 4831838208), clock 29, endpoint 24808403 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨2784653074, 4831838208⟩, 29, [], 29⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2784653074 4831838208 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1217 (mod 2048): B = 2871947026 (mod 4831838208), clock 29, endpoint 25586102 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨2871947026, 4831838208⟩, 29, [], 29⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871947026 4831838208 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1338 (mod 2048): B = 3157421842 (mod 4831838208), clock 29, endpoint 84388169 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨3157421842, 4831838208⟩, 29, [], 29⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3157421842 4831838208 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1399 (mod 2048): B = 3301338898 (mod 4831838208), clock 29, endpoint 29411543 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨3301338898, 4831838208⟩, 29, [], 29⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301338898 4831838208 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1432 (mod 2048): B = 3379195666 (mod 4831838208), clock 29, endpoint 10035056 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨3379195666, 4831838208⟩, 29, [], 29⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3379195666 4831838208 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1566 (mod 2048): B = 3695341330 (mod 4831838208), clock 29, endpoint 98765102 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨3695341330, 4831838208⟩, 29, [], 29⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3695341330 4831838208 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1614 (mod 2048): B = 3808587538 (mod 4831838208), clock 29, endpoint 11310203 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨3808587538, 4831838208⟩, 29, [], 29⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3808587538 4831838208 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1703 (mod 2048): B = 4018564882 (mod 4831838208), clock 29, endpoint 35801291 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨4018564882, 4831838208⟩, 29, [], 29⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4018564882 4831838208 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1726 (mod 2048): B = 4072828690 (mod 4831838208), clock 29, endpoint 36284726 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨4072828690, 4831838208⟩, 29, [], 29⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4072828690 4831838208 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1786 (mod 2048): B = 4214386450 (mod 4831838208), clock 29, endpoint 37545860 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨4214386450, 4831838208⟩, 29, [], 29⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4214386450 4831838208 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1937 (mod 2048): B = 4570640146 (mod 4831838208), clock 29, endpoint 122159144 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨4570640146, 4831838208⟩, 29, [], 29⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4570640146 4831838208 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2024 (mod 2048): B = 4775898898 (mod 4831838208), clock 29, endpoint 14182787 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨4775898898, 4831838208⟩, 29, [], 29⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4775898898 4831838208 :=
  path (face J) hinv route20 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow12Depth11
