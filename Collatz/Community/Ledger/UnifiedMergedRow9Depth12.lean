import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,9): twenty-seven depth-12 merged classes

Row (2,9) is `B = 241426 + 294912 n` (mali's V J map
n-70e7a5cbda). Merged classes of depth at most 11 were
formalized separately (UnifiedMergedRow9 and
UnifiedMergedRow9Deep). Each class below is a whole residue
class `n = r (mod 4096)` with
r in {23, 228, 345, 1021, 1023, 1153, 1387, 1431, 1636, 1701, 1797, 2021, 2119, 2207, 2525, 2617, 2703, 3004, 3140, 3211, 3292, 3345, 3615, 3709, 3964, 4021, 4023},
disjoint from those and from mali's largest paid row-9 class
`n = 2 (mod 4)` (seven further minimal depth-12 classes are
subclasses of it and are excluded), whose two arms `B` and
`9B - 1` meet at equal clock 27 with no helpers, so the
empty-hop chain pays it at every Unified rank
`WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 27/4096 of
the row parameter. Identification is by exact recomputation
here; overlap with ternary row-9 classes is not computed.
Twenty-seven residue classes only: the rest of row (2,9),
both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow9Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 23 (mod 4096): B = 7024402 (mod 1207959552), arms meet at
clock 27, endpoint 83441 + 14348907 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨7024402, 1207959552⟩, 27, [], 27⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7024402 1207959552 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 228 (mod 4096): B = 67481362 (mod 1207959552), arms meet at
clock 27, endpoint 801587 + 14348907 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨67481362, 1207959552⟩, 27, [], 27⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67481362 1207959552 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 345 (mod 4096): B = 101986066 (mod 1207959552), arms meet at
clock 27, endpoint 1211456 + 14348907 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨101986066, 1207959552⟩, 27, [], 27⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101986066 1207959552 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1021 (mod 4096): B = 301346578 (mod 1207959552), arms meet at
clock 27, endpoint 10738757 + 43046721 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨301346578, 1207959552⟩, 27, [], 27⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301346578 1207959552 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1023 (mod 4096): B = 301936402 (mod 1207959552), arms meet at
clock 27, endpoint 3586592 + 14348907 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨301936402, 1207959552⟩, 27, [], 27⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301936402 1207959552 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1153 (mod 4096): B = 340274962 (mod 1207959552), arms meet at
clock 27, endpoint 327402101 + 1162261467 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨340274962, 1207959552⟩, 27, [], 27⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340274962 1207959552 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1387 (mod 4096): B = 409284370 (mod 1207959552), arms meet at
clock 27, endpoint 4861739 + 14348907 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨409284370, 1207959552⟩, 27, [], 27⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409284370 1207959552 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1431 (mod 4096): B = 422260498 (mod 1207959552), arms meet at
clock 27, endpoint 15047633 + 43046721 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨422260498, 1207959552⟩, 27, [], 27⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422260498 1207959552 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1636 (mod 4096): B = 482717458 (mod 1207959552), arms meet at
clock 27, endpoint 17202071 + 43046721 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨482717458, 1207959552⟩, 27, [], 27⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482717458 1207959552 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1701 (mod 4096): B = 501886738 (mod 1207959552), arms meet at
clock 27, endpoint 53655554 + 129140163 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨501886738, 1207959552⟩, 27, [], 27⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501886738 1207959552 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1797 (mod 4096): B = 530198290 (mod 1207959552), arms meet at
clock 27, endpoint 6298031 + 14348907 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨530198290, 1207959552⟩, 27, [], 27⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530198290 1207959552 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2021 (mod 4096): B = 596258578 (mod 1207959552), arms meet at
clock 27, endpoint 21248210 + 43046721 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨596258578, 1207959552⟩, 27, [], 27⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596258578 1207959552 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2119 (mod 4096): B = 625159954 (mod 1207959552), arms meet at
clock 27, endpoint 7426046 + 14348907 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨625159954, 1207959552⟩, 27, [], 27⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625159954 1207959552 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2207 (mod 4096): B = 651112210 (mod 1207959552), arms meet at
clock 27, endpoint 7734323 + 14348907 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨651112210, 1207959552⟩, 27, [], 27⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651112210 1207959552 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2525 (mod 4096): B = 744894226 (mod 1207959552), arms meet at
clock 27, endpoint 8848325 + 14348907 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨744894226, 1207959552⟩, 27, [], 27⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744894226 1207959552 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2617 (mod 4096): B = 772026130 (mod 1207959552), arms meet at
clock 27, endpoint 9170615 + 14348907 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨772026130, 1207959552⟩, 27, [], 27⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772026130 1207959552 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2703 (mod 4096): B = 797388562 (mod 1207959552), arms meet at
clock 27, endpoint 28415657 + 43046721 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨797388562, 1207959552⟩, 27, [], 27⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 797388562 1207959552 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3004 (mod 4096): B = 886157074 (mod 1207959552), arms meet at
clock 27, endpoint 31579004 + 43046721 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨886157074, 1207959552⟩, 27, [], 27⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886157074 1207959552 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3140 (mod 4096): B = 926265106 (mod 1207959552), arms meet at
clock 27, endpoint 11002763 + 14348907 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨926265106, 1207959552⟩, 27, [], 27⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926265106 1207959552 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3211 (mod 4096): B = 947203858 (mod 1207959552), arms meet at
clock 27, endpoint 11251487 + 14348907 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨947203858, 1207959552⟩, 27, [], 27⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 947203858 1207959552 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3292 (mod 4096): B = 971091730 (mod 1207959552), arms meet at
clock 27, endpoint 3845081 + 4782969 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨971091730, 1207959552⟩, 27, [], 27⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 971091730 1207959552 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3345 (mod 4096): B = 986722066 (mod 1207959552), arms meet at
clock 27, endpoint 11720909 + 14348907 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨986722066, 1207959552⟩, 27, [], 27⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986722066 1207959552 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3615 (mod 4096): B = 1066348306 (mod 1207959552), arms meet at
clock 27, endpoint 38000279 + 43046721 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨1066348306, 1207959552⟩, 27, [], 27⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066348306 1207959552 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3709 (mod 4096): B = 1094070034 (mod 1207959552), arms meet at
clock 27, endpoint 12996056 + 14348907 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨1094070034, 1207959552⟩, 27, [], 27⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1094070034 1207959552 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3964 (mod 4096): B = 1169272594 (mod 1207959552), arms meet at
clock 27, endpoint 13889360 + 14348907 z, no helpers. -/
def route24 : Chain :=
  ⟨⟨1169272594, 1207959552⟩, 27, [], 27⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169272594 1207959552 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4021 (mod 4096): B = 1186082578 (mod 1207959552), arms meet at
clock 27, endpoint 380404046 + 387420489 z, no helpers. -/
def route25 : Chain :=
  ⟨⟨1186082578, 1207959552⟩, 27, [], 27⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1186082578 1207959552 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4023 (mod 4096): B = 1186672402 (mod 1207959552), arms meet at
clock 27, endpoint 126864407 + 129140163 z, no helpers. -/
def route26 : Chain :=
  ⟨⟨1186672402, 1207959552⟩, 27, [], 27⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1186672402 1207959552 :=
  path (face J) hinv route26 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow9Depth12
