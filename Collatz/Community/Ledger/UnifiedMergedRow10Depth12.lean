import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,10): forty-five merged classes at depth 12

Row (2,10) is `B = 388882 + 589824 n` (mali's V J map
n-70e7a5cbda). Depth at most 11 merged classes were formalized
separately (UnifiedMergedRow10, UnifiedMergedRow10Deep,
UnifiedMergedRow10Depth11). Each class below is a whole residue
class `n = r (mod 4096)` whose two arms `B` and `9B - 1` meet at
equal clock 28 with no helpers, so the empty-hop chain pays it at
every Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 45/4096 of the
row parameter, pairwise disjoint, and disjoint from the depth at
most 11 classes (including the depth-8 subclass `n = 1 (mod 256)`
of mali's largest paid row-(2,10) class, formalized separately).
Identification is by exact recomputation here; the scan in
verify.py finds exactly these forty-five minimal equal-clock
classes at depth 12 outside the depth at most 11 classes, and no
completeness claim is made beyond that scan. Ternary overlap is
not computed, so no net new coverage is claimed. Forty-five
residue classes only: the rest of row (2,10), both callbacks, and
Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow10Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 157 (mod 4096): B = 92991250 (mod 2415919104), arms meet at
clock 28, endpoint 552305 + 14348907 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨92991250, 2415919104⟩, 28, [], 28⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92991250 2415919104 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 220 (mod 4096): B = 130150162 (mod 2415919104), arms meet at
clock 28, endpoint 6957029 + 129140163 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨130150162, 2415919104⟩, 28, [], 28⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130150162 2415919104 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 249 (mod 4096): B = 147255058 (mod 2415919104), arms meet at
clock 28, endpoint 874595 + 14348907 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨147255058, 2415919104⟩, 28, [], 28⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147255058 2415919104 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 316 (mod 4096): B = 186773266 (mod 2415919104), arms meet at
clock 28, endpoint 1109306 + 14348907 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨186773266, 2415919104⟩, 28, [], 28⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186773266 2415919104 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 335 (mod 4096): B = 197979922 (mod 2415919104), arms meet at
clock 28, endpoint 3527597 + 43046721 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨197979922, 2415919104⟩, 28, [], 28⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197979922 2415919104 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 494 (mod 4096): B = 291761938 (mod 2415919104), arms meet at
clock 28, endpoint 5198600 + 43046721 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨291761938, 2415919104⟩, 28, [], 28⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 291761938 2415919104 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 540 (mod 4096): B = 318893842 (mod 2415919104), arms meet at
clock 28, endpoint 5682035 + 43046721 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨318893842, 2415919104⟩, 28, [], 28⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 318893842 2415919104 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 660 (mod 4096): B = 389672722 (mod 2415919104), arms meet at
clock 28, endpoint 6943169 + 43046721 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨389672722, 2415919104⟩, 28, [], 28⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 389672722 2415919104 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 843 (mod 4096): B = 497610514 (mod 2415919104), arms meet at
clock 28, endpoint 2955467 + 14348907 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨497610514, 2415919104⟩, 28, [], 28⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 497610514 2415919104 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 962 (mod 4096): B = 567799570 (mod 2415919104), arms meet at
clock 28, endpoint 30351071 + 129140163 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨567799570, 2415919104⟩, 28, [], 28⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 567799570 2415919104 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 977 (mod 4096): B = 576646930 (mod 2415919104), arms meet at
clock 28, endpoint 3424889 + 14348907 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨576646930, 2415919104⟩, 28, [], 28⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 576646930 2415919104 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1130 (mod 4096): B = 666890002 (mod 2415919104), arms meet at
clock 28, endpoint 11882612 + 43046721 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨666890002, 2415919104⟩, 28, [], 28⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 666890002 2415919104 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1136 (mod 4096): B = 670428946 (mod 2415919104), arms meet at
clock 28, endpoint 3981890 + 14348907 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨670428946, 2415919104⟩, 28, [], 28⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 670428946 2415919104 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1247 (mod 4096): B = 735899410 (mod 2415919104), arms meet at
clock 28, endpoint 13112219 + 43046721 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨735899410, 2415919104⟩, 28, [], 28⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 735899410 2415919104 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1266 (mod 4096): B = 747106066 (mod 2415919104), arms meet at
clock 28, endpoint 39935693 + 129140163 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨747106066, 2415919104⟩, 28, [], 28⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 747106066 2415919104 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1341 (mod 4096): B = 791342866 (mod 2415919104), arms meet at
clock 28, endpoint 4700036 + 14348907 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨791342866, 2415919104⟩, 28, [], 28⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 791342866 2415919104 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1388 (mod 4096): B = 819064594 (mod 2415919104), arms meet at
clock 28, endpoint 14594051 + 43046721 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨819064594, 2415919104⟩, 28, [], 28⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 819064594 2415919104 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1448 (mod 4096): B = 854454034 (mod 2415919104), arms meet at
clock 28, endpoint 137021564 + 387420489 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨854454034, 2415919104⟩, 28, [], 28⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 854454034 2415919104 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1653 (mod 4096): B = 975367954 (mod 2415919104), arms meet at
clock 28, endpoint 156411506 + 387420489 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨975367954, 2415919104⟩, 28, [], 28⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 975367954 2415919104 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1655 (mod 4096): B = 976547602 (mod 2415919104), arms meet at
clock 28, endpoint 52200227 + 129140163 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨976547602, 2415919104⟩, 28, [], 28⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 976547602 2415919104 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1751 (mod 4096): B = 1033170706 (mod 2415919104), arms meet at
clock 28, endpoint 6136328 + 14348907 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨1033170706, 2415919104⟩, 28, [], 28⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1033170706 2415919104 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1946 (mod 4096): B = 1148186386 (mod 2415919104), arms meet at
clock 28, endpoint 61374977 + 129140163 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨1148186386, 2415919104⟩, 28, [], 28⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1148186386 2415919104 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 1996 (mod 4096): B = 1177677586 (mod 2415919104), arms meet at
clock 28, endpoint 20983799 + 43046721 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨1177677586, 2415919104⟩, 28, [], 28⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1177677586 2415919104 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2073 (mod 4096): B = 1223094034 (mod 2415919104), arms meet at
clock 28, endpoint 7264343 + 14348907 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨1223094034, 2415919104⟩, 28, [], 28⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1223094034 2415919104 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2130 (mod 4096): B = 1256714002 (mod 2415919104), arms meet at
clock 28, endpoint 201528587 + 387420489 z, no helpers. -/
def route24 : Chain :=
  ⟨⟨1256714002, 2415919104⟩, 28, [], 28⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1256714002 2415919104 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2162 (mod 4096): B = 1275588370 (mod 2415919104), arms meet at
clock 28, endpoint 22728368 + 43046721 z, no helpers. -/
def route25 : Chain :=
  ⟨⟨1275588370, 2415919104⟩, 28, [], 28⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1275588370 2415919104 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2544 (mod 4096): B = 1500901138 (mod 2415919104), arms meet at
clock 28, endpoint 26742980 + 43046721 z, no helpers. -/
def route26 : Chain :=
  ⟨⟨1500901138, 2415919104⟩, 28, [], 28⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1500901138 2415919104 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2570 (mod 4096): B = 1516236562 (mod 2415919104), arms meet at
clock 28, endpoint 81048674 + 129140163 z, no helpers. -/
def route27 : Chain :=
  ⟨⟨1516236562, 2415919104⟩, 28, [], 28⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1516236562 2415919104 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 2749 (mod 4096): B = 1621815058 (mod 2415919104), arms meet at
clock 28, endpoint 28897418 + 43046721 z, no helpers. -/
def route28 : Chain :=
  ⟨⟨1621815058, 2415919104⟩, 28, [], 28⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1621815058 2415919104 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 2751 (mod 4096): B = 1622994706 (mod 2415919104), arms meet at
clock 28, endpoint 9639479 + 14348907 z, no helpers. -/
def route29 : Chain :=
  ⟨⟨1622994706, 2415919104⟩, 28, [], 28⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1622994706 2415919104 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 2881 (mod 4096): B = 1699671826 (mod 2415919104), arms meet at
clock 28, endpoint 817685948 + 1162261467 z, no helpers. -/
def route30 : Chain :=
  ⟨⟨1699671826, 2415919104⟩, 28, [], 28⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1699671826 2415919104 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3115 (mod 4096): B = 1837690642 (mod 2415919104), arms meet at
clock 28, endpoint 10914626 + 14348907 z, no helpers. -/
def route31 : Chain :=
  ⟨⟨1837690642, 2415919104⟩, 28, [], 28⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1837690642 2415919104 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3159 (mod 4096): B = 1863642898 (mod 2415919104), arms meet at
clock 28, endpoint 33206294 + 43046721 z, no helpers. -/
def route32 : Chain :=
  ⟨⟨1863642898, 2415919104⟩, 28, [], 28⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1863642898 2415919104 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3224 (mod 4096): B = 1901981458 (mod 2415919104), arms meet at
clock 28, endpoint 101668223 + 129140163 z, no helpers. -/
def route33 : Chain :=
  ⟨⟨1901981458, 2415919104⟩, 28, [], 28⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1901981458 2415919104 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3320 (mod 4096): B = 1958604562 (mod 2415919104), arms meet at
clock 28, endpoint 11632772 + 14348907 z, no helpers. -/
def route34 : Chain :=
  ⟨⟨1958604562, 2415919104⟩, 28, [], 28⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1958604562 2415919104 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3429 (mod 4096): B = 2022895378 (mod 2415919104), arms meet at
clock 28, endpoint 108131537 + 129140163 z, no helpers. -/
def route35 : Chain :=
  ⟨⟨2022895378, 2415919104⟩, 28, [], 28⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2022895378 2415919104 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3525 (mod 4096): B = 2079518482 (mod 2415919104), arms meet at
clock 28, endpoint 12350918 + 14348907 z, no helpers. -/
def route36 : Chain :=
  ⟨⟨2079518482, 2415919104⟩, 28, [], 28⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2079518482 2415919104 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 3544 (mod 4096): B = 2090725138 (mod 2415919104), arms meet at
clock 28, endpoint 37252433 + 43046721 z, no helpers. -/
def route37 : Chain :=
  ⟨⟨2090725138, 2415919104⟩, 28, [], 28⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2090725138 2415919104 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 3618 (mod 4096): B = 2134372114 (mod 2415919104), arms meet at
clock 28, endpoint 38030132 + 43046721 z, no helpers. -/
def route38 : Chain :=
  ⟨⟨2134372114, 2415919104⟩, 28, [], 28⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2134372114 2415919104 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 3749 (mod 4096): B = 2211639058 (mod 2415919104), arms meet at
clock 28, endpoint 39406871 + 43046721 z, no helpers. -/
def route39 : Chain :=
  ⟨⟨2211639058, 2415919104⟩, 28, [], 28⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2211639058 2415919104 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 3847 (mod 4096): B = 2269441810 (mod 2415919104), arms meet at
clock 28, endpoint 13478933 + 14348907 z, no helpers. -/
def route40 : Chain :=
  ⟨⟨2269441810, 2415919104⟩, 28, [], 28⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2269441810 2415919104 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 3860 (mod 4096): B = 2277109522 (mod 2415919104), arms meet at
clock 28, endpoint 121720259 + 129140163 z, no helpers. -/
def route41 : Chain :=
  ⟨⟨2277109522, 2415919104⟩, 28, [], 28⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2277109522 2415919104 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 3935 (mod 4096): B = 2321346322 (mod 2415919104), arms meet at
clock 28, endpoint 13787210 + 14348907 z, no helpers. -/
def route42 : Chain :=
  ⟨⟨2321346322, 2415919104⟩, 28, [], 28⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2321346322 2415919104 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 3982 (mod 4096): B = 2349068050 (mod 2415919104), arms meet at
clock 28, endpoint 41855573 + 43046721 z, no helpers. -/
def route43 : Chain :=
  ⟨⟨2349068050, 2415919104⟩, 28, [], 28⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2349068050 2415919104 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 4048 (mod 4096): B = 2387996434 (mod 2415919104), arms meet at
clock 28, endpoint 14183066 + 14348907 z, no helpers. -/
def route44 : Chain :=
  ⟨⟨2387996434, 2415919104⟩, 28, [], 28⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2387996434 2415919104 :=
  path (face J) hinv route44 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow10Depth12
