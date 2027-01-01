import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified row (2,12): thirty-eight merged classes at depth 12

Row (2,12) is `B = 683794 + 2359296 n` (mali's V J map
n-70e7a5cbda). The thirty-eight whole residue classes below
(`n = 54, 190, 250, 312, 418, 556, 614, 788, 918, 920, 985, 1051, 1054, 1086, 1351, 1425, 1577, 1609, 1692, 1814, 1911, 2209, 2215, 2556, 2588, 2692, 2778, 2874, 3049, 3089, 3111, 3150, 3240, 3336, 3560, 3777, 3850, 4064 (mod 4096)`) have arms `B` and `9B - 1` meeting at
equal clock 30 with no helpers, so the empty-hop chain pays
each at every Unified rank `WalletUnifiedResidual.V J` via
anton's `WalletBottomFork.path`/`face`, with an explicit
`hinv` binder per theorem. Together they are 38/4096 of the
row parameter, pairwise disjoint, disjoint from the depth
at most 11 classes formalized separately and from mali's
largest paid row-(2,12) class `n = 5 (mod 8)` (five further
minimal depth-12 classes are subclasses of it and excluded).
Identification is by exact recomputation here; the minimality
scan in verify.py finds exactly 43 minimal equal-clock
classes at depth 12, these 38 plus the five largest
subclasses, and no completeness claim is made beyond that
scan. Ternary overlap is not computed, so no net new
coverage is claimed beyond these classes. The rest of row
(2,12), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow12Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 54 (mod 4096): B = 128085778 (mod 9663676416), arms meet at
clock 30, endpoint 570557 + 43046721 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨128085778, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128085778 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 190 (mod 4096): B = 448950034 (mod 9663676416), arms meet at
clock 30, endpoint 5999528 + 129140163 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨448950034, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 448950034 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 250 (mod 4096): B = 590507794 (mod 9663676416), arms meet at
clock 30, endpoint 7891229 + 129140163 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨590507794, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 590507794 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 312 (mod 4096): B = 736784146 (mod 9663676416), arms meet at
clock 30, endpoint 3281996 + 43046721 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨736784146, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 736784146 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 418 (mod 4096): B = 986869522 (mod 9663676416), arms meet at
clock 30, endpoint 4395998 + 43046721 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨986869522, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 986869522 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 556 (mod 4096): B = 1312452370 (mod 9663676416), arms meet at
clock 30, endpoint 5846303 + 43046721 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨1312452370, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1312452370 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 614 (mod 4096): B = 1449291538 (mod 9663676416), arms meet at
clock 30, endpoint 19367552 + 129140163 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨1449291538, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1449291538 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 788 (mod 4096): B = 1859809042 (mod 9663676416), arms meet at
clock 30, endpoint 2761499 + 14348907 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨1859809042, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1859809042 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 918 (mod 4096): B = 2166517522 (mod 9663676416), arms meet at
clock 30, endpoint 28952174 + 129140163 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨2166517522, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2166517522 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 920 (mod 4096): B = 2171236114 (mod 9663676416), arms meet at
clock 30, endpoint 9671744 + 43046721 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨2171236114, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2171236114 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 985 (mod 4096): B = 2324590354 (mod 9663676416), arms meet at
clock 30, endpoint 279581159 + 1162261467 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨2324590354, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2324590354 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1051 (mod 4096): B = 2480303890 (mod 9663676416), arms meet at
clock 30, endpoint 33145445 + 129140163 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨2480303890, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2480303890 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1054 (mod 4096): B = 2487381778 (mod 9663676416), arms meet at
clock 30, endpoint 99720092 + 387420489 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨2487381778, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2487381778 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1086 (mod 4096): B = 2562879250 (mod 9663676416), arms meet at
clock 30, endpoint 11416313 + 43046721 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨2562879250, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2562879250 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1351 (mod 4096): B = 3188092690 (mod 9663676416), arms meet at
clock 30, endpoint 14201318 + 43046721 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨3188092690, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3188092690 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1425 (mod 4096): B = 3362680594 (mod 9663676416), arms meet at
clock 30, endpoint 134811155 + 387420489 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨3362680594, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3362680594 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1577 (mod 4096): B = 3721293586 (mod 9663676416), arms meet at
clock 30, endpoint 149188088 + 387420489 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨3721293586, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3721293586 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1609 (mod 4096): B = 3796791058 (mod 9663676416), arms meet at
clock 30, endpoint 16912757 + 43046721 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨3796791058, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3796791058 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1692 (mod 4096): B = 3992612626 (mod 9663676416), arms meet at
clock 30, endpoint 53355125 + 129140163 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨3992612626, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3992612626 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1814 (mod 4096): B = 4280446738 (mod 9663676416), arms meet at
clock 30, endpoint 19067195 + 43046721 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨4280446738, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4280446738 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1911 (mod 4096): B = 4509298450 (mod 9663676416), arms meet at
clock 30, endpoint 60259835 + 129140163 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨4509298450, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4509298450 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2209 (mod 4096): B = 5212368658 (mod 9663676416), arms meet at
clock 30, endpoint 69655286 + 129140163 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨5212368658, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5212368658 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2215 (mod 4096): B = 5226524434 (mod 9663676416), arms meet at
clock 30, endpoint 69844457 + 129140163 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨5226524434, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5226524434 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2556 (mod 4096): B = 6031044370 (mod 9663676416), arms meet at
clock 30, endpoint 241786883 + 387420489 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨6031044370, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6031044370 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2588 (mod 4096): B = 6106541842 (mod 9663676416), arms meet at
clock 30, endpoint 27201512 + 43046721 z, no helpers. -/
def route24 : Chain :=
  ⟨⟨6106541842, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6106541842 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2692 (mod 4096): B = 6351908626 (mod 9663676416), arms meet at
clock 30, endpoint 763951358 + 1162261467 z, no helpers. -/
def route25 : Chain :=
  ⟨⟨6351908626, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6351908626 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2778 (mod 4096): B = 6554808082 (mod 9663676416), arms meet at
clock 30, endpoint 87594923 + 129140163 z, no helpers. -/
def route26 : Chain :=
  ⟨⟨6554808082, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6554808082 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2874 (mod 4096): B = 6781300498 (mod 9663676416), arms meet at
clock 30, endpoint 271864937 + 387420489 z, no helpers. -/
def route27 : Chain :=
  ⟨⟨6781300498, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6781300498 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3049 (mod 4096): B = 7194177298 (mod 9663676416), arms meet at
clock 30, endpoint 96139109 + 129140163 z, no helpers. -/
def route28 : Chain :=
  ⟨⟨7194177298, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7194177298 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3089 (mod 4096): B = 7288549138 (mod 9663676416), arms meet at
clock 30, endpoint 97400243 + 129140163 z, no helpers. -/
def route29 : Chain :=
  ⟨⟨7288549138, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7288549138 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3111 (mod 4096): B = 7340453650 (mod 9663676416), arms meet at
clock 30, endpoint 32697956 + 43046721 z, no helpers. -/
def route30 : Chain :=
  ⟨⟨7340453650, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7340453650 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3150 (mod 4096): B = 7432466194 (mod 9663676416), arms meet at
clock 30, endpoint 33107825 + 43046721 z, no helpers. -/
def route31 : Chain :=
  ⟨⟨7432466194, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7432466194 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3240 (mod 4096): B = 7644802834 (mod 9663676416), arms meet at
clock 30, endpoint 102161027 + 129140163 z, no helpers. -/
def route32 : Chain :=
  ⟨⟨7644802834, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7644802834 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3336 (mod 4096): B = 7871295250 (mod 9663676416), arms meet at
clock 30, endpoint 11687528 + 14348907 z, no helpers. -/
def route33 : Chain :=
  ⟨⟨7871295250, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7871295250 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3560 (mod 4096): B = 8399777554 (mod 9663676416), arms meet at
clock 30, endpoint 37416701 + 43046721 z, no helpers. -/
def route34 : Chain :=
  ⟨⟨8399777554, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8399777554 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3777 (mod 4096): B = 8911744786 (mod 9663676416), arms meet at
clock 30, endpoint 119091755 + 129140163 z, no helpers. -/
def route35 : Chain :=
  ⟨⟨8911744786, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8911744786 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3850 (mod 4096): B = 9083973394 (mod 9663676416), arms meet at
clock 30, endpoint 121393325 + 129140163 z, no helpers. -/
def route36 : Chain :=
  ⟨⟨9083973394, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9083973394 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4064 (mod 4096): B = 9588862738 (mod 9663676416), arms meet at
clock 30, endpoint 14237822 + 14348907 z, no helpers. -/
def route37 : Chain :=
  ⟨⟨9588862738, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9588862738 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow12Depth12
