import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,12) depth 14: 124 merged classes

Row (2,12) is `B = 683794 + 2359296 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately (credited, not
duplicated); these are the minimal equal-clock merged classes at
depth 14: n = 17, 62, 88, 168, 266, 354, 362, 401, 585, 705, 911, 1214, 1287, 1510, 1532, 1632, 1638, 1755, 1954, 2006, 2105, 2126, 2254, 2536, 2664, 2721, 2842, 2887, 3384, 3716, 3820, 3872, 3992, 4086, 4120, 4318, 4494, 4554, 4692, 4865, 5088, 5370, 5660, 5686, 5908, 6105, 6171, 6183, 6209, 6263, 6360, 6487, 6718, 6812, 6897, 7241, 7335, 7386, 7697, 7724, 7852, 8014, 8129, 8169, 8424, 8672, 8686, 8970, 8982, 9062, 9096, 9286, 9307, 9470, 9492, 9585, 9828, 9880, 9916, 10040, 10042, 10092, 10130, 10134, 10530, 10874, 11063, 11425, 11463, 11674, 11682, 11972, 11985, 12106, 12217, 12316, 12318, 12417, 12552, 12615, 12625, 12794, 12839, 12841, 13612, 13673, 13851, 13862, 13947, 14262, 14284, 14361, 14606, 15068, 15095, 15223, 15414, 15591, 15593, 15638, 15817, 16090, 16100, 16136 mod 16384.
Arms `B` and `9B-1` meet at equal clock 32, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 124/16384 of row
parameter, pairwise disjoint, disjoint from depth <= 13 classes and
from mali's largest paid row-12 class `n = 5 (mod 8)` (23
further minimal depth-14 classes are subclasses of it and excluded).
Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow12Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 17 (mod 16384): B = 40791826 (mod 38654705664), clock 32, endpoint 1226522 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨40791826, 38654705664⟩, 32, [], 32⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40791826 38654705664 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 62 (mod 16384): B = 146960146 (mod 38654705664), clock 32, endpoint 1472924 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨146960146, 38654705664⟩, 32, [], 32⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146960146 38654705664 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 88 (mod 16384): B = 208301842 (mod 38654705664), clock 32, endpoint 695909 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨208301842, 38654705664⟩, 32, [], 32⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208301842 38654705664 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 168 (mod 16384): B = 397045522 (mod 38654705664), clock 32, endpoint 11938286 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨397045522, 38654705664⟩, 32, [], 32⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397045522 38654705664 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 266 (mod 16384): B = 628256530 (mod 38654705664), clock 32, endpoint 6296762 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨628256530, 38654705664⟩, 32, [], 32⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 628256530 38654705664 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 354 (mod 16384): B = 835874578 (mod 38654705664), clock 32, endpoint 8377634 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨835874578, 38654705664⟩, 32, [], 32⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835874578 38654705664 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 362 (mod 16384): B = 854748946 (mod 38654705664), clock 32, endpoint 25700411 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨854748946, 38654705664⟩, 32, [], 32⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854748946 38654705664 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 401 (mod 16384): B = 946761490 (mod 38654705664), clock 32, endpoint 85401074 + 3486784401 z. -/
def route7 : Chain :=
  ⟨⟨946761490, 38654705664⟩, 32, [], 32⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946761490 38654705664 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 585 (mod 16384): B = 1380871954 (mod 38654705664), clock 32, endpoint 13839923 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨1380871954, 38654705664⟩, 32, [], 32⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380871954 38654705664 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 705 (mod 16384): B = 1663987474 (mod 38654705664), clock 32, endpoint 50032424 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨1663987474, 38654705664⟩, 32, [], 32⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1663987474 38654705664 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 911 (mod 16384): B = 2150002450 (mod 38654705664), clock 32, endpoint 2394290 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨2150002450, 38654705664⟩, 32, [], 32⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2150002450 38654705664 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1214 (mod 16384): B = 2864869138 (mod 38654705664), clock 32, endpoint 86140280 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨2864869138, 38654705664⟩, 32, [], 32⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2864869138 38654705664 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1287 (mod 16384): B = 3037097746 (mod 38654705664), clock 32, endpoint 30439604 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨3037097746, 38654705664⟩, 32, [], 32⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3037097746 38654705664 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1510 (mod 16384): B = 3563220754 (mod 38654705664), clock 32, endpoint 35712722 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨3563220754, 38654705664⟩, 32, [], 32⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3563220754 38654705664 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1532 (mod 16384): B = 3615125266 (mod 38654705664), clock 32, endpoint 326096462 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨3615125266, 38654705664⟩, 32, [], 32⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3615125266 38654705664 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1632 (mod 16384): B = 3851054866 (mod 38654705664), clock 32, endpoint 4288619 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨3851054866, 38654705664⟩, 32, [], 32⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851054866 38654705664 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1638 (mod 16384): B = 3865210642 (mod 38654705664), clock 32, endpoint 116218334 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨3865210642, 38654705664⟩, 32, [], 32⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3865210642 38654705664 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1755 (mod 16384): B = 4141248274 (mod 38654705664), clock 32, endpoint 41506058 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨4141248274, 38654705664⟩, 32, [], 32⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4141248274 38654705664 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1954 (mod 16384): B = 4610748178 (mod 38654705664), clock 32, endpoint 15403889 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨4610748178, 38654705664⟩, 32, [], 32⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4610748178 38654705664 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2006 (mod 16384): B = 4733431570 (mod 38654705664), clock 32, endpoint 15813758 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨4733431570, 38654705664⟩, 32, [], 32⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4733431570 38654705664 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2105 (mod 16384): B = 4967001874 (mod 38654705664), clock 32, endpoint 16594085 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨4967001874, 38654705664⟩, 32, [], 32⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4967001874 38654705664 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2126 (mod 16384): B = 5016547090 (mod 38654705664), clock 32, endpoint 50278826 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨5016547090, 38654705664⟩, 32, [], 32⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5016547090 38654705664 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2254 (mod 16384): B = 5318536978 (mod 38654705664), clock 32, endpoint 5922839 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨5318536978, 38654705664⟩, 32, [], 32⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5318536978 38654705664 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2536 (mod 16384): B = 5983858450 (mod 38654705664), clock 32, endpoint 59973797 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨5983858450, 38654705664⟩, 32, [], 32⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5983858450 38654705664 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2664 (mod 16384): B = 6285848338 (mod 38654705664), clock 32, endpoint 7000058 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨6285848338, 38654705664⟩, 32, [], 32⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6285848338 38654705664 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2721 (mod 16384): B = 6420328210 (mod 38654705664), clock 32, endpoint 64348355 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨6420328210, 38654705664⟩, 32, [], 32⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6420328210 38654705664 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2842 (mod 16384): B = 6705803026 (mod 38654705664), clock 32, endpoint 67209554 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨6705803026, 38654705664⟩, 32, [], 32⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6705803026 38654705664 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2887 (mod 16384): B = 6811971346 (mod 38654705664), clock 32, endpoint 22757879 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨6811971346, 38654705664⟩, 32, [], 32⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6811971346 38654705664 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3384 (mod 16384): B = 7984541458 (mod 38654705664), clock 32, endpoint 80025833 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨7984541458, 38654705664⟩, 32, [], 32⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7984541458 38654705664 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3716 (mod 16384): B = 8767827730 (mod 38654705664), clock 32, endpoint 2372662631 + 10460353203 z. -/
def route29 : Chain :=
  ⟨⟨8767827730, 38654705664⟩, 32, [], 32⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8767827730 38654705664 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3820 (mod 16384): B = 9013194514 (mod 38654705664), clock 32, endpoint 30111869 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨9013194514, 38654705664⟩, 32, [], 32⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9013194514 38654705664 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3872 (mod 16384): B = 9135877906 (mod 38654705664), clock 32, endpoint 30521738 + 129140163 z. -/
def route31 : Chain :=
  ⟨⟨9135877906, 38654705664⟩, 32, [], 32⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9135877906 38654705664 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3992 (mod 16384): B = 9418993426 (mod 38654705664), clock 32, endpoint 94402766 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨9418993426, 38654705664⟩, 32, [], 32⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9418993426 38654705664 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4086 (mod 16384): B = 9640767250 (mod 38654705664), clock 32, endpoint 96625514 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨9640767250, 38654705664⟩, 32, [], 32⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9640767250 38654705664 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4120 (mod 16384): B = 9720983314 (mod 38654705664), clock 32, endpoint 10825499 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨9720983314, 38654705664⟩, 32, [], 32⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9720983314 38654705664 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4318 (mod 16384): B = 10188123922 (mod 38654705664), clock 32, endpoint 11345717 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨10188123922, 38654705664⟩, 32, [], 32⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10188123922 38654705664 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4494 (mod 16384): B = 10603360018 (mod 38654705664), clock 32, endpoint 35424398 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨10603360018, 38654705664⟩, 32, [], 32⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10603360018 38654705664 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4554 (mod 16384): B = 10744917778 (mod 38654705664), clock 32, endpoint 107691968 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨10744917778, 38654705664⟩, 32, [], 32⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10744917778 38654705664 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4692 (mod 16384): B = 11070500626 (mod 38654705664), clock 32, endpoint 36985052 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨11070500626, 38654705664⟩, 32, [], 32⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11070500626 38654705664 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4865 (mod 16384): B = 11478658834 (mod 38654705664), clock 32, endpoint 115045958 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨11478658834, 38654705664⟩, 32, [], 32⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11478658834 38654705664 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5088 (mod 16384): B = 12004781842 (mod 38654705664), clock 32, endpoint 40106360 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨12004781842, 38654705664⟩, 32, [], 32⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12004781842 38654705664 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5370 (mod 16384): B = 12670103314 (mod 38654705664), clock 32, endpoint 380961974 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨12670103314, 38654705664⟩, 32, [], 32⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12670103314 38654705664 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5660 (mod 16384): B = 13354299154 (mod 38654705664), clock 32, endpoint 133844744 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨13354299154, 38654705664⟩, 32, [], 32⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13354299154 38654705664 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5686 (mod 16384): B = 13415640850 (mod 38654705664), clock 32, endpoint 44819849 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨13415640850, 38654705664⟩, 32, [], 32⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13415640850 38654705664 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5908 (mod 16384): B = 13939404562 (mod 38654705664), clock 32, endpoint 46569674 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨13939404562, 38654705664⟩, 32, [], 32⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13939404562 38654705664 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 6105 (mod 16384): B = 14404185874 (mod 38654705664), clock 32, endpoint 3897917984 + 10460353203 z. -/
def route45 : Chain :=
  ⟨⟨14404185874, 38654705664⟩, 32, [], 32⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14404185874 38654705664 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6171 (mod 16384): B = 14559899410 (mod 38654705664), clock 32, endpoint 437783960 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨14559899410, 38654705664⟩, 32, [], 32⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14559899410 38654705664 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 6183 (mod 16384): B = 14588210962 (mod 38654705664), clock 32, endpoint 146211743 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨14588210962, 38654705664⟩, 32, [], 32⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14588210962 38654705664 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 6209 (mod 16384): B = 14649552658 (mod 38654705664), clock 32, endpoint 48942182 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨14649552658, 38654705664⟩, 32, [], 32⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14649552658 38654705664 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 6263 (mod 16384): B = 14776954642 (mod 38654705664), clock 32, endpoint 148103444 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨14776954642, 38654705664⟩, 32, [], 32⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14776954642 38654705664 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 6360 (mod 16384): B = 15005806354 (mod 38654705664), clock 32, endpoint 50132378 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨15005806354, 38654705664⟩, 32, [], 32⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15005806354 38654705664 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 6487 (mod 16384): B = 15305436946 (mod 38654705664), clock 32, endpoint 51133403 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨15305436946, 38654705664⟩, 32, [], 32⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15305436946 38654705664 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 6718 (mod 16384): B = 15850434322 (mod 38654705664), clock 32, endpoint 52954166 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨15850434322, 38654705664⟩, 32, [], 32⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15850434322 38654705664 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 6812 (mod 16384): B = 16072208146 (mod 38654705664), clock 32, endpoint 483255740 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨16072208146, 38654705664⟩, 32, [], 32⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16072208146 38654705664 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6897 (mod 16384): B = 16272748306 (mod 38654705664), clock 32, endpoint 54365060 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨16272748306, 38654705664⟩, 32, [], 32⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16272748306 38654705664 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 7241 (mod 16384): B = 17084346130 (mod 38654705664), clock 32, endpoint 57076499 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨17084346130, 38654705664⟩, 32, [], 32⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17084346130 38654705664 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7335 (mod 16384): B = 17306119954 (mod 38654705664), clock 32, endpoint 520356737 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨17306119954, 38654705664⟩, 32, [], 32⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17306119954 38654705664 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7386 (mod 16384): B = 17426444050 (mod 38654705664), clock 32, endpoint 174658205 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨17426444050, 38654705664⟩, 32, [], 32⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17426444050 38654705664 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 7697 (mod 16384): B = 18160185106 (mod 38654705664), clock 32, endpoint 182012195 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨18160185106, 38654705664⟩, 32, [], 32⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18160185106 38654705664 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 7724 (mod 16384): B = 18223886098 (mod 38654705664), clock 32, endpoint 182650646 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨18223886098, 38654705664⟩, 32, [], 32⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18223886098 38654705664 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 7852 (mod 16384): B = 18525875986 (mod 38654705664), clock 32, endpoint 20630819 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨18525875986, 38654705664⟩, 32, [], 32⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18525875986 38654705664 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 8014 (mod 16384): B = 18908081938 (mod 38654705664), clock 32, endpoint 63169355 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨18908081938, 38654705664⟩, 32, [], 32⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18908081938 38654705664 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 8129 (mod 16384): B = 19179400978 (mod 38654705664), clock 32, endpoint 192227384 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨19179400978, 38654705664⟩, 32, [], 32⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19179400978 38654705664 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 8169 (mod 16384): B = 19273772818 (mod 38654705664), clock 32, endpoint 579519704 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨19273772818, 38654705664⟩, 32, [], 32⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19273772818 38654705664 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 8424 (mod 16384): B = 19875393298 (mod 38654705664), clock 32, endpoint 66401012 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨19875393298, 38654705664⟩, 32, [], 32⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19875393298 38654705664 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 8672 (mod 16384): B = 20460498706 (mod 38654705664), clock 32, endpoint 22785257 + 43046721 z. -/
def route65 : Chain :=
  ⟨⟨20460498706, 38654705664⟩, 32, [], 32⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20460498706 38654705664 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 8686 (mod 16384): B = 20493528850 (mod 38654705664), clock 32, endpoint 22822040 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨20493528850, 38654705664⟩, 32, [], 32⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20493528850 38654705664 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 8970 (mod 16384): B = 21163568914 (mod 38654705664), clock 32, endpoint 636341690 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨21163568914, 38654705664⟩, 32, [], 32⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21163568914 38654705664 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 8982 (mod 16384): B = 21191880466 (mod 38654705664), clock 32, endpoint 212397653 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨21191880466, 38654705664⟩, 32, [], 32⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21191880466 38654705664 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 9062 (mod 16384): B = 21380624146 (mod 38654705664), clock 32, endpoint 214289354 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨21380624146, 38654705664⟩, 32, [], 32⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21380624146 38654705664 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 9096 (mod 16384): B = 21460840210 (mod 38654705664), clock 32, endpoint 23899259 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨21460840210, 38654705664⟩, 32, [], 32⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21460840210 38654705664 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 9286 (mod 16384): B = 21909106450 (mod 38654705664), clock 32, endpoint 73195373 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨21909106450, 38654705664⟩, 32, [], 32⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21909106450 38654705664 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 9307 (mod 16384): B = 21958651666 (mod 38654705664), clock 32, endpoint 220082690 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨21958651666, 38654705664⟩, 32, [], 32⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21958651666 38654705664 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 9470 (mod 16384): B = 22343216914 (mod 38654705664), clock 32, endpoint 74645678 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨22343216914, 38654705664⟩, 32, [], 32⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22343216914 38654705664 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 9492 (mod 16384): B = 22395121426 (mod 38654705664), clock 32, endpoint 24939695 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨22395121426, 38654705664⟩, 32, [], 32⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22395121426 38654705664 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 9585 (mod 16384): B = 22614535954 (mod 38654705664), clock 32, endpoint 226656353 + 387420489 z. -/
def route75 : Chain :=
  ⟨⟨22614535954, 38654705664⟩, 32, [], 32⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22614535954 38654705664 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 9828 (mod 16384): B = 23187844882 (mod 38654705664), clock 32, endpoint 77467466 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨23187844882, 38654705664⟩, 32, [], 32⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23187844882 38654705664 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 9880 (mod 16384): B = 23310528274 (mod 38654705664), clock 32, endpoint 77877335 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨23310528274, 38654705664⟩, 32, [], 32⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23310528274 38654705664 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 9916 (mod 16384): B = 23395462930 (mod 38654705664), clock 32, endpoint 26053697 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨23395462930, 38654705664⟩, 32, [], 32⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23395462930 38654705664 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 10040 (mod 16384): B = 23688015634 (mod 38654705664), clock 32, endpoint 79138469 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨23688015634, 38654705664⟩, 32, [], 32⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23688015634 38654705664 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 10042 (mod 16384): B = 23692734226 (mod 38654705664), clock 32, endpoint 2137164284 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨23692734226, 38654705664⟩, 32, [], 32⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23692734226 38654705664 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 10092 (mod 16384): B = 23810699026 (mod 38654705664), clock 32, endpoint 79548338 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨23810699026, 38654705664⟩, 32, [], 32⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23810699026 38654705664 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 10130 (mod 16384): B = 23900352274 (mod 38654705664), clock 32, endpoint 239543570 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨23900352274, 38654705664⟩, 32, [], 32⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23900352274 38654705664 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 10134 (mod 16384): B = 23909789458 (mod 38654705664), clock 32, endpoint 718914467 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨23909789458, 38654705664⟩, 32, [], 32⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23909789458 38654705664 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 10530 (mod 16384): B = 24844070674 (mod 38654705664), clock 32, endpoint 83000693 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨24844070674, 38654705664⟩, 32, [], 32⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24844070674 38654705664 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 10874 (mod 16384): B = 25655668498 (mod 38654705664), clock 32, endpoint 85712132 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨25655668498, 38654705664⟩, 32, [], 32⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25655668498 38654705664 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 11063 (mod 16384): B = 26101575442 (mod 38654705664), clock 32, endpoint 261605540 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨26101575442, 38654705664⟩, 32, [], 32⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26101575442 38654705664 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 11425 (mod 16384): B = 26955640594 (mod 38654705664), clock 32, endpoint 810496469 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨26955640594, 38654705664⟩, 32, [], 32⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26955640594 38654705664 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 11463 (mod 16384): B = 27045293842 (mod 38654705664), clock 32, endpoint 90354683 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨27045293842, 38654705664⟩, 32, [], 32⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27045293842 38654705664 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 11674 (mod 16384): B = 27543105298 (mod 38654705664), clock 32, endpoint 276053411 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨27543105298, 38654705664⟩, 32, [], 32⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27543105298 38654705664 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 11682 (mod 16384): B = 27561979666 (mod 38654705664), clock 32, endpoint 276242582 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨27561979666, 38654705664⟩, 32, [], 32⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27561979666 38654705664 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 11972 (mod 16384): B = 28246175506 (mod 38654705664), clock 32, endpoint 94366667 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨28246175506, 38654705664⟩, 32, [], 32⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28246175506 38654705664 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 11985 (mod 16384): B = 28276846354 (mod 38654705664), clock 32, endpoint 283407401 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨28276846354, 38654705664⟩, 32, [], 32⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28276846354 38654705664 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 12106 (mod 16384): B = 28562321170 (mod 38654705664), clock 32, endpoint 286268600 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨28562321170, 38654705664⟩, 32, [], 32⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28562321170 38654705664 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 12217 (mod 16384): B = 28824203026 (mod 38654705664), clock 32, endpoint 96297779 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨28824203026, 38654705664⟩, 32, [], 32⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28824203026 38654705664 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 12316 (mod 16384): B = 29057773330 (mod 38654705664), clock 32, endpoint 97078106 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨29057773330, 38654705664⟩, 32, [], 32⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29057773330 38654705664 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 12318 (mod 16384): B = 29062491922 (mod 38654705664), clock 32, endpoint 2621534483 + 3486784401 z. -/
def route96 : Chain :=
  ⟨⟨29062491922, 38654705664⟩, 32, [], 32⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29062491922 38654705664 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 12417 (mod 16384): B = 29296062226 (mod 38654705664), clock 32, endpoint 293622590 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨29296062226, 38654705664⟩, 32, [], 32⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29296062226 38654705664 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 12552 (mod 16384): B = 29614567186 (mod 38654705664), clock 32, endpoint 98938280 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨29614567186, 38654705664⟩, 32, [], 32⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29614567186 38654705664 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 12615 (mod 16384): B = 29763202834 (mod 38654705664), clock 32, endpoint 298304552 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨29763202834, 38654705664⟩, 32, [], 32⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29763202834 38654705664 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 12625 (mod 16384): B = 29786795794 (mod 38654705664), clock 32, endpoint 895623041 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨29786795794, 38654705664⟩, 32, [], 32⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29786795794 38654705664 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 12794 (mod 16384): B = 30185516818 (mod 38654705664), clock 32, endpoint 302537234 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨30185516818, 38654705664⟩, 32, [], 32⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30185516818 38654705664 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 12839 (mod 16384): B = 30291685138 (mod 38654705664), clock 32, endpoint 101200439 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨30291685138, 38654705664⟩, 32, [], 32⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30291685138 38654705664 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 12841 (mod 16384): B = 30296403730 (mod 38654705664), clock 32, endpoint 2732837474 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨30296403730, 38654705664⟩, 32, [], 32⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30296403730 38654705664 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 13612 (mod 16384): B = 32115420946 (mod 38654705664), clock 32, endpoint 107293295 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨32115420946, 38654705664⟩, 32, [], 32⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32115420946 38654705664 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 13673 (mod 16384): B = 32259338002 (mod 38654705664), clock 32, endpoint 107774102 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨32259338002, 38654705664⟩, 32, [], 32⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32259338002 38654705664 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 13851 (mod 16384): B = 32679292690 (mod 38654705664), clock 32, endpoint 327531341 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨32679292690, 38654705664⟩, 32, [], 32⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32679292690 38654705664 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 13862 (mod 16384): B = 32705244946 (mod 38654705664), clock 32, endpoint 327791450 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨32705244946, 38654705664⟩, 32, [], 32⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32705244946 38654705664 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 13947 (mod 16384): B = 32905785106 (mod 38654705664), clock 32, endpoint 989404148 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨32905785106, 38654705664⟩, 32, [], 32⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32905785106 38654705664 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 14262 (mod 16384): B = 33648963346 (mod 38654705664), clock 32, endpoint 112416653 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨33648963346, 38654705664⟩, 32, [], 32⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33648963346 38654705664 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 14284 (mod 16384): B = 33700867858 (mod 38654705664), clock 32, endpoint 37530020 + 43046721 z. -/
def route110 : Chain :=
  ⟨⟨33700867858, 38654705664⟩, 32, [], 32⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33700867858 38654705664 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 14361 (mod 16384): B = 33882533650 (mod 38654705664), clock 32, endpoint 113196980 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨33882533650, 38654705664⟩, 32, [], 32⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33882533650 38654705664 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 14606 (mod 16384): B = 34460561170 (mod 38654705664), clock 32, endpoint 115128092 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨34460561170, 38654705664⟩, 32, [], 32⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34460561170 38654705664 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 15068 (mod 16384): B = 35550555922 (mod 38654705664), clock 32, endpoint 118769618 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨35550555922, 38654705664⟩, 32, [], 32⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35550555922 38654705664 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 15095 (mod 16384): B = 35614256914 (mod 38654705664), clock 32, endpoint 356947301 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨35614256914, 38654705664⟩, 32, [], 32⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35614256914 38654705664 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 15223 (mod 16384): B = 35916246802 (mod 38654705664), clock 32, endpoint 1079922071 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨35916246802, 38654705664⟩, 32, [], 32⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35916246802 38654705664 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 15414 (mod 16384): B = 36366872338 (mod 38654705664), clock 32, endpoint 364490462 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨36366872338, 38654705664⟩, 32, [], 32⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36366872338 38654705664 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 15591 (mod 16384): B = 36784467730 (mod 38654705664), clock 32, endpoint 122891951 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨36784467730, 38654705664⟩, 32, [], 32⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36784467730 38654705664 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 15593 (mod 16384): B = 36789186322 (mod 38654705664), clock 32, endpoint 368723144 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨36789186322, 38654705664⟩, 32, [], 32⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36789186322 38654705664 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 15638 (mod 16384): B = 36895354642 (mod 38654705664), clock 32, endpoint 123262409 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨36895354642, 38654705664⟩, 32, [], 32⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36895354642 38654705664 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 15817 (mod 16384): B = 37317668626 (mod 38654705664), clock 32, endpoint 124673303 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨37317668626, 38654705664⟩, 32, [], 32⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37317668626 38654705664 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 16090 (mod 16384): B = 37961756434 (mod 38654705664), clock 32, endpoint 1141426019 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨37961756434, 38654705664⟩, 32, [], 32⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37961756434 38654705664 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 16100 (mod 16384): B = 37985349394 (mod 38654705664), clock 32, endpoint 126903935 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨37985349394, 38654705664⟩, 32, [], 32⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37985349394 38654705664 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 16136 (mod 16384): B = 38070284050 (mod 38654705664), clock 32, endpoint 42395897 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨38070284050, 38654705664⟩, 32, [], 32⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38070284050 38654705664 :=
  path (face J) hinv route123 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow12Depth14
