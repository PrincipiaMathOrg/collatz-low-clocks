import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,5) depth 15: 156 merged classes

Row (2,5) is `B = 11026 + 18432 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately
(UnifiedMergedRow5, UnifiedMergedRow5Deep, UnifiedMergedRow5Depth13,
UnifiedMergedRow5Depth14); these are the minimal equal-clock merged
classes at depth 15 except n = 17213, excluded as a subclass of
mali's largest paid row-5 class `n = 29 (mod 32)`:
n = 55, 222, 419, 572, 932, 1560, 1924, 2128, 2144, 2409, 2521, 2553, 2577, 2593, 3361, 3624, 3768, 3784, 3936, 4049, 4161, 4276, 4588, 4604, 4748, 4785, 5395, 5598, 5772, 5937, 6388, 6396, 6782, 6904, 7405, 7412, 7413, 7516, 7868, 8336, 8429, 9100, 9208, 9590, 9668, 10281, 10328, 10441, 10536, 10692, 10740, 10796, 10984, 11201, 11262, 11361, 11497, 11757, 11768, 12236, 12473, 12585, 12785, 13072, 13137, 13189, 13256, 13453, 13505, 13860, 14020, 14050, 14409, 14625, 14782, 15376, 15532, 15800, 15832, 16054, 16065, 16228, 16622, 16785, 17156, 17167, 17204, 17224, 17553, 17646, 17790, 17836, 18231, 18292, 18297, 18665, 19345, 19476, 19508, 20013, 20097, 20129, 20305, 20532, 20752, 20833, 20974, 20990, 21400, 21577, 21728, 22092, 22108, 22928, 23212, 23305, 23631, 23632, 23829, 23942, 24113, 24188, 24396, 24520, 24801, 25209, 25272, 25388, 25621, 26092, 27012, 27236, 27590, 27656, 27902, 28045, 28526, 28604, 28965, 29240, 29316, 29352, 29372, 29772, 29937, 29960, 30313, 30484, 31064, 31548, 31832, 31953, 32097, 32142, 32520, 32689 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 26, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 156/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class (none of the 156 is a largest subclass). Ternary
overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow5Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 55 (mod 32768): B = 1024786 (mod 603979776), clock 26, endpoint 24347 + 14348907 z. -/
def route0 : Chain :=
  ⟨⟨1024786, 603979776⟩, 26, [], 26⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024786 603979776 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 222 (mod 32768): B = 4102930 (mod 603979776), clock 26, endpoint 32492 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨4102930, 603979776⟩, 26, [], 26⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4102930 603979776 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 419 (mod 32768): B = 7734034 (mod 603979776), clock 26, endpoint 61247 + 4782969 z. -/
def route2 : Chain :=
  ⟨⟨7734034, 603979776⟩, 26, [], 26⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7734034 603979776 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 572 (mod 32768): B = 10554130 (mod 603979776), clock 26, endpoint 752213 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨10554130, 603979776⟩, 26, [], 26⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10554130 603979776 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 932 (mod 32768): B = 17189650 (mod 603979776), clock 26, endpoint 136127 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨17189650, 603979776⟩, 26, [], 26⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17189650 603979776 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1560 (mod 32768): B = 28764946 (mod 603979776), clock 26, endpoint 18451172 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨28764946, 603979776⟩, 26, [], 26⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28764946 603979776 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1924 (mod 32768): B = 35474194 (mod 603979776), clock 26, endpoint 842771 + 14348907 z. -/
def route6 : Chain :=
  ⟨⟨35474194, 603979776⟩, 26, [], 26⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35474194 603979776 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2128 (mod 32768): B = 39234322 (mod 603979776), clock 26, endpoint 2796302 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨39234322, 603979776⟩, 26, [], 26⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39234322 603979776 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2144 (mod 32768): B = 39529234 (mod 603979776), clock 26, endpoint 939107 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨39529234, 603979776⟩, 26, [], 26⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39529234 603979776 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2409 (mod 32768): B = 44413714 (mod 603979776), clock 26, endpoint 3165446 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨44413714, 603979776⟩, 26, [], 26⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44413714 603979776 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2521 (mod 32768): B = 46478098 (mod 603979776), clock 26, endpoint 3312578 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨46478098, 603979776⟩, 26, [], 26⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46478098 603979776 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2553 (mod 32768): B = 47067922 (mod 603979776), clock 26, endpoint 10063847 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨47067922, 603979776⟩, 26, [], 26⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47067922 603979776 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2577 (mod 32768): B = 47510290 (mod 603979776), clock 26, endpoint 30475298 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨47510290, 603979776⟩, 26, [], 26⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47510290 603979776 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2593 (mod 32768): B = 47805202 (mod 603979776), clock 26, endpoint 10221491 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨47805202, 603979776⟩, 26, [], 26⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47805202 603979776 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3361 (mod 32768): B = 61960978 (mod 603979776), clock 26, endpoint 1472024 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨61960978, 603979776⟩, 26, [], 26⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61960978 603979776 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3624 (mod 32768): B = 66808594 (mod 603979776), clock 26, endpoint 4761569 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨66808594, 603979776⟩, 26, [], 26⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66808594 603979776 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3768 (mod 32768): B = 69462802 (mod 603979776), clock 26, endpoint 4950740 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨69462802, 603979776⟩, 26, [], 26⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69462802 603979776 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3784 (mod 32768): B = 69757714 (mod 603979776), clock 26, endpoint 1657253 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨69757714, 603979776⟩, 26, [], 26⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69757714 603979776 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3936 (mod 32768): B = 72559378 (mod 603979776), clock 26, endpoint 5171438 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨72559378, 603979776⟩, 26, [], 26⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72559378 603979776 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4049 (mod 32768): B = 74642194 (mod 603979776), clock 26, endpoint 5319884 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨74642194, 603979776⟩, 26, [], 26⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74642194 603979776 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4161 (mod 32768): B = 76706578 (mod 603979776), clock 26, endpoint 5467016 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨76706578, 603979776⟩, 26, [], 26⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76706578 603979776 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4276 (mod 32768): B = 78826258 (mod 603979776), clock 26, endpoint 624233 + 4782969 z. -/
def route21 : Chain :=
  ⟨⟨78826258, 603979776⟩, 26, [], 26⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78826258 603979776 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4588 (mod 32768): B = 84577042 (mod 603979776), clock 26, endpoint 6027959 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨84577042, 603979776⟩, 26, [], 26⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84577042 603979776 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4604 (mod 32768): B = 84871954 (mod 603979776), clock 26, endpoint 2016326 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨84871954, 603979776⟩, 26, [], 26⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84871954 603979776 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4748 (mod 32768): B = 87526162 (mod 603979776), clock 26, endpoint 693128 + 4782969 z. -/
def route24 : Chain :=
  ⟨⟨87526162, 603979776⟩, 26, [], 26⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87526162 603979776 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4785 (mod 32768): B = 88208146 (mod 603979776), clock 26, endpoint 6286754 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨88208146, 603979776⟩, 26, [], 26⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88208146 603979776 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5395 (mod 32768): B = 99451666 (mod 603979776), clock 26, endpoint 2362700 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨99451666, 603979776⟩, 26, [], 26⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99451666 603979776 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5598 (mod 32768): B = 103193362 (mod 603979776), clock 26, endpoint 2451593 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨103193362, 603979776⟩, 26, [], 26⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103193362 603979776 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5772 (mod 32768): B = 106400530 (mod 603979776), clock 26, endpoint 2527787 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨106400530, 603979776⟩, 26, [], 26⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106400530 603979776 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5937 (mod 32768): B = 109441810 (mod 603979776), clock 26, endpoint 2600039 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨109441810, 603979776⟩, 26, [], 26⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109441810 603979776 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6388 (mod 32768): B = 117754642 (mod 603979776), clock 26, endpoint 932510 + 4782969 z. -/
def route30 : Chain :=
  ⟨⟨117754642, 603979776⟩, 26, [], 26⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117754642 603979776 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6396 (mod 32768): B = 117902098 (mod 603979776), clock 26, endpoint 8403095 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨117902098, 603979776⟩, 26, [], 26⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117902098 603979776 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6782 (mod 32768): B = 125016850 (mod 603979776), clock 26, endpoint 990020 + 4782969 z. -/
def route32 : Chain :=
  ⟨⟨125016850, 603979776⟩, 26, [], 26⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125016850 603979776 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 6904 (mod 32768): B = 127265554 (mod 603979776), clock 26, endpoint 9070445 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨127265554, 603979776⟩, 26, [], 26⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127265554 603979776 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7405 (mod 32768): B = 136499986 (mod 603979776), clock 26, endpoint 1080956 + 4782969 z. -/
def route34 : Chain :=
  ⟨⟨136499986, 603979776⟩, 26, [], 26⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136499986 603979776 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7412 (mod 32768): B = 136629010 (mod 603979776), clock 26, endpoint 3245933 + 14348907 z. -/
def route35 : Chain :=
  ⟨⟨136629010, 603979776⟩, 26, [], 26⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136629010 603979776 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7413 (mod 32768): B = 136647442 (mod 603979776), clock 26, endpoint 9739109 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨136647442, 603979776⟩, 26, [], 26⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136647442 603979776 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7516 (mod 32768): B = 138545938 (mod 603979776), clock 26, endpoint 3291473 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨138545938, 603979776⟩, 26, [], 26⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138545938 603979776 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7868 (mod 32768): B = 145034002 (mod 603979776), clock 26, endpoint 10336835 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨145034002, 603979776⟩, 26, [], 26⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145034002 603979776 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8336 (mod 32768): B = 153660178 (mod 603979776), clock 26, endpoint 3650546 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨153660178, 603979776⟩, 26, [], 26⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153660178 603979776 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8429 (mod 32768): B = 155374354 (mod 603979776), clock 26, endpoint 3691271 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨155374354, 603979776⟩, 26, [], 26⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155374354 603979776 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9100 (mod 32768): B = 167742226 (mod 603979776), clock 26, endpoint 1328366 + 4782969 z. -/
def route41 : Chain :=
  ⟨⟨167742226, 603979776⟩, 26, [], 26⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167742226 603979776 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 9208 (mod 32768): B = 169732882 (mod 603979776), clock 26, endpoint 36291503 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨169732882, 603979776⟩, 26, [], 26⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169732882 603979776 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9590 (mod 32768): B = 176773906 (mod 603979776), clock 26, endpoint 1399889 + 4782969 z. -/
def route43 : Chain :=
  ⟨⟨176773906, 603979776⟩, 26, [], 26⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176773906 603979776 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9668 (mod 32768): B = 178211602 (mod 603979776), clock 26, endpoint 1411274 + 4782969 z. -/
def route44 : Chain :=
  ⟨⟨178211602, 603979776⟩, 26, [], 26⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178211602 603979776 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 10281 (mod 32768): B = 189510418 (mod 603979776), clock 26, endpoint 40520243 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨189510418, 603979776⟩, 26, [], 26⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189510418 603979776 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 10328 (mod 32768): B = 190376722 (mod 603979776), clock 26, endpoint 13568492 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨190376722, 603979776⟩, 26, [], 26⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190376722 603979776 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 10441 (mod 32768): B = 192459538 (mod 603979776), clock 26, endpoint 41150810 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨192459538, 603979776⟩, 26, [], 26⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192459538 603979776 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 10536 (mod 32768): B = 194210578 (mod 603979776), clock 26, endpoint 41525210 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨194210578, 603979776⟩, 26, [], 26⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194210578 603979776 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 10692 (mod 32768): B = 197085970 (mod 603979776), clock 26, endpoint 4682225 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨197085970, 603979776⟩, 26, [], 26⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197085970 603979776 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 10740 (mod 32768): B = 197970706 (mod 603979776), clock 26, endpoint 1567748 + 4782969 z. -/
def route50 : Chain :=
  ⟨⟨197970706, 603979776⟩, 26, [], 26⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197970706 603979776 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 10796 (mod 32768): B = 199002898 (mod 603979776), clock 26, endpoint 4727765 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨199002898, 603979776⟩, 26, [], 26⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199002898 603979776 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 10984 (mod 32768): B = 202468114 (mod 603979776), clock 26, endpoint 14430266 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨202468114, 603979776⟩, 26, [], 26⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202468114 603979776 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 11201 (mod 32768): B = 206467858 (mod 603979776), clock 26, endpoint 14715335 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨206467858, 603979776⟩, 26, [], 26⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206467858 603979776 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 11262 (mod 32768): B = 207592210 (mod 603979776), clock 26, endpoint 1643942 + 4782969 z. -/
def route54 : Chain :=
  ⟨⟨207592210, 603979776⟩, 26, [], 26⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207592210 603979776 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 11361 (mod 32768): B = 209416978 (mod 603979776), clock 26, endpoint 4975175 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨209416978, 603979776⟩, 26, [], 26⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209416978 603979776 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 11497 (mod 32768): B = 211923730 (mod 603979776), clock 26, endpoint 45312554 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨211923730, 603979776⟩, 26, [], 26⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211923730 603979776 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 11757 (mod 32768): B = 216716050 (mod 603979776), clock 26, endpoint 1716194 + 4782969 z. -/
def route57 : Chain :=
  ⟨⟨216716050, 603979776⟩, 26, [], 26⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216716050 603979776 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 11768 (mod 32768): B = 216918802 (mod 603979776), clock 26, endpoint 15460193 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨216918802, 603979776⟩, 26, [], 26⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216918802 603979776 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 12236 (mod 32768): B = 225544978 (mod 603979776), clock 26, endpoint 48224990 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨225544978, 603979776⟩, 26, [], 26⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225544978 603979776 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 12473 (mod 32768): B = 229913362 (mod 603979776), clock 26, endpoint 16386338 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨229913362, 603979776⟩, 26, [], 26⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229913362 603979776 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 12585 (mod 32768): B = 231977746 (mod 603979776), clock 26, endpoint 148801232 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨231977746, 603979776⟩, 26, [], 26⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231977746 603979776 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 12785 (mod 32768): B = 235664146 (mod 603979776), clock 26, endpoint 16796207 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨235664146, 603979776⟩, 26, [], 26⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235664146 603979776 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 13072 (mod 32768): B = 240954130 (mod 603979776), clock 26, endpoint 17173235 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨240954130, 603979776⟩, 26, [], 26⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240954130 603979776 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 13137 (mod 32768): B = 242152210 (mod 603979776), clock 26, endpoint 51775868 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨242152210, 603979776⟩, 26, [], 26⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242152210 603979776 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 13189 (mod 32768): B = 243110674 (mod 603979776), clock 26, endpoint 17326934 + 43046721 z. -/
def route65 : Chain :=
  ⟨⟨243110674, 603979776⟩, 26, [], 26⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243110674 603979776 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 13256 (mod 32768): B = 244345618 (mod 603979776), clock 26, endpoint 5804984 + 14348907 z. -/
def route66 : Chain :=
  ⟨⟨244345618, 603979776⟩, 26, [], 26⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244345618 603979776 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 13453 (mod 32768): B = 247976722 (mod 603979776), clock 26, endpoint 5891249 + 14348907 z. -/
def route67 : Chain :=
  ⟨⟨247976722, 603979776⟩, 26, [], 26⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247976722 603979776 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 13505 (mod 32768): B = 248935186 (mod 603979776), clock 26, endpoint 53226173 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨248935186, 603979776⟩, 26, [], 26⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248935186 603979776 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 13860 (mod 32768): B = 255478546 (mod 603979776), clock 26, endpoint 163875737 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨255478546, 603979776⟩, 26, [], 26⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255478546 603979776 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 14020 (mod 32768): B = 258427666 (mod 603979776), clock 26, endpoint 2046512 + 4782969 z. -/
def route70 : Chain :=
  ⟨⟨258427666, 603979776⟩, 26, [], 26⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258427666 603979776 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 14050 (mod 32768): B = 258980626 (mod 603979776), clock 26, endpoint 6152672 + 14348907 z. -/
def route71 : Chain :=
  ⟨⟨258980626, 603979776⟩, 26, [], 26⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258980626 603979776 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 14409 (mod 32768): B = 265597714 (mod 603979776), clock 26, endpoint 56788877 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨265597714, 603979776⟩, 26, [], 26⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265597714 603979776 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 14625 (mod 32768): B = 269579026 (mod 603979776), clock 26, endpoint 19213382 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨269579026, 603979776⟩, 26, [], 26⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269579026 603979776 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 14782 (mod 32768): B = 272472850 (mod 603979776), clock 26, endpoint 719246 + 1594323 z. -/
def route74 : Chain :=
  ⟨⟨272472850, 603979776⟩, 26, [], 26⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272472850 603979776 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 15376 (mod 32768): B = 283421458 (mod 603979776), clock 26, endpoint 2244440 + 4782969 z. -/
def route75 : Chain :=
  ⟨⟨283421458, 603979776⟩, 26, [], 26⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283421458 603979776 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 15532 (mod 32768): B = 286296850 (mod 603979776), clock 26, endpoint 20404892 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨286296850, 603979776⟩, 26, [], 26⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286296850 603979776 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 15800 (mod 32768): B = 291236626 (mod 603979776), clock 26, endpoint 6918986 + 14348907 z. -/
def route77 : Chain :=
  ⟨⟨291236626, 603979776⟩, 26, [], 26⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291236626 603979776 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 15832 (mod 32768): B = 291826450 (mod 603979776), clock 26, endpoint 6932999 + 14348907 z. -/
def route78 : Chain :=
  ⟨⟨291826450, 603979776⟩, 26, [], 26⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291826450 603979776 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 16054 (mod 32768): B = 295918354 (mod 603979776), clock 26, endpoint 2343404 + 4782969 z. -/
def route79 : Chain :=
  ⟨⟨295918354, 603979776⟩, 26, [], 26⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295918354 603979776 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 16065 (mod 32768): B = 296121106 (mod 603979776), clock 26, endpoint 21105083 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨296121106, 603979776⟩, 26, [], 26⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296121106 603979776 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 16228 (mod 32768): B = 299125522 (mod 603979776), clock 26, endpoint 2368802 + 4782969 z. -/
def route81 : Chain :=
  ⟨⟨299125522, 603979776⟩, 26, [], 26⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299125522 603979776 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 16622 (mod 32768): B = 306387730 (mod 603979776), clock 26, endpoint 2426312 + 4782969 z. -/
def route82 : Chain :=
  ⟨⟨306387730, 603979776⟩, 26, [], 26⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306387730 603979776 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 16785 (mod 32768): B = 309392146 (mod 603979776), clock 26, endpoint 66152801 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨309392146, 603979776⟩, 26, [], 26⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309392146 603979776 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 17156 (mod 32768): B = 316230418 (mod 603979776), clock 26, endpoint 67614932 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨316230418, 603979776⟩, 26, [], 26⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316230418 603979776 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 17167 (mod 32768): B = 316433170 (mod 603979776), clock 26, endpoint 2505863 + 4782969 z. -/
def route85 : Chain :=
  ⟨⟨316433170, 603979776⟩, 26, [], 26⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316433170 603979776 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 17204 (mod 32768): B = 317115154 (mod 603979776), clock 26, endpoint 22601369 + 43046721 z. -/
def route86 : Chain :=
  ⟨⟨317115154, 603979776⟩, 26, [], 26⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317115154 603979776 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 17224 (mod 32768): B = 317483794 (mod 603979776), clock 26, endpoint 22627640 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨317483794, 603979776⟩, 26, [], 26⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317483794 603979776 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 17553 (mod 32768): B = 323547922 (mod 603979776), clock 26, endpoint 7686614 + 14348907 z. -/
def route88 : Chain :=
  ⟨⟨323547922, 603979776⟩, 26, [], 26⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323547922 603979776 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 17646 (mod 32768): B = 325262098 (mod 603979776), clock 26, endpoint 7727339 + 14348907 z. -/
def route89 : Chain :=
  ⟨⟨325262098, 603979776⟩, 26, [], 26⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325262098 603979776 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 17790 (mod 32768): B = 327916306 (mod 603979776), clock 26, endpoint 2596799 + 4782969 z. -/
def route90 : Chain :=
  ⟨⟨327916306, 603979776⟩, 26, [], 26⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327916306 603979776 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 17836 (mod 32768): B = 328764178 (mod 603979776), clock 26, endpoint 2603513 + 4782969 z. -/
def route91 : Chain :=
  ⟨⟨328764178, 603979776⟩, 26, [], 26⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328764178 603979776 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 18231 (mod 32768): B = 336044818 (mod 603979776), clock 26, endpoint 7983506 + 14348907 z. -/
def route92 : Chain :=
  ⟨⟨336044818, 603979776⟩, 26, [], 26⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336044818 603979776 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 18292 (mod 32768): B = 337169170 (mod 603979776), clock 26, endpoint 8010218 + 14348907 z. -/
def route93 : Chain :=
  ⟨⟨337169170, 603979776⟩, 26, [], 26⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337169170 603979776 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 18297 (mod 32768): B = 337261330 (mod 603979776), clock 26, endpoint 24037220 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨337261330, 603979776⟩, 26, [], 26⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337261330 603979776 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 18665 (mod 32768): B = 344044306 (mod 603979776), clock 26, endpoint 24520655 + 43046721 z. -/
def route95 : Chain :=
  ⟨⟨344044306, 603979776⟩, 26, [], 26⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344044306 603979776 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 19345 (mod 32768): B = 356578066 (mod 603979776), clock 26, endpoint 25413959 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨356578066, 603979776⟩, 26, [], 26⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356578066 603979776 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 19476 (mod 32768): B = 358992658 (mod 603979776), clock 26, endpoint 2842895 + 4782969 z. -/
def route97 : Chain :=
  ⟨⟨358992658, 603979776⟩, 26, [], 26⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358992658 603979776 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 19508 (mod 32768): B = 359582482 (mod 603979776), clock 26, endpoint 2847566 + 4782969 z. -/
def route98 : Chain :=
  ⟨⟨359582482, 603979776⟩, 26, [], 26⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359582482 603979776 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 20013 (mod 32768): B = 368890642 (mod 603979776), clock 26, endpoint 8763833 + 14348907 z. -/
def route99 : Chain :=
  ⟨⟨368890642, 603979776⟩, 26, [], 26⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368890642 603979776 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 20097 (mod 32768): B = 370438930 (mod 603979776), clock 26, endpoint 8800616 + 14348907 z. -/
def route100 : Chain :=
  ⟨⟨370438930, 603979776⟩, 26, [], 26⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370438930 603979776 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 20129 (mod 32768): B = 371028754 (mod 603979776), clock 26, endpoint 8814629 + 14348907 z. -/
def route101 : Chain :=
  ⟨⟨371028754, 603979776⟩, 26, [], 26⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371028754 603979776 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 20305 (mod 32768): B = 374272786 (mod 603979776), clock 26, endpoint 26675093 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨374272786, 603979776⟩, 26, [], 26⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374272786 603979776 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 20532 (mod 32768): B = 378456850 (mod 603979776), clock 26, endpoint 8991101 + 14348907 z. -/
def route103 : Chain :=
  ⟨⟨378456850, 603979776⟩, 26, [], 26⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378456850 603979776 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 20752 (mod 32768): B = 382511890 (mod 603979776), clock 26, endpoint 9087437 + 14348907 z. -/
def route104 : Chain :=
  ⟨⟨382511890, 603979776⟩, 26, [], 26⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382511890 603979776 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 20833 (mod 32768): B = 384004882 (mod 603979776), clock 26, endpoint 9122906 + 14348907 z. -/
def route105 : Chain :=
  ⟨⟨384004882, 603979776⟩, 26, [], 26⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384004882 603979776 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 20974 (mod 32768): B = 386603794 (mod 603979776), clock 26, endpoint 3061550 + 4782969 z. -/
def route106 : Chain :=
  ⟨⟨386603794, 603979776⟩, 26, [], 26⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386603794 603979776 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 20990 (mod 32768): B = 386898706 (mod 603979776), clock 26, endpoint 9191657 + 14348907 z. -/
def route107 : Chain :=
  ⟨⟨386898706, 603979776⟩, 26, [], 26⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386898706 603979776 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 21400 (mod 32768): B = 394455826 (mod 603979776), clock 26, endpoint 3123731 + 4782969 z. -/
def route108 : Chain :=
  ⟨⟨394455826, 603979776⟩, 26, [], 26⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394455826 603979776 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 21577 (mod 32768): B = 397718290 (mod 603979776), clock 26, endpoint 28346096 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨397718290, 603979776⟩, 26, [], 26⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397718290 603979776 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 21728 (mod 32768): B = 400501522 (mod 603979776), clock 26, endpoint 28544462 + 43046721 z. -/
def route110 : Chain :=
  ⟨⟨400501522, 603979776⟩, 26, [], 26⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400501522 603979776 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 22092 (mod 32768): B = 407210770 (mod 603979776), clock 26, endpoint 29022644 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨407210770, 603979776⟩, 26, [], 26⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407210770 603979776 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 22108 (mod 32768): B = 407505682 (mod 603979776), clock 26, endpoint 9681221 + 14348907 z. -/
def route112 : Chain :=
  ⟨⟨407505682, 603979776⟩, 26, [], 26⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407505682 603979776 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 22928 (mod 32768): B = 422619922 (mod 603979776), clock 26, endpoint 10040294 + 14348907 z. -/
def route113 : Chain :=
  ⟨⟨422619922, 603979776⟩, 26, [], 26⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422619922 603979776 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 23212 (mod 32768): B = 427854610 (mod 603979776), clock 26, endpoint 10164656 + 14348907 z. -/
def route114 : Chain :=
  ⟨⟨427854610, 603979776⟩, 26, [], 26⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427854610 603979776 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 23305 (mod 32768): B = 429568786 (mod 603979776), clock 26, endpoint 91848413 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨429568786, 603979776⟩, 26, [], 26⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429568786 603979776 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 23631 (mod 32768): B = 435577618 (mod 603979776), clock 26, endpoint 3449378 + 4782969 z. -/
def route116 : Chain :=
  ⟨⟨435577618, 603979776⟩, 26, [], 26⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435577618 603979776 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 23632 (mod 32768): B = 435596050 (mod 603979776), clock 26, endpoint 10348571 + 14348907 z. -/
def route117 : Chain :=
  ⟨⟨435596050, 603979776⟩, 26, [], 26⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435596050 603979776 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 23829 (mod 32768): B = 439227154 (mod 603979776), clock 26, endpoint 10434836 + 14348907 z. -/
def route118 : Chain :=
  ⟨⟨439227154, 603979776⟩, 26, [], 26⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439227154 603979776 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 23942 (mod 32768): B = 441309970 (mod 603979776), clock 26, endpoint 10484318 + 14348907 z. -/
def route119 : Chain :=
  ⟨⟨441309970, 603979776⟩, 26, [], 26⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441309970 603979776 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 24113 (mod 32768): B = 444461842 (mod 603979776), clock 26, endpoint 10559198 + 14348907 z. -/
def route120 : Chain :=
  ⟨⟨444461842, 603979776⟩, 26, [], 26⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444461842 603979776 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 24188 (mod 32768): B = 445844242 (mod 603979776), clock 26, endpoint 31776119 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨445844242, 603979776⟩, 26, [], 26⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445844242 603979776 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 24396 (mod 32768): B = 449678098 (mod 603979776), clock 26, endpoint 3561041 + 4782969 z. -/
def route122 : Chain :=
  ⟨⟨449678098, 603979776⟩, 26, [], 26⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449678098 603979776 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 24520 (mod 32768): B = 451963666 (mod 603979776), clock 26, endpoint 32212262 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨451963666, 603979776⟩, 26, [], 26⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451963666 603979776 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 24801 (mod 32768): B = 457143058 (mod 603979776), clock 26, endpoint 32581406 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨457143058, 603979776⟩, 26, [], 26⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457143058 603979776 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 25209 (mod 32768): B = 464663314 (mod 603979776), clock 26, endpoint 99352163 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨464663314, 603979776⟩, 26, [], 26⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464663314 603979776 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 25272 (mod 32768): B = 465824530 (mod 603979776), clock 26, endpoint 11066717 + 14348907 z. -/
def route126 : Chain :=
  ⟨⟨465824530, 603979776⟩, 26, [], 26⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465824530 603979776 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 25388 (mod 32768): B = 467962642 (mod 603979776), clock 26, endpoint 11117513 + 14348907 z. -/
def route127 : Chain :=
  ⟨⟨467962642, 603979776⟩, 26, [], 26⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467962642 603979776 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 25621 (mod 32768): B = 472257298 (mod 603979776), clock 26, endpoint 33658625 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨472257298, 603979776⟩, 26, [], 26⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472257298 603979776 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 26092 (mod 32768): B = 480938770 (mod 603979776), clock 26, endpoint 11425790 + 14348907 z. -/
def route129 : Chain :=
  ⟨⟨480938770, 603979776⟩, 26, [], 26⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480938770 603979776 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 27012 (mod 32768): B = 497896210 (mod 603979776), clock 26, endpoint 35485958 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨497896210, 603979776⟩, 26, [], 26⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497896210 603979776 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 27236 (mod 32768): B = 502024978 (mod 603979776), clock 26, endpoint 3975581 + 4782969 z. -/
def route131 : Chain :=
  ⟨⟨502024978, 603979776⟩, 26, [], 26⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502024978 603979776 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 27590 (mod 32768): B = 508549906 (mod 603979776), clock 26, endpoint 12081755 + 14348907 z. -/
def route132 : Chain :=
  ⟨⟨508549906, 603979776⟩, 26, [], 26⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508549906 603979776 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 27656 (mod 32768): B = 509766418 (mod 603979776), clock 26, endpoint 36331967 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨509766418, 603979776⟩, 26, [], 26⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509766418 603979776 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 27902 (mod 32768): B = 514300690 (mod 603979776), clock 26, endpoint 1357598 + 1594323 z. -/
def route134 : Chain :=
  ⟨⟨514300690, 603979776⟩, 26, [], 26⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514300690 603979776 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 28045 (mod 32768): B = 516936466 (mod 603979776), clock 26, endpoint 12280997 + 14348907 z. -/
def route135 : Chain :=
  ⟨⟨516936466, 603979776⟩, 26, [], 26⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516936466 603979776 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 28526 (mod 32768): B = 525802258 (mod 603979776), clock 26, endpoint 12491624 + 14348907 z. -/
def route136 : Chain :=
  ⟨⟨525802258, 603979776⟩, 26, [], 26⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525802258 603979776 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 28604 (mod 32768): B = 527239954 (mod 603979776), clock 26, endpoint 112732013 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨527239954, 603979776⟩, 26, [], 26⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527239954 603979776 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 28965 (mod 32768): B = 533893906 (mod 603979776), clock 26, endpoint 38051576 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨533893906, 603979776⟩, 26, [], 26⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533893906 603979776 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 29240 (mod 32768): B = 538962706 (mod 603979776), clock 26, endpoint 38412839 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨538962706, 603979776⟩, 26, [], 26⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538962706 603979776 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 29316 (mod 32768): B = 540363538 (mod 603979776), clock 26, endpoint 4279187 + 4782969 z. -/
def route140 : Chain :=
  ⟨⟨540363538, 603979776⟩, 26, [], 26⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540363538 603979776 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 29352 (mod 32768): B = 541027090 (mod 603979776), clock 26, endpoint 38559971 + 43046721 z. -/
def route141 : Chain :=
  ⟨⟨541027090, 603979776⟩, 26, [], 26⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541027090 603979776 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 29372 (mod 32768): B = 541395730 (mod 603979776), clock 26, endpoint 12862082 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨541395730, 603979776⟩, 26, [], 26⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541395730 603979776 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 29772 (mod 32768): B = 548768530 (mod 603979776), clock 26, endpoint 13037240 + 14348907 z. -/
def route143 : Chain :=
  ⟨⟨548768530, 603979776⟩, 26, [], 26⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548768530 603979776 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 29937 (mod 32768): B = 551809810 (mod 603979776), clock 26, endpoint 13109492 + 14348907 z. -/
def route144 : Chain :=
  ⟨⟨551809810, 603979776⟩, 26, [], 26⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551809810 603979776 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 29960 (mod 32768): B = 552233746 (mod 603979776), clock 26, endpoint 118076069 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨552233746, 603979776⟩, 26, [], 26⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552233746 603979776 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 30313 (mod 32768): B = 558740242 (mod 603979776), clock 26, endpoint 39822419 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨558740242, 603979776⟩, 26, [], 26⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558740242 603979776 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 30484 (mod 32768): B = 561892114 (mod 603979776), clock 26, endpoint 4449674 + 4782969 z. -/
def route147 : Chain :=
  ⟨⟨561892114, 603979776⟩, 26, [], 26⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561892114 603979776 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 31064 (mod 32768): B = 572582674 (mod 603979776), clock 26, endpoint 122426984 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨572582674, 603979776⟩, 26, [], 26⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572582674 603979776 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 31548 (mod 32768): B = 581503762 (mod 603979776), clock 26, endpoint 13814939 + 14348907 z. -/
def route149 : Chain :=
  ⟨⟨581503762, 603979776⟩, 26, [], 26⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581503762 603979776 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 31832 (mod 32768): B = 586738450 (mod 603979776), clock 26, endpoint 13939301 + 14348907 z. -/
def route150 : Chain :=
  ⟨⟨586738450, 603979776⟩, 26, [], 26⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586738450 603979776 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 31953 (mod 32768): B = 588968722 (mod 603979776), clock 26, endpoint 41976857 + 43046721 z. -/
def route151 : Chain :=
  ⟨⟨588968722, 603979776⟩, 26, [], 26⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588968722 603979776 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 32097 (mod 32768): B = 591622930 (mod 603979776), clock 26, endpoint 42166028 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨591622930, 603979776⟩, 26, [], 26⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591622930 603979776 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 32142 (mod 32768): B = 592452370 (mod 603979776), clock 26, endpoint 14075048 + 14348907 z. -/
def route153 : Chain :=
  ⟨⟨592452370, 603979776⟩, 26, [], 26⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592452370 603979776 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 32520 (mod 32768): B = 599419666 (mod 603979776), clock 26, endpoint 42721715 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨599419666, 603979776⟩, 26, [], 26⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599419666 603979776 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 32689 (mod 32768): B = 602534674 (mod 603979776), clock 26, endpoint 42943727 + 43046721 z. -/
def route155 : Chain :=
  ⟨⟨602534674, 603979776⟩, 26, [], 26⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602534674 603979776 :=
  path (face J) hinv route155 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow5Depth15
