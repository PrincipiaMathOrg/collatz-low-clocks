import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,8) depth 13: 40 merged classes

Row (2,8) is `B = 20242 + 147456 n` (mali's V J map n-70e7a5cbda).
Depth <= 12 merged classes were formalized separately
(UnifiedMergedRow8, UnifiedMergedRow8Deep, UnifiedMergedRow8Depth12,
including vadymshvydun's landed depth-2 class n = 0 mod 4, credited);
these are the minimal equal-clock merged classes at depth 13:
n = 187 mod 8192, n = 782 mod 8192, n = 853 mod 8192, n = 861 mod 8192, n = 887 mod 8192, n = 1066 mod 8192, n = 1242 mod 8192, n = 1541 mod 8192, n = 1799 mod 8192, n = 1991 mod 8192, n = 2234 mod 8192, n = 2251 mod 8192, n = 2439 mod 8192, n = 2679 mod 8192, n = 2757 mod 8192, n = 3246 mod 8192, n = 3250 mod 8192, n = 3822 mod 8192, n = 4058 mod 8192, n = 4251 mod 8192, n = 4669 mod 8192, n = 4739 mod 8192, n = 4861 mod 8192, n = 4874 mod 8192, n = 5066 mod 8192, n = 5166 mod 8192, n = 5347 mod 8192, n = 7066 mod 8192, n = 7102 mod 8192, n = 7139 mod 8192, n = 7307 mod 8192, n = 7351 mod 8192, n = 7358 mod 8192, n = 7397 mod 8192, n = 7589 mod 8192, n = 7677 mod 8192, n = 7794 mod 8192, n = 7882 mod 8192, n = 8037 mod 8192, n = 8190 mod 8192.
Arms `B` and `9B-1` meet at equal clock 27, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 40/8192 of row parameter,
pairwise disjoint, disjoint from depth <= 12 classes and from the
landed largest row-8 class `n = 0 (mod 4)` (none is a subclass).
No completeness claim vs mali splitting; ternary overlap not computed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow8Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 187 (mod 8192): B = 27594514 (mod 1207959552), clock 27, endpoint 2950067 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨27594514, 1207959552⟩, 27, [], 27⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27594514 1207959552 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 782 (mod 8192): B = 115330834 (mod 1207959552), clock 27, endpoint 12329759 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨115330834, 1207959552⟩, 27, [], 27⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115330834 1207959552 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 853 (mod 8192): B = 125800210 (mod 1207959552), clock 27, endpoint 1494335 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨125800210, 1207959552⟩, 27, [], 27⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125800210 1207959552 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 861 (mod 8192): B = 126979858 (mod 1207959552), clock 27, endpoint 1508348 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨126979858, 1207959552⟩, 27, [], 27⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126979858 1207959552 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 887 (mod 8192): B = 130813714 (mod 1207959552), clock 27, endpoint 13984994 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨130813714, 1207959552⟩, 27, [], 27⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130813714 1207959552 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1066 (mod 8192): B = 157208338 (mod 1207959552), clock 27, endpoint 1867421 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨157208338, 1207959552⟩, 27, [], 27⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157208338 1207959552 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1242 (mod 8192): B = 183160594 (mod 1207959552), clock 27, endpoint 2175698 + 14348907 z. -/
def route6 : Chain :=
  ⟨⟨183160594, 1207959552⟩, 27, [], 27⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183160594 1207959552 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1541 (mod 8192): B = 227249938 (mod 1207959552), clock 27, endpoint 8098256 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨227249938, 1207959552⟩, 27, [], 27⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227249938 1207959552 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1799 (mod 8192): B = 265293586 (mod 1207959552), clock 27, endpoint 28361927 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨265293586, 1207959552⟩, 27, [], 27⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265293586 1207959552 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1991 (mod 8192): B = 293605138 (mod 1207959552), clock 27, endpoint 3487628 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨293605138, 1207959552⟩, 27, [], 27⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293605138 1207959552 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2234 (mod 8192): B = 329436946 (mod 1207959552), clock 27, endpoint 11739782 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨329436946, 1207959552⟩, 27, [], 27⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329436946 1207959552 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2251 (mod 8192): B = 331943698 (mod 1207959552), clock 27, endpoint 35487335 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨331943698, 1207959552⟩, 27, [], 27⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331943698 1207959552 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2439 (mod 8192): B = 359665426 (mod 1207959552), clock 27, endpoint 12817001 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨359665426, 1207959552⟩, 27, [], 27⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359665426 1207959552 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2679 (mod 8192): B = 395054866 (mod 1207959552), clock 27, endpoint 14078135 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨395054866, 1207959552⟩, 27, [], 27⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395054866 1207959552 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2757 (mod 8192): B = 406556434 (mod 1207959552), clock 27, endpoint 14488004 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨406556434, 1207959552⟩, 27, [], 27⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406556434 1207959552 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3246 (mod 8192): B = 478662418 (mod 1207959552), clock 27, endpoint 17057567 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨478662418, 1207959552⟩, 27, [], 27⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478662418 1207959552 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3250 (mod 8192): B = 479252242 (mod 1207959552), clock 27, endpoint 5692862 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨479252242, 1207959552⟩, 27, [], 27⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479252242 1207959552 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3822 (mod 8192): B = 563597074 (mod 1207959552), clock 27, endpoint 2231588 + 4782969 z. -/
def route17 : Chain :=
  ⟨⟨563597074, 1207959552⟩, 27, [], 27⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563597074 1207959552 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4058 (mod 8192): B = 598396690 (mod 1207959552), clock 27, endpoint 21324404 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨598396690, 1207959552⟩, 27, [], 27⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598396690 1207959552 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4251 (mod 8192): B = 626855698 (mod 1207959552), clock 27, endpoint 5428271234 + 10460353203 z. -/
def route19 : Chain :=
  ⟨⟨626855698, 1207959552⟩, 27, [], 27⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626855698 1207959552 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4669 (mod 8192): B = 688492306 (mod 1207959552), clock 27, endpoint 73605125 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨688492306, 1207959552⟩, 27, [], 27⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688492306 1207959552 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4739 (mod 8192): B = 698814226 (mod 1207959552), clock 27, endpoint 74708615 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨698814226, 1207959552⟩, 27, [], 27⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698814226 1207959552 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4861 (mod 8192): B = 716803858 (mod 1207959552), clock 27, endpoint 8514650 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨716803858, 1207959552⟩, 27, [], 27⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716803858 1207959552 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4874 (mod 8192): B = 718720786 (mod 1207959552), clock 27, endpoint 76836782 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨718720786, 1207959552⟩, 27, [], 27⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718720786 1207959552 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5066 (mod 8192): B = 747032338 (mod 1207959552), clock 27, endpoint 8873723 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨747032338, 1207959552⟩, 27, [], 27⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747032338 1207959552 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5166 (mod 8192): B = 761777938 (mod 1207959552), clock 27, endpoint 9048881 + 14348907 z. -/
def route25 : Chain :=
  ⟨⟨761777938, 1207959552⟩, 27, [], 27⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761777938 1207959552 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5347 (mod 8192): B = 788467474 (mod 1207959552), clock 27, endpoint 84293237 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨788467474, 1207959552⟩, 27, [], 27⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788467474 1207959552 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7066 (mod 8192): B = 1041944338 (mod 1207959552), clock 27, endpoint 12376874 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨1041944338, 1207959552⟩, 27, [], 27⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041944338 1207959552 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7102 (mod 8192): B = 1047252754 (mod 1207959552), clock 27, endpoint 4146644 + 4782969 z. -/
def route28 : Chain :=
  ⟨⟨1047252754, 1207959552⟩, 27, [], 27⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047252754 1207959552 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7139 (mod 8192): B = 1052708626 (mod 1207959552), clock 27, endpoint 37514216 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨1052708626, 1207959552⟩, 27, [], 27⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052708626 1207959552 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7307 (mod 8192): B = 1077481234 (mod 1207959552), clock 27, endpoint 115191029 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨1077481234, 1207959552⟩, 27, [], 27⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1077481234 1207959552 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7351 (mod 8192): B = 1083969298 (mod 1207959552), clock 27, endpoint 38628218 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨1083969298, 1207959552⟩, 27, [], 27⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083969298 1207959552 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7358 (mod 8192): B = 1085001490 (mod 1207959552), clock 27, endpoint 12888335 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨1085001490, 1207959552⟩, 27, [], 27⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085001490 1207959552 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7397 (mod 8192): B = 1090752274 (mod 1207959552), clock 27, endpoint 116609807 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨1090752274, 1207959552⟩, 27, [], 27⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090752274 1207959552 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7589 (mod 8192): B = 1119063826 (mod 1207959552), clock 27, endpoint 13292948 + 14348907 z. -/
def route34 : Chain :=
  ⟨⟨1119063826, 1207959552⟩, 27, [], 27⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1119063826 1207959552 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7677 (mod 8192): B = 1132039954 (mod 1207959552), clock 27, endpoint 40341260 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨1132039954, 1207959552⟩, 27, [], 27⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1132039954 1207959552 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7794 (mod 8192): B = 1149292306 (mod 1207959552), clock 27, endpoint 13652021 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨1149292306, 1207959552⟩, 27, [], 27⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149292306 1207959552 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7882 (mod 8192): B = 1162268434 (mod 1207959552), clock 27, endpoint 41418479 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨1162268434, 1207959552⟩, 27, [], 27⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1162268434 1207959552 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8037 (mod 8192): B = 1185124114 (mod 1207959552), clock 27, endpoint 42232961 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨1185124114, 1207959552⟩, 27, [], 27⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185124114 1207959552 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8190 (mod 8192): B = 1207684882 (mod 1207959552), clock 27, endpoint 4781882 + 4782969 z. -/
def route39 : Chain :=
  ⟨⟨1207684882, 1207959552⟩, 27, [], 27⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207684882 1207959552 :=
  path (face J) hinv route39 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow8Depth13
