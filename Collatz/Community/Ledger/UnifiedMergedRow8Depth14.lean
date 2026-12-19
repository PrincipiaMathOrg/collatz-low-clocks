import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,8) depth 14: seventy-one merged classes

Row (2,8) is `B = 20242 + 147456 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately
(UnifiedMergedRow8, UnifiedMergedRow8Deep, UnifiedMergedRow8Depth12,
UnifiedMergedRow8Depth13, including vadymshvydun's landed depth-2
class n = 0 mod 4, credited); these are the minimal equal-clock
merged classes at depth 14:
n = 197 mod 16384, n = 462 mod 16384, n = 958 mod 16384, n = 995 mod 16384, n = 1155 mod 16384, n = 1202 mod 16384, n = 1207 mod 16384, n = 1533 mod 16384, n = 1578 mod 16384, n = 1917 mod 16384, n = 2046 mod 16384, n = 2203 mod 16384, n = 2586 mod 16384, n = 2813 mod 16384, n = 2826 mod 16384, n = 3910 mod 16384, n = 4487 mod 16384, n = 4565 mod 16384, n = 4727 mod 16384, n = 4829 mod 16384, n = 4955 mod 16384, n = 5018 mod 16384, n = 5294 mod 16384, n = 5399 mod 16384, n = 5541 mod 16384, n = 5678 mod 16384, n = 6331 mod 16384, n = 6926 mod 16384, n = 6997 mod 16384, n = 7006 mod 16384, n = 7210 mod 16384, n = 7218 mod 16384, n = 7943 mod 16384, n = 8071 mod 16384, n = 8395 mod 16384, n = 9541 mod 16384, n = 9565 mod 16384, n = 9731 mod 16384, n = 9930 mod 16384, n = 10085 mod 16384, n = 10314 mod 16384, n = 10813 mod 16384, n = 10883 mod 16384, n = 11134 mod 16384, n = 11210 mod 16384, n = 11310 mod 16384, n = 11319 mod 16384, n = 11491 mod 16384, n = 11619 mod 16384, n = 11781 mod 16384, n = 11954 mod 16384, n = 12474 mod 16384, n = 12997 mod 16384, n = 13226 mod 16384, n = 13451 mod 16384, n = 13502 mod 16384, n = 13541 mod 16384, n = 13669 mod 16384, n = 13938 mod 16384, n = 14062 mod 16384, n = 14298 mod 16384, n = 14654 mod 16384, n = 14682 mod 16384, n = 15051 mod 16384, n = 15163 mod 16384, n = 15197 mod 16384, n = 15223 mod 16384, n = 15351 mod 16384, n = 15578 mod 16384, n = 16058 mod 16384, n = 16327 mod 16384.
Arms `B` and `9B-1` meet at equal clock 28, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 71/16384 of row parameter,
pairwise disjoint, disjoint from depth <= 13 classes and from the
landed largest row-8 class `n = 0 (mod 4)` (none is a subclass).
No completeness claim vs mali splitting; ternary overlap not computed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow8Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 197 (mod 16384): B = 29069074 (mod 2415919104), clock 28, endpoint 517952 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨29069074, 2415919104⟩, 28, [], 28⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29069074 2415919104 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 462 (mod 16384): B = 68144914 (mod 2415919104), clock 28, endpoint 134912 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨68144914, 2415919104⟩, 28, [], 28⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68144914 2415919104 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 958 (mod 16384): B = 141283090 (mod 2415919104), clock 28, endpoint 839126 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨141283090, 2415919104⟩, 28, [], 28⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141283090 2415919104 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 995 (mod 16384): B = 146738962 (mod 2415919104), clock 28, endpoint 7843763 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨146738962, 2415919104⟩, 28, [], 28⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146738962 2415919104 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1155 (mod 16384): B = 170331922 (mod 2415919104), clock 28, endpoint 9104897 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨170331922, 2415919104⟩, 28, [], 28⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170331922 2415919104 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1202 (mod 16384): B = 177262354 (mod 2415919104), clock 28, endpoint 3158453 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨177262354, 2415919104⟩, 28, [], 28⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177262354 2415919104 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1207 (mod 16384): B = 177999634 (mod 2415919104), clock 28, endpoint 9514766 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨177999634, 2415919104⟩, 28, [], 28⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177999634 2415919104 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1533 (mod 16384): B = 226070290 (mod 2415919104), clock 28, endpoint 12084329 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨226070290, 2415919104⟩, 28, [], 28⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226070290 2415919104 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1578 (mod 16384): B = 232705810 (mod 2415919104), clock 28, endpoint 1382114 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨232705810, 2415919104⟩, 28, [], 28⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232705810 2415919104 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1917 (mod 16384): B = 282693394 (mod 2415919104), clock 28, endpoint 1679006 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨282693394, 2415919104⟩, 28, [], 28⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282693394 2415919104 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2046 (mod 16384): B = 301715218 (mod 2415919104), clock 28, endpoint 1791983 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨301715218, 2415919104⟩, 28, [], 28⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301715218 2415919104 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2203 (mod 16384): B = 324865810 (mod 2415919104), clock 28, endpoint 4219774400 + 31381059609 z. -/
def route11 : Chain :=
  ⟨⟨324865810, 2415919104⟩, 28, [], 28⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324865810 2415919104 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2586 (mod 16384): B = 381341458 (mod 2415919104), clock 28, endpoint 6794723 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨381341458, 2415919104⟩, 28, [], 28⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381341458 2415919104 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2813 (mod 16384): B = 414813970 (mod 2415919104), clock 28, endpoint 7391135 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨414813970, 2415919104⟩, 28, [], 28⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414813970 2415919104 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2826 (mod 16384): B = 416730898 (mod 2415919104), clock 28, endpoint 66827612 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨416730898, 2415919104⟩, 28, [], 28⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416730898 2415919104 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3910 (mod 16384): B = 576573202 (mod 2415919104), clock 28, endpoint 380495 + 1594323 z. -/
def route15 : Chain :=
  ⟨⟨576573202, 2415919104⟩, 28, [], 28⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576573202 2415919104 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4487 (mod 16384): B = 661655314 (mod 2415919104), clock 28, endpoint 35368022 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨661655314, 2415919104⟩, 28, [], 28⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661655314 2415919104 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4565 (mod 16384): B = 673156882 (mod 2415919104), clock 28, endpoint 11994275 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨673156882, 2415919104⟩, 28, [], 28⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 673156882 2415919104 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4727 (mod 16384): B = 697044754 (mod 2415919104), clock 28, endpoint 37259723 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨697044754, 2415919104⟩, 28, [], 28⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697044754 2415919104 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4829 (mod 16384): B = 712085266 (mod 2415919104), clock 28, endpoint 4229300 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨712085266, 2415919104⟩, 28, [], 28⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 712085266 2415919104 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4955 (mod 16384): B = 730664722 (mod 2415919104), clock 28, endpoint 117170516 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨730664722, 2415919104⟩, 28, [], 28⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730664722 2415919104 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5018 (mod 16384): B = 739954450 (mod 2415919104), clock 28, endpoint 13184471 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨739954450, 2415919104⟩, 28, [], 28⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 739954450 2415919104 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5294 (mod 16384): B = 780652306 (mod 2415919104), clock 28, endpoint 41728871 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨780652306, 2415919104⟩, 28, [], 28⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780652306 2415919104 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5399 (mod 16384): B = 796135186 (mod 2415919104), clock 28, endpoint 14185496 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨796135186, 2415919104⟩, 28, [], 28⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796135186 2415919104 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5541 (mod 16384): B = 817073938 (mod 2415919104), clock 28, endpoint 14558582 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨817073938, 2415919104⟩, 28, [], 28⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817073938 2415919104 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5678 (mod 16384): B = 837275410 (mod 2415919104), clock 28, endpoint 4972844 + 14348907 z. -/
def route25 : Chain :=
  ⟨⟨837275410, 2415919104⟩, 28, [], 28⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837275410 2415919104 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6331 (mod 16384): B = 933564178 (mod 2415919104), clock 28, endpoint 149707784 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨933564178, 2415919104⟩, 28, [], 28⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933564178 2415919104 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6926 (mod 16384): B = 1021300498 (mod 2415919104), clock 28, endpoint 163777322 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨1021300498, 2415919104⟩, 28, [], 28⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1021300498 2415919104 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6997 (mod 16384): B = 1031769874 (mod 2415919104), clock 28, endpoint 18384023 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨1031769874, 2415919104⟩, 28, [], 28⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031769874 2415919104 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7006 (mod 16384): B = 1033096978 (mod 2415919104), clock 28, endpoint 2045297 + 4782969 z. -/
def route29 : Chain :=
  ⟨⟨1033096978, 2415919104⟩, 28, [], 28⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033096978 2415919104 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7210 (mod 16384): B = 1063178002 (mod 2415919104), clock 28, endpoint 18943652 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨1063178002, 2415919104⟩, 28, [], 28⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063178002 2415919104 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7218 (mod 16384): B = 1064357650 (mod 2415919104), clock 28, endpoint 6321557 + 14348907 z. -/
def route31 : Chain :=
  ⟨⟨1064357650, 2415919104⟩, 28, [], 28⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064357650 2415919104 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7943 (mod 16384): B = 1171263250 (mod 2415919104), clock 28, endpoint 187825574 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨1171263250, 2415919104⟩, 28, [], 28⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171263250 2415919104 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8071 (mod 16384): B = 1190137618 (mod 2415919104), clock 28, endpoint 21205811 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨1190137618, 2415919104⟩, 28, [], 28⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190137618 2415919104 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 8395 (mod 16384): B = 1237913362 (mod 2415919104), clock 28, endpoint 198513686 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨1237913362, 2415919104⟩, 28, [], 28⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1237913362 2415919104 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 9541 (mod 16384): B = 1406897938 (mod 2415919104), clock 28, endpoint 25068035 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨1406897938, 2415919104⟩, 28, [], 28⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1406897938 2415919104 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 9565 (mod 16384): B = 1410436882 (mod 2415919104), clock 28, endpoint 8377031 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨1410436882, 2415919104⟩, 28, [], 28⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410436882 2415919104 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 9731 (mod 16384): B = 1434914578 (mod 2415919104), clock 28, endpoint 76701701 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨1434914578, 2415919104⟩, 28, [], 28⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1434914578 2415919104 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 9930 (mod 16384): B = 1464258322 (mod 2415919104), clock 28, endpoint 78270239 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨1464258322, 2415919104⟩, 28, [], 28⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1464258322 2415919104 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 10085 (mod 16384): B = 1487114002 (mod 2415919104), clock 28, endpoint 79491962 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨1487114002, 2415919104⟩, 28, [], 28⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1487114002 2415919104 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 10314 (mod 16384): B = 1520881426 (mod 2415919104), clock 28, endpoint 9032996 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨1520881426, 2415919104⟩, 28, [], 28⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520881426 2415919104 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 10813 (mod 16384): B = 1594461970 (mod 2415919104), clock 28, endpoint 255690371 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨1594461970, 2415919104⟩, 28, [], 28⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1594461970 2415919104 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 10883 (mod 16384): B = 1604783890 (mod 2415919104), clock 28, endpoint 257345606 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨1604783890, 2415919104⟩, 28, [], 28⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604783890 2415919104 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 11134 (mod 16384): B = 1641795346 (mod 2415919104), clock 28, endpoint 9751142 + 14348907 z. -/
def route43 : Chain :=
  ⟨⟨1641795346, 2415919104⟩, 28, [], 28⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1641795346 2415919104 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 11210 (mod 16384): B = 1653002002 (mod 2415919104), clock 28, endpoint 29453105 + 43046721 z. -/
def route44 : Chain :=
  ⟨⟨1653002002, 2415919104⟩, 28, [], 28⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1653002002 2415919104 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 11310 (mod 16384): B = 1667747602 (mod 2415919104), clock 28, endpoint 29715842 + 43046721 z. -/
def route45 : Chain :=
  ⟨⟨1667747602, 2415919104⟩, 28, [], 28⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1667747602 2415919104 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 11319 (mod 16384): B = 1669074706 (mod 2415919104), clock 28, endpoint 89218460 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨1669074706, 2415919104⟩, 28, [], 28⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1669074706 2415919104 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 11491 (mod 16384): B = 1694437138 (mod 2415919104), clock 28, endpoint 271722539 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨1694437138, 2415919104⟩, 28, [], 28⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1694437138 2415919104 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 11619 (mod 16384): B = 1713311506 (mod 2415919104), clock 28, endpoint 30527696 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨1713311506, 2415919104⟩, 28, [], 28⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1713311506 2415919104 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 11781 (mod 16384): B = 1737199378 (mod 2415919104), clock 28, endpoint 92859986 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨1737199378, 2415919104⟩, 28, [], 28⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1737199378 2415919104 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 11954 (mod 16384): B = 1762709266 (mod 2415919104), clock 28, endpoint 10469288 + 14348907 z. -/
def route50 : Chain :=
  ⟨⟨1762709266, 2415919104⟩, 28, [], 28⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1762709266 2415919104 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 12474 (mod 16384): B = 1839386386 (mod 2415919104), clock 28, endpoint 98322275 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨1839386386, 2415919104⟩, 28, [], 28⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839386386 2415919104 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 12997 (mod 16384): B = 1916505874 (mod 2415919104), clock 28, endpoint 102444608 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨1916505874, 2415919104⟩, 28, [], 28⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1916505874 2415919104 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 13226 (mod 16384): B = 1950273298 (mod 2415919104), clock 28, endpoint 11583290 + 14348907 z. -/
def route53 : Chain :=
  ⟨⟨1950273298, 2415919104⟩, 28, [], 28⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1950273298 2415919104 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 13451 (mod 16384): B = 1983450898 (mod 2415919104), clock 28, endpoint 318069227 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨1983450898, 2415919104⟩, 28, [], 28⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1983450898 2415919104 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 13502 (mod 16384): B = 1990971154 (mod 2415919104), clock 28, endpoint 35475023 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨1990971154, 2415919104⟩, 28, [], 28⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990971154 2415919104 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 13541 (mod 16384): B = 1996721938 (mod 2415919104), clock 28, endpoint 320197394 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨1996721938, 2415919104⟩, 28, [], 28⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1996721938 2415919104 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 13669 (mod 16384): B = 2015596306 (mod 2415919104), clock 28, endpoint 35913791 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨2015596306, 2415919104⟩, 28, [], 28⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2015596306 2415919104 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 13938 (mod 16384): B = 2055261970 (mod 2415919104), clock 28, endpoint 36620552 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨2055261970, 2415919104⟩, 28, [], 28⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055261970 2415919104 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 14062 (mod 16384): B = 2073546514 (mod 2415919104), clock 28, endpoint 12315449 + 14348907 z. -/
def route59 : Chain :=
  ⟨⟨2073546514, 2415919104⟩, 28, [], 28⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073546514 2415919104 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 14298 (mod 16384): B = 2108346130 (mod 2415919104), clock 28, endpoint 112699208 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨2108346130, 2415919104⟩, 28, [], 28⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108346130 2415919104 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 14654 (mod 16384): B = 2160840466 (mod 2415919104), clock 28, endpoint 4277972 + 4782969 z. -/
def route61 : Chain :=
  ⟨⟨2160840466, 2415919104⟩, 28, [], 28⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2160840466 2415919104 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 14682 (mod 16384): B = 2164969234 (mod 2415919104), clock 28, endpoint 12858437 + 14348907 z. -/
def route62 : Chain :=
  ⟨⟨2164969234, 2415919104⟩, 28, [], 28⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2164969234 2415919104 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 15051 (mod 16384): B = 2219380498 (mod 2415919104), clock 28, endpoint 118634420 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨2219380498, 2415919104⟩, 28, [], 28⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2219380498 2415919104 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 15163 (mod 16384): B = 2235895570 (mod 2415919104), clock 28, endpoint 358551641 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨2235895570, 2415919104⟩, 28, [], 28⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2235895570 2415919104 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 15197 (mod 16384): B = 2240909074 (mod 2415919104), clock 28, endpoint 39928403 + 43046721 z. -/
def route65 : Chain :=
  ⟨⟨2240909074, 2415919104⟩, 28, [], 28⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2240909074 2415919104 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 15223 (mod 16384): B = 2244742930 (mod 2415919104), clock 28, endpoint 359970419 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨2244742930, 2415919104⟩, 28, [], 28⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244742930 2415919104 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 15351 (mod 16384): B = 2263617298 (mod 2415919104), clock 28, endpoint 40333016 + 43046721 z. -/
def route67 : Chain :=
  ⟨⟨2263617298, 2415919104⟩, 28, [], 28⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2263617298 2415919104 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 15578 (mod 16384): B = 2297089810 (mod 2415919104), clock 28, endpoint 40929428 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨2297089810, 2415919104⟩, 28, [], 28⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297089810 2415919104 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 16058 (mod 16384): B = 2367868690 (mod 2415919104), clock 28, endpoint 42190562 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨2367868690, 2415919104⟩, 28, [], 28⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367868690 2415919104 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 16327 (mod 16384): B = 2407534354 (mod 2415919104), clock 28, endpoint 42897323 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨2407534354, 2415919104⟩, 28, [], 28⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2407534354 2415919104 :=
  path (face J) hinv route70 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow8Depth14
