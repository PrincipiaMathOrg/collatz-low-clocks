import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,6) depths 8-11: forty-two merged classes

Row (2,6) is `B = 1810 + 36864 n` (mali's V J map n-70e7a5cbda).
The depth-7 merged class `n = 64 (mod 128)` was formalized separately
(UnifiedMergedRow6); these are the minimal equal-clock merged classes
at depths 8-11: n = 9 mod 256, 96 mod 256, 230 mod 256, 32 mod 512, 201 mod 512, 290 mod 512, 294 mod 512, 496 mod 512, 24 mod 1024, 70 mod 1024, 162 mod 1024, 166 mod 1024, 329 mod 1024, 368 mod 1024, 433 mod 1024, 455 mod 1024, 478 mod 1024, 501 mod 1024, 672 mod 1024, 220 mod 2048, 222 mod 2048, 280 mod 2048, 354 mod 2048, 407 mod 2048, 418 mod 2048, 422 mod 2048, 711 mod 2048, 757 mod 2048, 854 mod 2048, 1097 mod 2048, 1257 mod 2048, 1317 mod 2048, 1377 mod 2048, 1440 mod 2048, 1582 mod 2048, 1584 mod 2048, 1648 mod 2048, 1676 mod 2048, 1713 mod 2048, 1862 mod 2048, 1992 mod 2048, 2045 mod 2048. Arms `B` and `9B-1` meet at equal clock
`d+12`, no helpers, empty-hop chain pays at Unified rank
`WalletUnifiedResidual.V J` via anton's `WalletBottomFork.path`/`face`.
Together 89/2048 of row parameter, pairwise disjoint, disjoint from
the depth-7 class and from mali's largest paid row-6 class
`n = 106 (mod 128)`. No completeness claim vs mali splitting;
ternary overlap not computed. Rest of row, both callbacks, Collatz
remain open. -/

namespace CollatzConjecture.UnifiedMergedRow6Deep
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 9 (mod 256): B = 333586 (mod 9437184), clock 20, endpoint 56357 + 1594323 z. -/
def route0 : Chain :=
  ⟨⟨333586, 9437184⟩, 20, [], 20⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333586 9437184 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 96 (mod 256): B = 3540754 (mod 9437184), clock 20, endpoint 598178 + 1594323 z. -/
def route1 : Chain :=
  ⟨⟨3540754, 9437184⟩, 20, [], 20⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3540754 9437184 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 230 (mod 256): B = 8480530 (mod 9437184), clock 20, endpoint 477569 + 531441 z. -/
def route2 : Chain :=
  ⟨⟨8480530, 9437184⟩, 20, [], 20⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8480530 9437184 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 32 (mod 512): B = 1181458 (mod 18874368), clock 21, endpoint 299396 + 4782969 z. -/
def route3 : Chain :=
  ⟨⟨1181458, 18874368⟩, 21, [], 21⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181458 18874368 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 201 (mod 512): B = 7411474 (mod 18874368), clock 21, endpoint 1878149 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨7411474, 18874368⟩, 21, [], 21⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7411474 18874368 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 290 (mod 512): B = 10692370 (mod 18874368), clock 21, endpoint 903188 + 1594323 z. -/
def route5 : Chain :=
  ⟨⟨10692370, 18874368⟩, 21, [], 21⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10692370 18874368 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 294 (mod 512): B = 10839826 (mod 18874368), clock 21, endpoint 915644 + 1594323 z. -/
def route6 : Chain :=
  ⟨⟨10839826, 18874368⟩, 21, [], 21⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10839826 18874368 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 496 (mod 512): B = 18286354 (mod 18874368), clock 21, endpoint 1544654 + 1594323 z. -/
def route7 : Chain :=
  ⟨⟨18286354, 18874368⟩, 21, [], 21⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18286354 18874368 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 24 (mod 1024): B = 886546 (mod 37748736), clock 22, endpoint 112331 + 4782969 z. -/
def route8 : Chain :=
  ⟨⟨886546, 37748736⟩, 22, [], 22⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886546 37748736 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 70 (mod 1024): B = 2582290 (mod 37748736), clock 22, endpoint 109064 + 1594323 z. -/
def route9 : Chain :=
  ⟨⟨2582290, 37748736⟩, 22, [], 22⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2582290 37748736 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 162 (mod 1024): B = 5973778 (mod 37748736), clock 22, endpoint 756911 + 4782969 z. -/
def route10 : Chain :=
  ⟨⟨5973778, 37748736⟩, 22, [], 22⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5973778 37748736 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 166 (mod 1024): B = 6121234 (mod 37748736), clock 22, endpoint 775595 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨6121234, 37748736⟩, 22, [], 22⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6121234 37748736 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 329 (mod 1024): B = 12130066 (mod 37748736), clock 22, endpoint 4610837 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨12130066, 37748736⟩, 22, [], 22⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12130066 37748736 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 368 (mod 1024): B = 13567762 (mod 37748736), clock 22, endpoint 1719110 + 4782969 z. -/
def route13 : Chain :=
  ⟨⟨13567762, 37748736⟩, 22, [], 22⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13567762 37748736 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 433 (mod 1024): B = 15963922 (mod 37748736), clock 22, endpoint 2022716 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨15963922, 37748736⟩, 22, [], 22⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15963922 37748736 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 455 (mod 1024): B = 16774930 (mod 37748736), clock 22, endpoint 2125475 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨16774930, 37748736⟩, 22, [], 22⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16774930 37748736 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 478 (mod 1024): B = 17622802 (mod 37748736), clock 22, endpoint 744302 + 1594323 z. -/
def route16 : Chain :=
  ⟨⟨17622802, 37748736⟩, 22, [], 22⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17622802 37748736 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 501 (mod 1024): B = 18470674 (mod 37748736), clock 22, endpoint 2340335 + 4782969 z. -/
def route17 : Chain :=
  ⟨⟨18470674, 37748736⟩, 22, [], 22⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18470674 37748736 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 672 (mod 1024): B = 24774418 (mod 37748736), clock 22, endpoint 9417161 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨24774418, 37748736⟩, 22, [], 22⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24774418 37748736 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 220 (mod 2048): B = 8111890 (mod 75497472), clock 23, endpoint 513911 + 4782969 z. -/
def route19 : Chain :=
  ⟨⟨8111890, 75497472⟩, 23, [], 23⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8111890 75497472 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 222 (mod 2048): B = 8185618 (mod 75497472), clock 23, endpoint 518582 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨8185618, 75497472⟩, 23, [], 23⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8185618 75497472 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 280 (mod 2048): B = 10323730 (mod 75497472), clock 23, endpoint 1962110 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨10323730, 75497472⟩, 23, [], 23⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10323730 75497472 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 354 (mod 2048): B = 13051666 (mod 75497472), clock 23, endpoint 826859 + 4782969 z. -/
def route22 : Chain :=
  ⟨⟨13051666, 75497472⟩, 23, [], 23⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13051666 75497472 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 407 (mod 2048): B = 15005458 (mod 75497472), clock 23, endpoint 2851910 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨15005458, 75497472⟩, 23, [], 23⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15005458 75497472 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 418 (mod 2048): B = 15410962 (mod 75497472), clock 23, endpoint 2928980 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨15410962, 75497472⟩, 23, [], 23⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15410962 75497472 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 422 (mod 2048): B = 15558418 (mod 75497472), clock 23, endpoint 2957006 + 14348907 z. -/
def route25 : Chain :=
  ⟨⟨15558418, 75497472⟩, 23, [], 23⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15558418 75497472 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 711 (mod 2048): B = 26212114 (mod 75497472), clock 23, endpoint 4981826 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨26212114, 75497472⟩, 23, [], 23⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26212114 75497472 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 757 (mod 2048): B = 27907858 (mod 75497472), clock 23, endpoint 5304116 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨27907858, 75497472⟩, 23, [], 23⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27907858 75497472 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 854 (mod 2048): B = 31483666 (mod 75497472), clock 23, endpoint 664859 + 1594323 z. -/
def route28 : Chain :=
  ⟨⟨31483666, 75497472⟩, 23, [], 23⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31483666 75497472 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 1097 (mod 2048): B = 40441618 (mod 75497472), clock 23, endpoint 23058776 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨40441618, 75497472⟩, 23, [], 23⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40441618 75497472 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 1257 (mod 2048): B = 46339858 (mod 75497472), clock 23, endpoint 8807267 + 14348907 z. -/
def route30 : Chain :=
  ⟨⟨46339858, 75497472⟩, 23, [], 23⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46339858 75497472 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 1317 (mod 2048): B = 48551698 (mod 75497472), clock 23, endpoint 9227645 + 14348907 z. -/
def route31 : Chain :=
  ⟨⟨48551698, 75497472⟩, 23, [], 23⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48551698 75497472 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 1377 (mod 2048): B = 50763538 (mod 75497472), clock 23, endpoint 3216008 + 4782969 z. -/
def route32 : Chain :=
  ⟨⟨50763538, 75497472⟩, 23, [], 23⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50763538 75497472 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 1440 (mod 2048): B = 53085970 (mod 75497472), clock 23, endpoint 30268262 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨53085970, 75497472⟩, 23, [], 23⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53085970 75497472 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 1582 (mod 2048): B = 58320658 (mod 75497472), clock 23, endpoint 3694772 + 4782969 z. -/
def route34 : Chain :=
  ⟨⟨58320658, 75497472⟩, 23, [], 23⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58320658 75497472 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 1584 (mod 2048): B = 58394386 (mod 75497472), clock 23, endpoint 3699443 + 4782969 z. -/
def route35 : Chain :=
  ⟨⟨58394386, 75497472⟩, 23, [], 23⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58394386 75497472 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 1648 (mod 2048): B = 60753682 (mod 75497472), clock 23, endpoint 11546732 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨60753682, 75497472⟩, 23, [], 23⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60753682 75497472 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 1676 (mod 2048): B = 61785874 (mod 75497472), clock 23, endpoint 1304768 + 1594323 z. -/
def route37 : Chain :=
  ⟨⟨61785874, 75497472⟩, 23, [], 23⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61785874 75497472 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 1713 (mod 2048): B = 63149842 (mod 75497472), clock 23, endpoint 12002141 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨63149842, 75497472⟩, 23, [], 23⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63149842 75497472 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 1862 (mod 2048): B = 68642578 (mod 75497472), clock 23, endpoint 4348694 + 4782969 z. -/
def route39 : Chain :=
  ⟨⟨68642578, 75497472⟩, 23, [], 23⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68642578 75497472 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 1992 (mod 2048): B = 73434898 (mod 75497472), clock 23, endpoint 4652300 + 4782969 z. -/
def route40 : Chain :=
  ⟨⟨73434898, 75497472⟩, 23, [], 23⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73434898 75497472 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 2045 (mod 2048): B = 75388690 (mod 75497472), clock 23, endpoint 14328233 + 14348907 z. -/
def route41 : Chain :=
  ⟨⟨75388690, 75497472⟩, 23, [], 23⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75388690 75497472 :=
  path (face J) hinv route41 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow6Deep
