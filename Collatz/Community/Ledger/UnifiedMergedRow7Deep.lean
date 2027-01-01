import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,7) depths 7-10: twenty-seven merged classes

Row (2,7) is `B = 57106 + 73728 n` (mali's V J map n-70e7a5cbda).
The depth-6 merged class `n = 57 (mod 64)` was formalized separately
(UnifiedMergedRow7); these are the minimal equal-clock merged classes
at depths 7-10: n = 12 mod 128, n = 73 mod 128, n = 42 mod 256, n = 44 mod 256, n = 145 mod 256, n = 169 mod 256, n = 165 mod 512, n = 188 mod 512, n = 234 mod 512, n = 236 mod 512, n = 337 mod 512, n = 392 mod 512, n = 489 mod 512, n = 60 mod 1024, n = 125 mod 1024, n = 263 mod 1024, n = 264 mod 1024, n = 293 mod 1024, n = 330 mod 1024, n = 362 mod 1024, n = 364 mod 1024, n = 580 mod 1024, n = 873 mod 1024, n = 944 mod 1024, n = 945 mod 1024, n = 977 mod 1024, n = 991 mod 1024. Arms `B` and `9B-1` meet at equal clock
`d+13`, no helpers, empty-hop chain pays at Unified rank
`WalletUnifiedResidual.V J` via anton's `WalletBottomFork.path`/`face`.
Together 60/1024 of row parameter, pairwise disjoint, disjoint from
the depth-6 class and from mali's largest paid row-7 class
`n = 28 (mod 64)` (B = 2121490 mod 4718592). No completeness claim vs
mali splitting; ternary overlap not computed. Rest of row, both
callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow7Deep
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 12 (mod 128): B = 941842 (mod 9437184), clock 20, endpoint 53039 + 531441 z. -/
def route0 : Chain :=
  ⟨⟨941842, 9437184⟩, 20, [], 20⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941842 9437184 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 73 (mod 128): B = 5439250 (mod 9437184), clock 20, endpoint 918911 + 1594323 z. -/
def route1 : Chain :=
  ⟨⟨5439250, 9437184⟩, 20, [], 20⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5439250 9437184 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 42 (mod 256): B = 3153682 (mod 18874368), clock 21, endpoint 266393 + 1594323 z. -/
def route2 : Chain :=
  ⟨⟨3153682, 18874368⟩, 21, [], 21⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3153682 18874368 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 44 (mod 256): B = 3301138 (mod 18874368), clock 21, endpoint 278849 + 1594323 z. -/
def route3 : Chain :=
  ⟨⟨3301138, 18874368⟩, 21, [], 21⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301138 18874368 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 145 (mod 256): B = 10747666 (mod 18874368), clock 21, endpoint 907859 + 1594323 z. -/
def route4 : Chain :=
  ⟨⟨10747666, 18874368⟩, 21, [], 21⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10747666 18874368 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 169 (mod 256): B = 12517138 (mod 18874368), clock 21, endpoint 3171980 + 4782969 z. -/
def route5 : Chain :=
  ⟨⟨12517138, 18874368⟩, 21, [], 21⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12517138 18874368 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 165 (mod 512): B = 12222226 (mod 37748736), clock 22, endpoint 1548623 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨12222226, 37748736⟩, 22, [], 22⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12222226 37748736 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 188 (mod 512): B = 13917970 (mod 37748736), clock 22, endpoint 587828 + 1594323 z. -/
def route7 : Chain :=
  ⟨⟨13917970, 37748736⟩, 22, [], 22⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13917970 37748736 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 234 (mod 512): B = 17309458 (mod 37748736), clock 22, endpoint 2193203 + 4782969 z. -/
def route8 : Chain :=
  ⟨⟨17309458, 37748736⟩, 22, [], 22⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17309458 37748736 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 236 (mod 512): B = 17456914 (mod 37748736), clock 22, endpoint 2211887 + 4782969 z. -/
def route9 : Chain :=
  ⟨⟨17456914, 37748736⟩, 22, [], 22⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17456914 37748736 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 337 (mod 512): B = 24903442 (mod 37748736), clock 22, endpoint 3155402 + 4782969 z. -/
def route10 : Chain :=
  ⟨⟨24903442, 37748736⟩, 22, [], 22⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24903442 37748736 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 392 (mod 512): B = 28958482 (mod 37748736), clock 22, endpoint 1223066 + 1594323 z. -/
def route11 : Chain :=
  ⟨⟨28958482, 37748736⟩, 22, [], 22⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28958482 37748736 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 489 (mod 512): B = 36110098 (mod 37748736), clock 22, endpoint 13726037 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨36110098, 37748736⟩, 22, [], 22⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36110098 37748736 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 60 (mod 1024): B = 4480786 (mod 75497472), clock 23, endpoint 283871 + 4782969 z. -/
def route13 : Chain :=
  ⟨⟨4480786, 75497472⟩, 23, [], 23⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4480786 75497472 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 125 (mod 1024): B = 9273106 (mod 75497472), clock 23, endpoint 587477 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨9273106, 75497472⟩, 23, [], 23⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9273106 75497472 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 263 (mod 1024): B = 19447570 (mod 75497472), clock 23, endpoint 1232057 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨19447570, 75497472⟩, 23, [], 23⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19447570 75497472 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 264 (mod 1024): B = 19521298 (mod 75497472), clock 23, endpoint 1236728 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨19521298, 75497472⟩, 23, [], 23⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19521298 75497472 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 293 (mod 1024): B = 21659410 (mod 75497472), clock 23, endpoint 4116548 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨21659410, 75497472⟩, 23, [], 23⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21659410 75497472 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 330 (mod 1024): B = 24387346 (mod 75497472), clock 23, endpoint 1545005 + 4782969 z. -/
def route18 : Chain :=
  ⟨⟨24387346, 75497472⟩, 23, [], 23⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24387346 75497472 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 362 (mod 1024): B = 26746642 (mod 75497472), clock 23, endpoint 5083418 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨26746642, 75497472⟩, 23, [], 23⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26746642 75497472 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 364 (mod 1024): B = 26894098 (mod 75497472), clock 23, endpoint 5111444 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨26894098, 75497472⟩, 23, [], 23⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26894098 75497472 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 580 (mod 1024): B = 42819346 (mod 75497472), clock 23, endpoint 904241 + 1594323 z. -/
def route21 : Chain :=
  ⟨⟨42819346, 75497472⟩, 23, [], 23⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42819346 75497472 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 873 (mod 1024): B = 64421650 (mod 75497472), clock 23, endpoint 36731576 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨64421650, 75497472⟩, 23, [], 23⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64421650 75497472 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 944 (mod 1024): B = 69656338 (mod 75497472), clock 23, endpoint 4412918 + 4782969 z. -/
def route23 : Chain :=
  ⟨⟨69656338, 75497472⟩, 23, [], 23⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69656338 75497472 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 945 (mod 1024): B = 69730066 (mod 75497472), clock 23, endpoint 4417589 + 4782969 z. -/
def route24 : Chain :=
  ⟨⟨69730066, 75497472⟩, 23, [], 23⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69730066 75497472 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 977 (mod 1024): B = 72089362 (mod 75497472), clock 23, endpoint 13701170 + 14348907 z. -/
def route25 : Chain :=
  ⟨⟨72089362, 75497472⟩, 23, [], 23⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72089362 75497472 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 991 (mod 1024): B = 73121554 (mod 75497472), clock 23, endpoint 1544150 + 1594323 z. -/
def route26 : Chain :=
  ⟨⟨73121554, 75497472⟩, 23, [], 23⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73121554 75497472 :=
  path (face J) hinv route26 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow7Deep
