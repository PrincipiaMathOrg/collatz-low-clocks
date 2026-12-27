import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,5) depth 13: thirty-eight merged classes

Row (2,5) is `B = 11026 + 18432 n` (mali's V J map n-70e7a5cbda).
The depth<=12 merged classes were formalized separately
(UnifiedMergedRow5, UnifiedMergedRow5Deep); these are the minimal
equal-clock merged classes at depth 13: n = 289 mod 8192, n = 296 mod 8192, n = 452 mod 8192, n = 545 mod 8192, n = 1196 mod 8192, n = 1257 mod 8192, n = 1377 mod 8192, n = 1724 mod 8192, n = 1980 mod 8192, n = 1992 mod 8192, n = 1996 mod 8192, n = 2100 mod 8192, n = 2558 mod 8192, n = 2868 mod 8192, n = 2897 mod 8192, n = 3265 mod 8192, n = 3336 mod 8192, n = 3608 mod 8192, n = 3724 mod 8192, n = 4169 mod 8192, n = 4176 mod 8192, n = 4184 mod 8192, n = 4440 mod 8192, n = 4484 mod 8192, n = 4625 mod 8192, n = 5364 mod 8192, n = 5816 mod 8192, n = 6381 mod 8192, n = 6441 mod 8192, n = 6545 mod 8192, n = 6636 mod 8192, n = 6777 mod 8192, n = 6916 mod 8192, n = 6928 mod 8192, n = 7160 mod 8192, n = 7406 mod 8192, n = 7716 mod 8192, n = 7756 mod 8192. Arms `B` and `9B-1`
meet at equal clock 24, no helpers, empty-hop chain pays at Unified
rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 38/8192 of row parameter,
pairwise disjoint, disjoint from the depth<=12 classes and from
mali's largest paid row-5 class `n = 29 (mod 32)`
(B = 545554 mod 589824); none of the 38 is a largest subclass.
No completeness claim vs mali splitting; ternary overlap not
computed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow5Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 289 (mod 8192): B = 5337874 (mod 150994944), arms meet at
clock 24, endpoint 169085 + 4782969 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨5337874, 150994944⟩, 24, [], 24⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5337874 150994944 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 296 (mod 8192): B = 5466898 (mod 150994944), arms meet at
clock 24, endpoint 519515 + 14348907 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨5466898, 150994944⟩, 24, [], 24⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5466898 150994944 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 452 (mod 8192): B = 8342290 (mod 150994944), arms meet at
clock 24, endpoint 88085 + 1594323 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨8342290, 150994944⟩, 24, [], 24⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8342290 150994944 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 545 (mod 8192): B = 10056466 (mod 150994944), arms meet at
clock 24, endpoint 955658 + 14348907 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨10056466, 150994944⟩, 24, [], 24⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10056466 150994944 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1196 (mod 8192): B = 22055698 (mod 150994944), arms meet at
clock 24, endpoint 698645 + 4782969 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨22055698, 150994944⟩, 24, [], 24⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22055698 150994944 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1257 (mod 8192): B = 23180050 (mod 150994944), arms meet at
clock 24, endpoint 2202779 + 14348907 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨23180050, 150994944⟩, 24, [], 24⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23180050 150994944 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1377 (mod 8192): B = 25391890 (mod 150994944), arms meet at
clock 24, endpoint 804323 + 4782969 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨25391890, 150994944⟩, 24, [], 24⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25391890 150994944 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1724 (mod 8192): B = 31787794 (mod 150994944), arms meet at
clock 24, endpoint 1006922 + 4782969 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨31787794, 150994944⟩, 24, [], 24⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31787794 150994944 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1980 (mod 8192): B = 36506386 (mod 150994944), arms meet at
clock 24, endpoint 3469169 + 14348907 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨36506386, 150994944⟩, 24, [], 24⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36506386 150994944 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1992 (mod 8192): B = 36727570 (mod 150994944), arms meet at
clock 24, endpoint 1163396 + 4782969 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨36727570, 150994944⟩, 24, [], 24⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36727570 150994944 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1996 (mod 8192): B = 36801298 (mod 150994944), arms meet at
clock 24, endpoint 3497195 + 14348907 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨36801298, 150994944⟩, 24, [], 24⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36801298 150994944 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2100 (mod 8192): B = 38718226 (mod 150994944), arms meet at
clock 24, endpoint 408818 + 1594323 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨38718226, 150994944⟩, 24, [], 24⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38718226 150994944 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2558 (mod 8192): B = 47160082 (mod 150994944), arms meet at
clock 24, endpoint 497954 + 1594323 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨47160082, 150994944⟩, 24, [], 24⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47160082 150994944 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2868 (mod 8192): B = 52874002 (mod 150994944), arms meet at
clock 24, endpoint 1674857 + 4782969 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨52874002, 150994944⟩, 24, [], 24⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52874002 150994944 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2897 (mod 8192): B = 53408530 (mod 150994944), arms meet at
clock 24, endpoint 5075363 + 14348907 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨53408530, 150994944⟩, 24, [], 24⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53408530 150994944 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3265 (mod 8192): B = 60191506 (mod 150994944), arms meet at
clock 24, endpoint 5719943 + 14348907 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨60191506, 150994944⟩, 24, [], 24⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60191506 150994944 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3336 (mod 8192): B = 61500178 (mod 150994944), arms meet at
clock 24, endpoint 5844305 + 14348907 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨61500178, 150994944⟩, 24, [], 24⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61500178 150994944 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3608 (mod 8192): B = 66513682 (mod 150994944), arms meet at
clock 24, endpoint 18962201 + 43046721 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨66513682, 150994944⟩, 24, [], 24⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66513682 150994944 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3724 (mod 8192): B = 68651794 (mod 150994944), arms meet at
clock 24, endpoint 724880 + 1594323 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨68651794, 150994944⟩, 24, [], 24⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68651794 150994944 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4169 (mod 8192): B = 76854034 (mod 150994944), arms meet at
clock 24, endpoint 7303367 + 14348907 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨76854034, 150994944⟩, 24, [], 24⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76854034 150994944 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4176 (mod 8192): B = 76983058 (mod 150994944), arms meet at
clock 24, endpoint 2438543 + 4782969 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨76983058, 150994944⟩, 24, [], 24⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76983058 150994944 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4184 (mod 8192): B = 77130514 (mod 150994944), arms meet at
clock 24, endpoint 2443214 + 4782969 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨77130514, 150994944⟩, 24, [], 24⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77130514 150994944 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4440 (mod 8192): B = 81849106 (mod 150994944), arms meet at
clock 24, endpoint 7778045 + 14348907 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨81849106, 150994944⟩, 24, [], 24⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81849106 150994944 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4484 (mod 8192): B = 82660114 (mod 150994944), arms meet at
clock 24, endpoint 2618372 + 4782969 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨82660114, 150994944⟩, 24, [], 24⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82660114 150994944 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4625 (mod 8192): B = 85259026 (mod 150994944), arms meet at
clock 24, endpoint 24306257 + 43046721 z, no helpers. -/
def route24 : Chain :=
  ⟨⟨85259026, 150994944⟩, 24, [], 24⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85259026 150994944 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5364 (mod 8192): B = 98880274 (mod 150994944), arms meet at
clock 24, endpoint 1044056 + 1594323 z, no helpers. -/
def route25 : Chain :=
  ⟨⟨98880274, 150994944⟩, 24, [], 24⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98880274 150994944 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5816 (mod 8192): B = 107211538 (mod 150994944), arms meet at
clock 24, endpoint 3396071 + 4782969 z, no helpers. -/
def route26 : Chain :=
  ⟨⟨107211538, 150994944⟩, 24, [], 24⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107211538 150994944 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6381 (mod 8192): B = 117625618 (mod 150994944), arms meet at
clock 24, endpoint 1241984 + 1594323 z, no helpers. -/
def route27 : Chain :=
  ⟨⟨117625618, 150994944⟩, 24, [], 24⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117625618 150994944 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6441 (mod 8192): B = 118731538 (mod 150994944), arms meet at
clock 24, endpoint 33848840 + 43046721 z, no helpers. -/
def route28 : Chain :=
  ⟨⟨118731538, 150994944⟩, 24, [], 24⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118731538 150994944 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6545 (mod 8192): B = 120648466 (mod 150994944), arms meet at
clock 24, endpoint 11465111 + 14348907 z, no helpers. -/
def route29 : Chain :=
  ⟨⟨120648466, 150994944⟩, 24, [], 24⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120648466 150994944 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6636 (mod 8192): B = 122325778 (mod 150994944), arms meet at
clock 24, endpoint 3874835 + 4782969 z, no helpers. -/
def route30 : Chain :=
  ⟨⟨122325778, 150994944⟩, 24, [], 24⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122325778 150994944 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6777 (mod 8192): B = 124924690 (mod 150994944), arms meet at
clock 24, endpoint 11871476 + 14348907 z, no helpers. -/
def route31 : Chain :=
  ⟨⟨124924690, 150994944⟩, 24, [], 24⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124924690 150994944 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6916 (mod 8192): B = 127486738 (mod 150994944), arms meet at
clock 24, endpoint 12114947 + 14348907 z, no helpers. -/
def route32 : Chain :=
  ⟨⟨127486738, 150994944⟩, 24, [], 24⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127486738 150994944 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 6928 (mod 8192): B = 127707922 (mod 150994944), arms meet at
clock 24, endpoint 4045322 + 4782969 z, no helpers. -/
def route33 : Chain :=
  ⟨⟨127707922, 150994944⟩, 24, [], 24⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127707922 150994944 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7160 (mod 8192): B = 131984146 (mod 150994944), arms meet at
clock 24, endpoint 12542330 + 14348907 z, no helpers. -/
def route34 : Chain :=
  ⟨⟨131984146, 150994944⟩, 24, [], 24⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131984146 150994944 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7406 (mod 8192): B = 136518418 (mod 150994944), arms meet at
clock 24, endpoint 1441469 + 1594323 z, no helpers. -/
def route35 : Chain :=
  ⟨⟨136518418, 150994944⟩, 24, [], 24⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136518418 150994944 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7716 (mod 8192): B = 142232338 (mod 150994944), arms meet at
clock 24, endpoint 40548620 + 43046721 z, no helpers. -/
def route36 : Chain :=
  ⟨⟨142232338, 150994944⟩, 24, [], 24⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142232338 150994944 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7756 (mod 8192): B = 142969618 (mod 150994944), arms meet at
clock 24, endpoint 4528757 + 4782969 z, no helpers. -/
def route37 : Chain :=
  ⟨⟨142969618, 150994944⟩, 24, [], 24⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142969618 150994944 :=
  path (face J) hinv route37 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow5Depth13
