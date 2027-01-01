import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 K: 2278 of 34173 merged classes

Row (2,14) is `B = 1863442 + 9437184 n` (mali's V J map n-70e7a5cbda).
Depth <= 22 merged classes were formalized separately
(through UnifiedMergedRow14Depth22 n-03dff6de46 and earlier batches);
these are the minimal equal-clock merged classes at depth 23,
excluding largest subclasses:
n mod 8388608: 96, 107, 274, 308, ... (full list in summary.json).
Arms `B` and `9B-1` meet at equal clock 43, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 34173/8388608 of row parameter,
pairwise disjoint, disjoint from depth <= 22 classes and from mali's
largest paid row-14 class `n = 5 (mod 16)` (excluded largest
subclasses: 2571 residues, full list in summary.json). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow14Depth23K
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 5594306 (mod 8388608): B = 52794496937746 (mod 79164837199872), clock 43, endpoint 62783452127 + 94143178827 z. -/
def route0 : Chain :=
  ⟨⟨52794496937746, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52794496937746 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 5594475 (mod 8388608): B = 52796091821842 (mod 79164837199872), clock 43, endpoint 62785348769 + 94143178827 z. -/
def route1 : Chain :=
  ⟨⟨52796091821842, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52796091821842 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 5595336 (mod 8388608): B = 52804217237266 (mod 79164837199872), clock 43, endpoint 188385034646 + 282429536481 z. -/
def route2 : Chain :=
  ⟨⟨52804217237266, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52804217237266 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 5595337 (mod 8388608): B = 52804226674450 (mod 79164837199872), clock 43, endpoint 20931674258 + 31381059609 z. -/
def route3 : Chain :=
  ⟨⟨52804226674450, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52804226674450 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 5595448 (mod 8388608): B = 52805274201874 (mod 79164837199872), clock 43, endpoint 62796268496 + 94143178827 z. -/
def route4 : Chain :=
  ⟨⟨52805274201874, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52805274201874 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 5595823 (mod 8388608): B = 52808813145874 (mod 79164837199872), clock 43, endpoint 6977830781 + 10460353203 z. -/
def route5 : Chain :=
  ⟨⟨52808813145874, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52808813145874 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 5595952 (mod 8388608): B = 52810030542610 (mod 79164837199872), clock 43, endpoint 188405774273 + 282429536481 z. -/
def route6 : Chain :=
  ⟨⟨52810030542610, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52810030542610 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 5596206 (mod 8388608): B = 52812427587346 (mod 79164837199872), clock 43, endpoint 188414326001 + 282429536481 z. -/
def route7 : Chain :=
  ⟨⟨52812427587346, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52812427587346 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 5596218 (mod 8388608): B = 52812540833554 (mod 79164837199872), clock 43, endpoint 188414730020 + 282429536481 z. -/
def route8 : Chain :=
  ⟨⟨52812540833554, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52812540833554 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 5596571 (mod 8388608): B = 52815872159506 (mod 79164837199872), clock 43, endpoint 565279844708 + 847288609443 z. -/
def route9 : Chain :=
  ⟨⟨52815872159506, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52815872159506 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5596578 (mod 8388608): B = 52815938219794 (mod 79164837199872), clock 43, endpoint 188426850581 + 282429536481 z. -/
def route10 : Chain :=
  ⟨⟨52815938219794, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52815938219794 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5596632 (mod 8388608): B = 52816447827730 (mod 79164837199872), clock 43, endpoint 62809556222 + 94143178827 z. -/
def route11 : Chain :=
  ⟨⟨52816447827730, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52816447827730 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 5597502 (mod 8388608): B = 52824658177810 (mod 79164837199872), clock 43, endpoint 62819320007 + 94143178827 z. -/
def route12 : Chain :=
  ⟨⟨52824658177810, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52824658177810 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5597552 (mod 8388608): B = 52825130037010 (mod 79164837199872), clock 43, endpoint 188459643431 + 282429536481 z. -/
def route13 : Chain :=
  ⟨⟨52825130037010, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52825130037010 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 5597623 (mod 8388608): B = 52825800077074 (mod 79164837199872), clock 43, endpoint 188462033876 + 282429536481 z. -/
def route14 : Chain :=
  ⟨⟨52825800077074, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52825800077074 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 5597652 (mod 8388608): B = 52826073755410 (mod 79164837199872), clock 43, endpoint 1696167092276 + 2541865828329 z. -/
def route15 : Chain :=
  ⟨⟨52826073755410, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52826073755410 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 5598038 (mod 8388608): B = 52829716508434 (mod 79164837199872), clock 43, endpoint 565428018563 + 847288609443 z. -/
def route16 : Chain :=
  ⟨⟨52829716508434, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52829716508434 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5598249 (mod 8388608): B = 52831707754258 (mod 79164837199872), clock 43, endpoint 188483110184 + 282429536481 z. -/
def route17 : Chain :=
  ⟨⟨52831707754258, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52831707754258 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5598409 (mod 8388608): B = 52833217703698 (mod 79164837199872), clock 43, endpoint 62829499034 + 94143178827 z. -/
def route18 : Chain :=
  ⟨⟨52833217703698, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52833217703698 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5598573 (mod 8388608): B = 52834765401874 (mod 79164837199872), clock 43, endpoint 6981259952 + 10460353203 z. -/
def route19 : Chain :=
  ⟨⟨52834765401874, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52834765401874 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5598753 (mod 8388608): B = 52836464094994 (mod 79164837199872), clock 43, endpoint 565500236906 + 847288609443 z. -/
def route20 : Chain :=
  ⟨⟨52836464094994, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52836464094994 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5599154 (mod 8388608): B = 52840248405778 (mod 79164837199872), clock 43, endpoint 188513579927 + 282429536481 z. -/
def route21 : Chain :=
  ⟨⟨52840248405778, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52840248405778 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5599165 (mod 8388608): B = 52840352214802 (mod 79164837199872), clock 43, endpoint 6981998159 + 10460353203 z. -/
def route22 : Chain :=
  ⟨⟨52840352214802, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52840352214802 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5599326 (mod 8388608): B = 52841871601426 (mod 79164837199872), clock 43, endpoint 565558112582 + 847288609443 z. -/
def route23 : Chain :=
  ⟨⟨52841871601426, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52841871601426 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5599433 (mod 8388608): B = 52842881380114 (mod 79164837199872), clock 43, endpoint 188522973362 + 282429536481 z. -/
def route24 : Chain :=
  ⟨⟨52842881380114, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52842881380114 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5599451 (mod 8388608): B = 52843051249426 (mod 79164837199872), clock 43, endpoint 62841193130 + 94143178827 z. -/
def route25 : Chain :=
  ⟨⟨52843051249426, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52843051249426 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5599676 (mod 8388608): B = 52845174615826 (mod 79164837199872), clock 43, endpoint 188531154740 + 282429536481 z. -/
def route26 : Chain :=
  ⟨⟨52845174615826, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52845174615826 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5599768 (mod 8388608): B = 52846042836754 (mod 79164837199872), clock 43, endpoint 62844750740 + 94143178827 z. -/
def route27 : Chain :=
  ⟨⟨52846042836754, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52846042836754 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5599975 (mod 8388608): B = 52847996333842 (mod 79164837199872), clock 43, endpoint 62847073847 + 94143178827 z. -/
def route28 : Chain :=
  ⟨⟨52847996333842, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52847996333842 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5600105 (mod 8388608): B = 52849223167762 (mod 79164837199872), clock 43, endpoint 20949510935 + 31381059609 z. -/
def route29 : Chain :=
  ⟨⟨52849223167762, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52849223167762 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5600801 (mod 8388608): B = 52855791447826 (mod 79164837199872), clock 43, endpoint 188569031492 + 282429536481 z. -/
def route30 : Chain :=
  ⟨⟨52855791447826, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52855791447826 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5601297 (mod 8388608): B = 52860472291090 (mod 79164837199872), clock 43, endpoint 62861910311 + 94143178827 z. -/
def route31 : Chain :=
  ⟨⟨52860472291090, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52860472291090 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5602076 (mod 8388608): B = 52867823857426 (mod 79164837199872), clock 43, endpoint 565835875433 + 847288609443 z. -/
def route32 : Chain :=
  ⟨⟨52867823857426, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52867823857426 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5602203 (mod 8388608): B = 52869022379794 (mod 79164837199872), clock 43, endpoint 62872078115 + 94143178827 z. -/
def route33 : Chain :=
  ⟨⟨52869022379794, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52869022379794 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5602994 (mod 8388608): B = 52876487192338 (mod 79164837199872), clock 43, endpoint 6986772812 + 10460353203 z. -/
def route34 : Chain :=
  ⟨⟨52876487192338, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52876487192338 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5603158 (mod 8388608): B = 52878034890514 (mod 79164837199872), clock 43, endpoint 188648387498 + 282429536481 z. -/
def route35 : Chain :=
  ⟨⟨52878034890514, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52878034890514 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5603435 (mod 8388608): B = 52880648990482 (mod 79164837199872), clock 43, endpoint 1697919422357 + 2541865828329 z. -/
def route36 : Chain :=
  ⟨⟨52880648990482, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52880648990482 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5604014 (mod 8388608): B = 52886113120018 (mod 79164837199872), clock 43, endpoint 62892402500 + 94143178827 z. -/
def route37 : Chain :=
  ⟨⟨52886113120018, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52886113120018 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5604062 (mod 8388608): B = 52886566104850 (mod 79164837199872), clock 43, endpoint 188678823572 + 282429536481 z. -/
def route38 : Chain :=
  ⟨⟨52886566104850, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52886566104850 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5604340 (mod 8388608): B = 52889189642002 (mod 79164837199872), clock 43, endpoint 188688183338 + 282429536481 z. -/
def route39 : Chain :=
  ⟨⟨52889189642002, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52889189642002 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5605373 (mod 8388608): B = 52898938253074 (mod 79164837199872), clock 43, endpoint 62907654206 + 94143178827 z. -/
def route40 : Chain :=
  ⟨⟨52898938253074, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52898938253074 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5605581 (mod 8388608): B = 52900901187346 (mod 79164837199872), clock 43, endpoint 6989998727 + 10460353203 z. -/
def route41 : Chain :=
  ⟨⟨52900901187346, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52900901187346 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5605882 (mod 8388608): B = 52903741779730 (mod 79164837199872), clock 43, endpoint 20971122194 + 31381059609 z. -/
def route42 : Chain :=
  ⟨⟨52903741779730, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52903741779730 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5605988 (mod 8388608): B = 52904742121234 (mod 79164837199872), clock 43, endpoint 188743668572 + 282429536481 z. -/
def route43 : Chain :=
  ⟨⟨52904742121234, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52904742121234 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5606260 (mod 8388608): B = 52907309035282 (mod 79164837199872), clock 43, endpoint 566258478986 + 847288609443 z. -/
def route44 : Chain :=
  ⟨⟨52907309035282, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52907309035282 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5606557 (mod 8388608): B = 52910111878930 (mod 79164837199872), clock 43, endpoint 62920941932 + 94143178827 z. -/
def route45 : Chain :=
  ⟨⟨52910111878930, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52910111878930 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5606657 (mod 8388608): B = 52911055597330 (mod 79164837199872), clock 43, endpoint 62922064205 + 94143178827 z. -/
def route46 : Chain :=
  ⟨⟨52911055597330, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52911055597330 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5607111 (mod 8388608): B = 52915340078866 (mod 79164837199872), clock 43, endpoint 62927159330 + 94143178827 z. -/
def route47 : Chain :=
  ⟨⟨52915340078866, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52915340078866 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5607624 (mod 8388608): B = 52920181354258 (mod 79164837199872), clock 43, endpoint 188798749787 + 282429536481 z. -/
def route48 : Chain :=
  ⟨⟨52920181354258, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52920181354258 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5607903 (mod 8388608): B = 52922814328594 (mod 79164837199872), clock 43, endpoint 20978682581 + 31381059609 z. -/
def route49 : Chain :=
  ⟨⟨52922814328594, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52922814328594 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5608024 (mod 8388608): B = 52923956227858 (mod 79164837199872), clock 43, endpoint 566436651230 + 847288609443 z. -/
def route50 : Chain :=
  ⟨⟨52923956227858, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52923956227858 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 5608797 (mod 8388608): B = 52931251171090 (mod 79164837199872), clock 43, endpoint 188838242615 + 282429536481 z. -/
def route51 : Chain :=
  ⟨⟨52931251171090, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52931251171090 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 5609130 (mod 8388608): B = 52934393753362 (mod 79164837199872), clock 43, endpoint 62949818045 + 94143178827 z. -/
def route52 : Chain :=
  ⟨⟨52934393753362, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52934393753362 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 5609376 (mod 8388608): B = 52936715300626 (mod 79164837199872), clock 43, endpoint 188857736516 + 282429536481 z. -/
def route53 : Chain :=
  ⟨⟨52936715300626, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52936715300626 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 5609441 (mod 8388608): B = 52937328717586 (mod 79164837199872), clock 43, endpoint 566579774855 + 847288609443 z. -/
def route54 : Chain :=
  ⟨⟨52937328717586, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52937328717586 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 5609711 (mod 8388608): B = 52939876757266 (mod 79164837199872), clock 43, endpoint 20985446153 + 31381059609 z. -/
def route55 : Chain :=
  ⟨⟨52939876757266, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52939876757266 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 5609895 (mod 8388608): B = 52941613199122 (mod 79164837199872), clock 43, endpoint 62958403442 + 94143178827 z. -/
def route56 : Chain :=
  ⟨⟨52941613199122, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52941613199122 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 5610038 (mod 8388608): B = 52942962716434 (mod 79164837199872), clock 43, endpoint 188880024881 + 282429536481 z. -/
def route57 : Chain :=
  ⟨⟨52942962716434, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52942962716434 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 5610294 (mod 8388608): B = 52945378635538 (mod 79164837199872), clock 43, endpoint 188888643947 + 282429536481 z. -/
def route58 : Chain :=
  ⟨⟨52945378635538, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52945378635538 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 5610363 (mod 8388608): B = 52946029801234 (mod 79164837199872), clock 43, endpoint 188890967054 + 282429536481 z. -/
def route59 : Chain :=
  ⟨⟨52946029801234, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52946029801234 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 5610542 (mod 8388608): B = 52947719057170 (mod 79164837199872), clock 43, endpoint 566690980997 + 847288609443 z. -/
def route60 : Chain :=
  ⟨⟨52947719057170, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52947719057170 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 5610968 (mod 8388608): B = 52951739297554 (mod 79164837199872), clock 43, endpoint 20990148482 + 31381059609 z. -/
def route61 : Chain :=
  ⟨⟨52951739297554, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52951739297554 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 5611078 (mod 8388608): B = 52952777387794 (mod 79164837199872), clock 43, endpoint 62971679945 + 94143178827 z. -/
def route62 : Chain :=
  ⟨⟨52952777387794, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52952777387794 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 5611250 (mod 8388608): B = 52954400583442 (mod 79164837199872), clock 43, endpoint 566762492306 + 847288609443 z. -/
def route63 : Chain :=
  ⟨⟨52954400583442, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52954400583442 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 5611478 (mod 8388608): B = 52956552261394 (mod 79164837199872), clock 43, endpoint 188928507125 + 282429536481 z. -/
def route64 : Chain :=
  ⟨⟨52956552261394, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52956552261394 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 5611933 (mod 8388608): B = 52960846180114 (mod 79164837199872), clock 43, endpoint 188943826169 + 282429536481 z. -/
def route65 : Chain :=
  ⟨⟨52960846180114, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52960846180114 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 5612079 (mod 8388608): B = 52962224008978 (mod 79164837199872), clock 43, endpoint 20994304637 + 31381059609 z. -/
def route66 : Chain :=
  ⟨⟨52962224008978, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52962224008978 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 5612404 (mod 8388608): B = 52965291093778 (mod 79164837199872), clock 43, endpoint 1700637155093 + 2541865828329 z. -/
def route67 : Chain :=
  ⟨⟨52965291093778, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52965291093778 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 5613407 (mod 8388608): B = 52974756589330 (mod 79164837199872), clock 43, endpoint 188993453129 + 282429536481 z. -/
def route68 : Chain :=
  ⟨⟨52974756589330, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52974756589330 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 5613443 (mod 8388608): B = 52975096327954 (mod 79164837199872), clock 43, endpoint 566983995554 + 847288609443 z. -/
def route69 : Chain :=
  ⟨⟨52975096327954, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52975096327954 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 5613460 (mod 8388608): B = 52975256760082 (mod 79164837199872), clock 43, endpoint 1700957137898 + 2541865828329 z. -/
def route70 : Chain :=
  ⟨⟨52975256760082, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52975256760082 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 5613705 (mod 8388608): B = 52977568870162 (mod 79164837199872), clock 43, endpoint 189003486260 + 282429536481 z. -/
def route71 : Chain :=
  ⟨⟨52977568870162, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52977568870162 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 5613922 (mod 8388608): B = 52979616739090 (mod 79164837199872), clock 43, endpoint 21001199141 + 31381059609 z. -/
def route72 : Chain :=
  ⟨⟨52979616739090, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52979616739090 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 5614237 (mod 8388608): B = 52982589452050 (mod 79164837199872), clock 43, endpoint 21002377529 + 31381059609 z. -/
def route73 : Chain :=
  ⟨⟨52982589452050, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52982589452050 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 5614461 (mod 8388608): B = 52984703381266 (mod 79164837199872), clock 43, endpoint 7001071832 + 10460353203 z. -/
def route74 : Chain :=
  ⟨⟨52984703381266, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52984703381266 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 5615236 (mod 8388608): B = 52992017198866 (mod 79164837199872), clock 43, endpoint 189055032311 + 282429536481 z. -/
def route75 : Chain :=
  ⟨⟨52992017198866, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52992017198866 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 5615604 (mod 8388608): B = 52995490082578 (mod 79164837199872), clock 43, endpoint 63022474073 + 94143178827 z. -/
def route76 : Chain :=
  ⟨⟨52995490082578, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52995490082578 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 5615950 (mod 8388608): B = 52998755348242 (mod 79164837199872), clock 43, endpoint 567237214271 + 847288609443 z. -/
def route77 : Chain :=
  ⟨⟨52998755348242, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52998755348242 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 5616161 (mod 8388608): B = 53000746594066 (mod 79164837199872), clock 43, endpoint 63028725140 + 94143178827 z. -/
def route78 : Chain :=
  ⟨⟨53000746594066, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53000746594066 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 5616228 (mod 8388608): B = 53001378885394 (mod 79164837199872), clock 43, endpoint 567265293569 + 847288609443 z. -/
def route79 : Chain :=
  ⟨⟨53001378885394, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53001378885394 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 5616251 (mod 8388608): B = 53001595940626 (mod 79164837199872), clock 43, endpoint 567267616676 + 847288609443 z. -/
def route80 : Chain :=
  ⟨⟨53001595940626, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53001595940626 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 5616370 (mod 8388608): B = 53002718965522 (mod 79164837199872), clock 43, endpoint 63031070693 + 94143178827 z. -/
def route81 : Chain :=
  ⟨⟨53002718965522, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53002718965522 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 5616573 (mod 8388608): B = 53004634713874 (mod 79164837199872), clock 43, endpoint 21011116304 + 31381059609 z. -/
def route82 : Chain :=
  ⟨⟨53004634713874, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53004634713874 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 5616675 (mod 8388608): B = 53005597306642 (mod 79164837199872), clock 43, endpoint 189103480886 + 282429536481 z. -/
def route83 : Chain :=
  ⟨⟨53005597306642, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53005597306642 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 5617569 (mod 8388608): B = 53014034149138 (mod 79164837199872), clock 43, endpoint 189133580279 + 282429536481 z. -/
def route84 : Chain :=
  ⟨⟨53014034149138, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53014034149138 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 5617607 (mod 8388608): B = 53014392762130 (mod 79164837199872), clock 43, endpoint 189134859671 + 282429536481 z. -/
def route85 : Chain :=
  ⟨⟨53014392762130, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53014392762130 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 5617681 (mod 8388608): B = 53015091113746 (mod 79164837199872), clock 43, endpoint 21015261236 + 31381059609 z. -/
def route86 : Chain :=
  ⟨⟨53015091113746, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53015091113746 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 5617767 (mod 8388608): B = 53015902711570 (mod 79164837199872), clock 43, endpoint 63046748864 + 94143178827 z. -/
def route87 : Chain :=
  ⟨⟨53015902711570, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53015902711570 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 5618299 (mod 8388608): B = 53020923293458 (mod 79164837199872), clock 43, endpoint 1702423422740 + 2541865828329 z. -/
def route88 : Chain :=
  ⟨⟨53020923293458, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53020923293458 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 5618657 (mod 8388608): B = 53024301805330 (mod 79164837199872), clock 43, endpoint 567510633920 + 847288609443 z. -/
def route89 : Chain :=
  ⟨⟨53024301805330, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53024301805330 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 5619015 (mod 8388608): B = 53027680317202 (mod 79164837199872), clock 43, endpoint 63060754844 + 94143178827 z. -/
def route90 : Chain :=
  ⟨⟨53027680317202, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53027680317202 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 5619136 (mod 8388608): B = 53028822216466 (mod 79164837199872), clock 43, endpoint 189186338387 + 282429536481 z. -/
def route91 : Chain :=
  ⟨⟨53028822216466, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53028822216466 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 5619145 (mod 8388608): B = 53028907151122 (mod 79164837199872), clock 43, endpoint 21020737934 + 31381059609 z. -/
def route92 : Chain :=
  ⟨⟨53028907151122, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53028907151122 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 5619303 (mod 8388608): B = 53030398226194 (mod 79164837199872), clock 43, endpoint 21021329000 + 31381059609 z. -/
def route93 : Chain :=
  ⟨⟨53030398226194, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53030398226194 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 5619329 (mod 8388608): B = 53030643592978 (mod 79164837199872), clock 43, endpoint 63064278785 + 94143178827 z. -/
def route94 : Chain :=
  ⟨⟨53030643592978, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53030643592978 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 5619553 (mod 8388608): B = 53032757522194 (mod 79164837199872), clock 43, endpoint 1702803402326 + 2541865828329 z. -/
def route95 : Chain :=
  ⟨⟨53032757522194, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53032757522194 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 5619728 (mod 8388608): B = 53034409029394 (mod 79164837199872), clock 43, endpoint 567618809924 + 847288609443 z. -/
def route96 : Chain :=
  ⟨⟨53034409029394, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53034409029394 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 5621001 (mod 8388608): B = 53046422564626 (mod 79164837199872), clock 43, endpoint 63083043209 + 94143178827 z. -/
def route97 : Chain :=
  ⟨⟨53046422564626, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53046422564626 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 5621198 (mod 8388608): B = 53048281689874 (mod 79164837199872), clock 43, endpoint 21028418030 + 31381059609 z. -/
def route98 : Chain :=
  ⟨⟨53048281689874, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53048281689874 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 5621294 (mod 8388608): B = 53049187659538 (mod 79164837199872), clock 43, endpoint 189258994415 + 282429536481 z. -/
def route99 : Chain :=
  ⟨⟨53049187659538, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53049187659538 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 5621481 (mod 8388608): B = 53050952412946 (mod 79164837199872), clock 43, endpoint 21029476709 + 31381059609 z. -/
def route100 : Chain :=
  ⟨⟨53050952412946, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53050952412946 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 5622350 (mod 8388608): B = 53059153325842 (mod 79164837199872), clock 43, endpoint 21032727563 + 31381059609 z. -/
def route101 : Chain :=
  ⟨⟨53059153325842, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53059153325842 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 5622395 (mod 8388608): B = 53059577999122 (mod 79164837199872), clock 43, endpoint 1703664568163 + 2541865828329 z. -/
def route102 : Chain :=
  ⟨⟨53059577999122, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53059577999122 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 5622558 (mod 8388608): B = 53061116260114 (mod 79164837199872), clock 43, endpoint 189301551050 + 282429536481 z. -/
def route103 : Chain :=
  ⟨⟨53061116260114, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53061116260114 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 5622593 (mod 8388608): B = 53061446561554 (mod 79164837199872), clock 43, endpoint 189302729438 + 282429536481 z. -/
def route104 : Chain :=
  ⟨⟨53061446561554, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53061446561554 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 5622894 (mod 8388608): B = 53064287153938 (mod 79164837199872), clock 43, endpoint 1703815772159 + 2541865828329 z. -/
def route105 : Chain :=
  ⟨⟨53064287153938, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53064287153938 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 5623229 (mod 8388608): B = 53067448610578 (mod 79164837199872), clock 43, endpoint 63108047477 + 94143178827 z. -/
def route106 : Chain :=
  ⟨⟨53067448610578, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53067448610578 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 5623369 (mod 8388608): B = 53068769816338 (mod 79164837199872), clock 43, endpoint 63109618661 + 94143178827 z. -/
def route107 : Chain :=
  ⟨⟨53068769816338, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53068769816338 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 5623696 (mod 8388608): B = 53071855775506 (mod 79164837199872), clock 43, endpoint 189339865490 + 282429536481 z. -/
def route108 : Chain :=
  ⟨⟨53071855775506, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53071855775506 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 5623854 (mod 8388608): B = 53073346850578 (mod 79164837199872), clock 43, endpoint 63115061690 + 94143178827 z. -/
def route109 : Chain :=
  ⟨⟨53073346850578, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53073346850578 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 5624072 (mod 8388608): B = 53075404156690 (mod 79164837199872), clock 43, endpoint 568057574225 + 847288609443 z. -/
def route110 : Chain :=
  ⟨⟨53075404156690, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53075404156690 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 5624299 (mod 8388608): B = 53077546397458 (mod 79164837199872), clock 43, endpoint 189360167429 + 282429536481 z. -/
def route111 : Chain :=
  ⟨⟨53077546397458, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53077546397458 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 5625003 (mod 8388608): B = 53084190174994 (mod 79164837199872), clock 43, endpoint 63127956620 + 94143178827 z. -/
def route112 : Chain :=
  ⟨⟨53084190174994, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53084190174994 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 5625409 (mod 8388608): B = 53088021671698 (mod 79164837199872), clock 43, endpoint 21044171018 + 31381059609 z. -/
def route113 : Chain :=
  ⟨⟨53088021671698, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53088021671698 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 5625476 (mod 8388608): B = 53088653963026 (mod 79164837199872), clock 43, endpoint 568199384786 + 847288609443 z. -/
def route114 : Chain :=
  ⟨⟨53088653963026, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53088653963026 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 5626248 (mod 8388608): B = 53095939469074 (mod 79164837199872), clock 43, endpoint 189425786798 + 282429536481 z. -/
def route115 : Chain :=
  ⟨⟨53095939469074, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53095939469074 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 5626281 (mod 8388608): B = 53096250896146 (mod 79164837199872), clock 43, endpoint 21047433095 + 31381059609 z. -/
def route116 : Chain :=
  ⟨⟨53096250896146, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53096250896146 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 5626416 (mod 8388608): B = 53097524915986 (mod 79164837199872), clock 43, endpoint 568294329179 + 847288609443 z. -/
def route117 : Chain :=
  ⟨⟨53097524915986, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53097524915986 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 5627185 (mod 8388608): B = 53104782110482 (mod 79164837199872), clock 43, endpoint 21050814881 + 31381059609 z. -/
def route118 : Chain :=
  ⟨⟨53104782110482, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53104782110482 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 5627188 (mod 8388608): B = 53104810422034 (mod 79164837199872), clock 43, endpoint 189457434929 + 282429536481 z. -/
def route119 : Chain :=
  ⟨⟨53104810422034, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53104810422034 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 5627258 (mod 8388608): B = 53105471024914 (mod 79164837199872), clock 43, endpoint 21051087968 + 31381059609 z. -/
def route120 : Chain :=
  ⟨⟨53105471024914, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53105471024914 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 5627647 (mod 8388608): B = 53109142089490 (mod 79164837199872), clock 43, endpoint 568418665934 + 847288609443 z. -/
def route121 : Chain :=
  ⟨⟨53109142089490, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53109142089490 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 5627777 (mod 8388608): B = 53110368923410 (mod 79164837199872), clock 43, endpoint 21053029502 + 31381059609 z. -/
def route122 : Chain :=
  ⟨⟨53110368923410, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53110368923410 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 5628314 (mod 8388608): B = 53115436691218 (mod 79164837199872), clock 43, endpoint 189495345350 + 282429536481 z. -/
def route123 : Chain :=
  ⟨⟨53115436691218, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53115436691218 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 5628395 (mod 8388608): B = 53116201103122 (mod 79164837199872), clock 43, endpoint 1705482652286 + 2541865828329 z. -/
def route124 : Chain :=
  ⟨⟨53116201103122, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53116201103122 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 5628430 (mod 8388608): B = 53116531404562 (mod 79164837199872), clock 43, endpoint 189499250864 + 282429536481 z. -/
def route125 : Chain :=
  ⟨⟨53116531404562, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53116531404562 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 5628859 (mod 8388608): B = 53120579956498 (mod 79164837199872), clock 43, endpoint 189513694532 + 282429536481 z. -/
def route126 : Chain :=
  ⟨⟨53120579956498, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53120579956498 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 5629407 (mod 8388608): B = 53125751533330 (mod 79164837199872), clock 43, endpoint 189532144721 + 282429536481 z. -/
def route127 : Chain :=
  ⟨⟨53125751533330, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53125751533330 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 5629424 (mod 8388608): B = 53125911965458 (mod 79164837199872), clock 43, endpoint 63177572360 + 94143178827 z. -/
def route128 : Chain :=
  ⟨⟨53125911965458, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53125911965458 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 5629737 (mod 8388608): B = 53128865804050 (mod 79164837199872), clock 43, endpoint 63181085078 + 94143178827 z. -/
def route129 : Chain :=
  ⟨⟨53128865804050, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53128865804050 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 5629963 (mod 8388608): B = 53130998607634 (mod 79164837199872), clock 43, endpoint 189550864253 + 282429536481 z. -/
def route130 : Chain :=
  ⟨⟨53130998607634, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53130998607634 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 5630016 (mod 8388608): B = 53131498778386 (mod 79164837199872), clock 43, endpoint 63184216223 + 94143178827 z. -/
def route131 : Chain :=
  ⟨⟨53131498778386, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53131498778386 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 5630195 (mod 8388608): B = 53133188034322 (mod 79164837199872), clock 43, endpoint 568676025839 + 847288609443 z. -/
def route132 : Chain :=
  ⟨⟨53133188034322, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53133188034322 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 5630268 (mod 8388608): B = 53133876948754 (mod 79164837199872), clock 43, endpoint 568683399179 + 847288609443 z. -/
def route133 : Chain :=
  ⟨⟨53133876948754, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53133876948754 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 5630352 (mod 8388608): B = 53134669672210 (mod 79164837199872), clock 43, endpoint 21062662355 + 31381059609 z. -/
def route134 : Chain :=
  ⟨⟨53134669672210, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53134669672210 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 5630448 (mod 8388608): B = 53135575641874 (mod 79164837199872), clock 43, endpoint 15354942660560 + 22876792454961 z. -/
def route135 : Chain :=
  ⟨⟨53135575641874, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53135575641874 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 5630486 (mod 8388608): B = 53135934254866 (mod 79164837199872), clock 43, endpoint 189568472735 + 282429536481 z. -/
def route136 : Chain :=
  ⟨⟨53135934254866, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53135934254866 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 5630640 (mod 8388608): B = 53137387581202 (mod 79164837199872), clock 43, endpoint 568720972919 + 847288609443 z. -/
def route137 : Chain :=
  ⟨⟨53137387581202, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53137387581202 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 5630867 (mod 8388608): B = 53139529821970 (mod 79164837199872), clock 43, endpoint 189581300327 + 282429536481 z. -/
def route138 : Chain :=
  ⟨⟨53139529821970, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53139529821970 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 5631180 (mod 8388608): B = 53142483660562 (mod 79164837199872), clock 43, endpoint 189591838481 + 282429536481 z. -/
def route139 : Chain :=
  ⟨⟨53142483660562, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53142483660562 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 5631619 (mod 8388608): B = 53146626584338 (mod 79164837199872), clock 43, endpoint 63202206278 + 94143178827 z. -/
def route140 : Chain :=
  ⟨⟨53146626584338, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53146626584338 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 5631687 (mod 8388608): B = 53147268312850 (mod 79164837199872), clock 43, endpoint 63202969424 + 94143178827 z. -/
def route141 : Chain :=
  ⟨⟨53147268312850, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53147268312850 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 5633222 (mod 8388608): B = 53161754390290 (mod 79164837199872), clock 43, endpoint 189660588995 + 282429536481 z. -/
def route142 : Chain :=
  ⟨⟨53161754390290, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53161754390290 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 5633359 (mod 8388608): B = 53163047284498 (mod 79164837199872), clock 43, endpoint 21073911284 + 31381059609 z. -/
def route143 : Chain :=
  ⟨⟨53163047284498, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53163047284498 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 5633724 (mod 8388608): B = 53166491856658 (mod 79164837199872), clock 43, endpoint 1707097413989 + 2541865828329 z. -/
def route144 : Chain :=
  ⟨⟨53166491856658, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53166491856658 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 5633880 (mod 8388608): B = 53167964057362 (mod 79164837199872), clock 43, endpoint 63227580896 + 94143178827 z. -/
def route145 : Chain :=
  ⟨⟨53167964057362, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53167964057362 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 5633940 (mod 8388608): B = 53168530288402 (mod 79164837199872), clock 43, endpoint 569054288339 + 847288609443 z. -/
def route146 : Chain :=
  ⟨⟨53168530288402, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53168530288402 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 5633947 (mod 8388608): B = 53168596348690 (mod 79164837199872), clock 43, endpoint 569054995373 + 847288609443 z. -/
def route147 : Chain :=
  ⟨⟨53168596348690, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53168596348690 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 5634174 (mod 8388608): B = 53170738589458 (mod 79164837199872), clock 43, endpoint 189692641145 + 282429536481 z. -/
def route148 : Chain :=
  ⟨⟨53170738589458, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53170738589458 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 5634209 (mod 8388608): B = 53171068890898 (mod 79164837199872), clock 43, endpoint 189693819533 + 282429536481 z. -/
def route149 : Chain :=
  ⟨⟨53171068890898, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53171068890898 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 5634264 (mod 8388608): B = 53171587936018 (mod 79164837199872), clock 43, endpoint 63231890429 + 94143178827 z. -/
def route150 : Chain :=
  ⟨⟨53171587936018, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53171587936018 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 5634608 (mod 8388608): B = 53174834327314 (mod 79164837199872), clock 43, endpoint 5122095835151 + 7625597484987 z. -/
def route151 : Chain :=
  ⟨⟨53174834327314, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53174834327314 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 5634744 (mod 8388608): B = 53176117784338 (mod 79164837199872), clock 43, endpoint 21079092449 + 31381059609 z. -/
def route152 : Chain :=
  ⟨⟨53176117784338, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53176117784338 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 5634767 (mod 8388608): B = 53176334839570 (mod 79164837199872), clock 43, endpoint 189712606403 + 282429536481 z. -/
def route153 : Chain :=
  ⟨⟨53176334839570, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53176334839570 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 5634902 (mod 8388608): B = 53177608859410 (mod 79164837199872), clock 43, endpoint 569151454835 + 847288609443 z. -/
def route154 : Chain :=
  ⟨⟨53177608859410, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53177608859410 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 5635241 (mod 8388608): B = 53180808064786 (mod 79164837199872), clock 43, endpoint 63242855048 + 94143178827 z. -/
def route155 : Chain :=
  ⟨⟨53180808064786, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53180808064786 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 5635481 (mod 8388608): B = 53183072988946 (mod 79164837199872), clock 43, endpoint 63245548505 + 94143178827 z. -/
def route156 : Chain :=
  ⟨⟨53183072988946, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53183072988946 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 5635922 (mod 8388608): B = 53187234787090 (mod 79164837199872), clock 43, endpoint 21083499245 + 31381059609 z. -/
def route157 : Chain :=
  ⟨⟨53187234787090, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53187234787090 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 5635967 (mod 8388608): B = 53187659460370 (mod 79164837199872), clock 43, endpoint 569259024815 + 847288609443 z. -/
def route158 : Chain :=
  ⟨⟨53187659460370, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53187659460370 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 5636256 (mod 8388608): B = 53190386806546 (mod 79164837199872), clock 43, endpoint 569288215163 + 847288609443 z. -/
def route159 : Chain :=
  ⟨⟨53190386806546, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53190386806546 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 5636576 (mod 8388608): B = 53193406705426 (mod 79164837199872), clock 43, endpoint 189773512220 + 282429536481 z. -/
def route160 : Chain :=
  ⟨⟨53193406705426, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53193406705426 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 5637340 (mod 8388608): B = 53200616714002 (mod 79164837199872), clock 43, endpoint 569397704228 + 847288609443 z. -/
def route161 : Chain :=
  ⟨⟨53200616714002, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53200616714002 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 5637455 (mod 8388608): B = 53201701990162 (mod 79164837199872), clock 43, endpoint 7029744689 + 10460353203 z. -/
def route162 : Chain :=
  ⟨⟨53201701990162, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53201701990162 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 5638637 (mod 8388608): B = 53212856741650 (mod 79164837199872), clock 43, endpoint 21093655826 + 31381059609 z. -/
def route163 : Chain :=
  ⟨⟨53212856741650, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53212856741650 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 5638882 (mod 8388608): B = 53215168851730 (mod 79164837199872), clock 43, endpoint 21094572350 + 31381059609 z. -/
def route164 : Chain :=
  ⟨⟨53215168851730, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53215168851730 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 5638895 (mod 8388608): B = 53215291535122 (mod 79164837199872), clock 43, endpoint 63283862945 + 94143178827 z. -/
def route165 : Chain :=
  ⟨⟨53215291535122, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53215291535122 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 5639051 (mod 8388608): B = 53216763735826 (mod 79164837199872), clock 43, endpoint 189856841078 + 282429536481 z. -/
def route166 : Chain :=
  ⟨⟨53216763735826, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53216763735826 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 5639134 (mod 8388608): B = 53217547022098 (mod 79164837199872), clock 43, endpoint 569578906613 + 847288609443 z. -/
def route167 : Chain :=
  ⟨⟨53217547022098, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53217547022098 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 5639167 (mod 8388608): B = 53217858449170 (mod 79164837199872), clock 43, endpoint 189860746589 + 282429536481 z. -/
def route168 : Chain :=
  ⟨⟨53217858449170, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53217858449170 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 5639744 (mod 8388608): B = 53223303704338 (mod 79164837199872), clock 43, endpoint 189880173155 + 282429536481 z. -/
def route169 : Chain :=
  ⟨⟨53223303704338, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53223303704338 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 5639786 (mod 8388608): B = 53223700066066 (mod 79164837199872), clock 43, endpoint 21097954136 + 31381059609 z. -/
def route170 : Chain :=
  ⟨⟨53223700066066, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53223700066066 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 5640171 (mod 8388608): B = 53227333381906 (mod 79164837199872), clock 43, endpoint 21099394388 + 31381059609 z. -/
def route171 : Chain :=
  ⟨⟨53227333381906, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53227333381906 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 5640306 (mod 8388608): B = 53228607401746 (mod 79164837199872), clock 43, endpoint 569697284090 + 847288609443 z. -/
def route172 : Chain :=
  ⟨⟨53228607401746, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53228607401746 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 5640559 (mod 8388608): B = 53230995009298 (mod 79164837199872), clock 43, endpoint 21100845863 + 31381059609 z. -/
def route173 : Chain :=
  ⟨⟨53230995009298, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53230995009298 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 5640626 (mod 8388608): B = 53231627300626 (mod 79164837199872), clock 43, endpoint 21101096504 + 31381059609 z. -/
def route174 : Chain :=
  ⟨⟨53231627300626, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53231627300626 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 5640823 (mod 8388608): B = 53233486425874 (mod 79164837199872), clock 43, endpoint 189916501169 + 282429536481 z. -/
def route175 : Chain :=
  ⟨⟨53233486425874, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53233486425874 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 5640892 (mod 8388608): B = 53234137591570 (mod 79164837199872), clock 43, endpoint 189918824276 + 282429536481 z. -/
def route176 : Chain :=
  ⟨⟨53234137591570, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53234137591570 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 5640935 (mod 8388608): B = 53234543390482 (mod 79164837199872), clock 43, endpoint 21102252446 + 31381059609 z. -/
def route177 : Chain :=
  ⟨⟨53234543390482, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53234543390482 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 5641426 (mod 8388608): B = 53239177047826 (mod 79164837199872), clock 43, endpoint 189936803108 + 282429536481 z. -/
def route178 : Chain :=
  ⟨⟨53239177047826, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53239177047826 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 5641710 (mod 8388608): B = 53241857208082 (mod 79164837199872), clock 43, endpoint 569839094651 + 847288609443 z. -/
def route179 : Chain :=
  ⟨⟨53241857208082, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53241857208082 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 5641938 (mod 8388608): B = 53244008886034 (mod 79164837199872), clock 43, endpoint 189954041240 + 282429536481 z. -/
def route180 : Chain :=
  ⟨⟨53244008886034, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53244008886034 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 5642192 (mod 8388608): B = 53246405930770 (mod 79164837199872), clock 43, endpoint 189962592968 + 282429536481 z. -/
def route181 : Chain :=
  ⟨⟨53246405930770, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53246405930770 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 5643314 (mod 8388608): B = 53256994451218 (mod 79164837199872), clock 43, endpoint 63333456239 + 94143178827 z. -/
def route182 : Chain :=
  ⟨⟨53256994451218, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53256994451218 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 5643375 (mod 8388608): B = 53257570119442 (mod 79164837199872), clock 43, endpoint 7037126759 + 10460353203 z. -/
def route183 : Chain :=
  ⟨⟨53257570119442, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53257570119442 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 5643803 (mod 8388608): B = 53261609234194 (mod 79164837199872), clock 43, endpoint 63338944160 + 94143178827 z. -/
def route184 : Chain :=
  ⟨⟨53261609234194, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53261609234194 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 5643886 (mod 8388608): B = 53262392520466 (mod 79164837199872), clock 43, endpoint 190019626940 + 282429536481 z. -/
def route185 : Chain :=
  ⟨⟨53262392520466, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53262392520466 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 5644176 (mod 8388608): B = 53265129303826 (mod 79164837199872), clock 43, endpoint 190029390725 + 282429536481 z. -/
def route186 : Chain :=
  ⟨⟨53265129303826, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53265129303826 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 5644290 (mod 8388608): B = 53266205142802 (mod 79164837199872), clock 43, endpoint 63344409635 + 94143178827 z. -/
def route187 : Chain :=
  ⟨⟨53266205142802, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53266205142802 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 5644742 (mod 8388608): B = 53270470749970 (mod 79164837199872), clock 43, endpoint 63349482314 + 94143178827 z. -/
def route188 : Chain :=
  ⟨⟨53270470749970, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53270470749970 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 5645243 (mod 8388608): B = 53275198779154 (mod 79164837199872), clock 43, endpoint 1710587832482 + 2541865828329 z. -/
def route189 : Chain :=
  ⟨⟨53275198779154, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53275198779154 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 5645406 (mod 8388608): B = 53276737040146 (mod 79164837199872), clock 43, endpoint 190070802641 + 282429536481 z. -/
def route190 : Chain :=
  ⟨⟨53276737040146, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53276737040146 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 5645566 (mod 8388608): B = 53278246989586 (mod 79164837199872), clock 43, endpoint 570228568670 + 847288609443 z. -/
def route191 : Chain :=
  ⟨⟨53278246989586, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53278246989586 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 5645576 (mod 8388608): B = 53278341361426 (mod 79164837199872), clock 43, endpoint 63358842080 + 94143178827 z. -/
def route192 : Chain :=
  ⟨⟨53278341361426, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53278341361426 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 5645993 (mod 8388608): B = 53282276667154 (mod 79164837199872), clock 43, endpoint 570271697669 + 847288609443 z. -/
def route193 : Chain :=
  ⟨⟨53282276667154, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53282276667154 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 5646168 (mod 8388608): B = 53283928174354 (mod 79164837199872), clock 43, endpoint 63365485943 + 94143178827 z. -/
def route194 : Chain :=
  ⟨⟨53283928174354, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53283928174354 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 5646239 (mod 8388608): B = 53284598214418 (mod 79164837199872), clock 43, endpoint 7040698085 + 10460353203 z. -/
def route195 : Chain :=
  ⟨⟨53284598214418, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53284598214418 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 5646531 (mod 8388608): B = 53287353872146 (mod 79164837199872), clock 43, endpoint 1710978114539 + 2541865828329 z. -/
def route196 : Chain :=
  ⟨⟨53287353872146, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53287353872146 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 5646658 (mod 8388608): B = 53288552394514 (mod 79164837199872), clock 43, endpoint 63370985087 + 94143178827 z. -/
def route197 : Chain :=
  ⟨⟨53288552394514, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53288552394514 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 5646994 (mod 8388608): B = 53291723288338 (mod 79164837199872), clock 43, endpoint 7041639548 + 10460353203 z. -/
def route198 : Chain :=
  ⟨⟨53291723288338, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53291723288338 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 5647171 (mod 8388608): B = 53293393669906 (mod 79164837199872), clock 43, endpoint 570390681170 + 847288609443 z. -/
def route199 : Chain :=
  ⟨⟨53293393669906, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53293393669906 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 5647630 (mod 8388608): B = 53297725337362 (mod 79164837199872), clock 43, endpoint 63381893591 + 94143178827 z. -/
def route200 : Chain :=
  ⟨⟨53297725337362, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53297725337362 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 5647676 (mod 8388608): B = 53298159447826 (mod 79164837199872), clock 43, endpoint 1711325065589 + 2541865828329 z. -/
def route201 : Chain :=
  ⟨⟨53298159447826, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53298159447826 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 5647735 (mod 8388608): B = 53298716241682 (mod 79164837199872), clock 43, endpoint 63383071979 + 94143178827 z. -/
def route202 : Chain :=
  ⟨⟨53298716241682, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53298716241682 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 5647805 (mod 8388608): B = 53299376844562 (mod 79164837199872), clock 43, endpoint 63383857571 + 94143178827 z. -/
def route203 : Chain :=
  ⟨⟨53299376844562, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53299376844562 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 5647848 (mod 8388608): B = 53299782643474 (mod 79164837199872), clock 43, endpoint 570459061334 + 847288609443 z. -/
def route204 : Chain :=
  ⟨⟨53299782643474, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53299782643474 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 5648257 (mod 8388608): B = 53303642451730 (mod 79164837199872), clock 43, endpoint 63388930250 + 94143178827 z. -/
def route205 : Chain :=
  ⟨⟨53303642451730, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53303642451730 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 5648324 (mod 8388608): B = 53304274743058 (mod 79164837199872), clock 43, endpoint 570507139559 + 847288609443 z. -/
def route206 : Chain :=
  ⟨⟨53304274743058, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53304274743058 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 5649230 (mod 8388608): B = 53312824831762 (mod 79164837199872), clock 43, endpoint 570598649795 + 847288609443 z. -/
def route207 : Chain :=
  ⟨⟨53312824831762, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53312824831762 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 5649270 (mod 8388608): B = 53313202319122 (mod 79164837199872), clock 43, endpoint 190200896660 + 282429536481 z. -/
def route208 : Chain :=
  ⟨⟨53313202319122, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53313202319122 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 5649335 (mod 8388608): B = 53313815736082 (mod 79164837199872), clock 43, endpoint 570609255287 + 847288609443 z. -/
def route209 : Chain :=
  ⟨⟨53313815736082, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53313815736082 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 5649417 (mod 8388608): B = 53314589585170 (mod 79164837199872), clock 43, endpoint 63401948630 + 94143178827 z. -/
def route210 : Chain :=
  ⟨⟨53314589585170, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53314589585170 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 5649524 (mod 8388608): B = 53315599363858 (mod 79164837199872), clock 43, endpoint 570628345166 + 847288609443 z. -/
def route211 : Chain :=
  ⟨⟨53315599363858, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53315599363858 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 5649827 (mod 8388608): B = 53318458830610 (mod 79164837199872), clock 43, endpoint 190219649861 + 282429536481 z. -/
def route212 : Chain :=
  ⟨⟨53318458830610, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53318458830610 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 5649854 (mod 8388608): B = 53318713634578 (mod 79164837199872), clock 43, endpoint 190220558903 + 282429536481 z. -/
def route213 : Chain :=
  ⟨⟨53318713634578, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53318713634578 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 5649920 (mod 8388608): B = 53319336488722 (mod 79164837199872), clock 43, endpoint 190222781006 + 282429536481 z. -/
def route214 : Chain :=
  ⟨⟨53319336488722, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53319336488722 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 5650014 (mod 8388608): B = 53320223584018 (mod 79164837199872), clock 43, endpoint 570677837456 + 847288609443 z. -/
def route215 : Chain :=
  ⟨⟨53320223584018, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53320223584018 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 5650627 (mod 8388608): B = 53326008577810 (mod 79164837199872), clock 43, endpoint 1712219259962 + 2541865828329 z. -/
def route216 : Chain :=
  ⟨⟨53326008577810, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53326008577810 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 5650675 (mod 8388608): B = 53326461562642 (mod 79164837199872), clock 43, endpoint 190248200516 + 282429536481 z. -/
def route217 : Chain :=
  ⟨⟨53326461562642, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53326461562642 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 5650686 (mod 8388608): B = 53326565371666 (mod 79164837199872), clock 43, endpoint 190248570866 + 282429536481 z. -/
def route218 : Chain :=
  ⟨⟨53326565371666, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53326565371666 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 5651336 (mod 8388608): B = 53332699541266 (mod 79164837199872), clock 43, endpoint 190270455212 + 282429536481 z. -/
def route219 : Chain :=
  ⟨⟨53332699541266, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53332699541266 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 5651666 (mod 8388608): B = 53335813811986 (mod 79164837199872), clock 43, endpoint 570844697177 + 847288609443 z. -/
def route220 : Chain :=
  ⟨⟨53335813811986, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53335813811986 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 5651951 (mod 8388608): B = 53338503409426 (mod 79164837199872), clock 43, endpoint 63430387058 + 94143178827 z. -/
def route221 : Chain :=
  ⟨⟨53338503409426, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53338503409426 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 5653235 (mod 8388608): B = 53350620753682 (mod 79164837199872), clock 43, endpoint 63444797057 + 94143178827 z. -/
def route222 : Chain :=
  ⟨⟨53350620753682, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53350620753682 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 5653619 (mod 8388608): B = 53354244632338 (mod 79164837199872), clock 43, endpoint 63449106590 + 94143178827 z. -/
def route223 : Chain :=
  ⟨⟨53354244632338, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53354244632338 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 5654090 (mod 8388608): B = 53358689546002 (mod 79164837199872), clock 43, endpoint 190363177505 + 282429536481 z. -/
def route224 : Chain :=
  ⟨⟨53358689546002, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53358689546002 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 5654176 (mod 8388608): B = 53359501143826 (mod 79164837199872), clock 43, endpoint 63455357657 + 94143178827 z. -/
def route225 : Chain :=
  ⟨⟨53359501143826, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53359501143826 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 5654416 (mod 8388608): B = 53361766067986 (mod 79164837199872), clock 43, endpoint 571122460028 + 847288609443 z. -/
def route226 : Chain :=
  ⟨⟨53361766067986, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53361766067986 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 5655358 (mod 8388608): B = 53370655895314 (mod 79164837199872), clock 43, endpoint 63468622937 + 94143178827 z. -/
def route227 : Chain :=
  ⟨⟨53370655895314, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53370655895314 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 5655407 (mod 8388608): B = 53371118317330 (mod 79164837199872), clock 43, endpoint 63469172855 + 94143178827 z. -/
def route228 : Chain :=
  ⟨⟨53371118317330, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53371118317330 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 5655723 (mod 8388608): B = 53374100467474 (mod 79164837199872), clock 43, endpoint 190418157713 + 282429536481 z. -/
def route229 : Chain :=
  ⟨⟨53374100467474, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53374100467474 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 5655882 (mod 8388608): B = 53375600979730 (mod 79164837199872), clock 43, endpoint 63474503654 + 94143178827 z. -/
def route230 : Chain :=
  ⟨⟨53375600979730, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53375600979730 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 5655984 (mod 8388608): B = 53376563572498 (mod 79164837199872), clock 43, endpoint 1713842506064 + 2541865828329 z. -/
def route231 : Chain :=
  ⟨⟨53376563572498, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53376563572498 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 5656009 (mod 8388608): B = 53376799502098 (mod 79164837199872), clock 43, endpoint 21158642981 + 31381059609 z. -/
def route232 : Chain :=
  ⟨⟨53376799502098, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53376799502098 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 5656349 (mod 8388608): B = 53380008144658 (mod 79164837199872), clock 43, endpoint 190439234021 + 282429536481 z. -/
def route233 : Chain :=
  ⟨⟨53380008144658, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53380008144658 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 5656644 (mod 8388608): B = 53382792113938 (mod 79164837199872), clock 43, endpoint 571347498440 + 847288609443 z. -/
def route234 : Chain :=
  ⟨⟨53382792113938, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53382792113938 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 5656671 (mod 8388608): B = 53383046917906 (mod 79164837199872), clock 43, endpoint 21161119466 + 31381059609 z. -/
def route235 : Chain :=
  ⟨⟨53383046917906, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53383046917906 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 5656795 (mod 8388608): B = 53384217128722 (mod 79164837199872), clock 43, endpoint 571362750146 + 847288609443 z. -/
def route236 : Chain :=
  ⟨⟨53384217128722, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53384217128722 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 5656879 (mod 8388608): B = 53385009852178 (mod 79164837199872), clock 43, endpoint 21161897576 + 31381059609 z. -/
def route237 : Chain :=
  ⟨⟨53385009852178, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53385009852178 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 5657343 (mod 8388608): B = 53389388705554 (mod 79164837199872), clock 43, endpoint 63490900079 + 94143178827 z. -/
def route238 : Chain :=
  ⟨⟨53389388705554, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53389388705554 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 5657760 (mod 8388608): B = 53393324011282 (mod 79164837199872), clock 43, endpoint 63495579962 + 94143178827 z. -/
def route239 : Chain :=
  ⟨⟨53393324011282, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53393324011282 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 5657784 (mod 8388608): B = 53393550503698 (mod 79164837199872), clock 43, endpoint 7055094368 + 10460353203 z. -/
def route240 : Chain :=
  ⟨⟨53393550503698, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53393550503698 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 5657822 (mod 8388608): B = 53393909116690 (mod 79164837199872), clock 43, endpoint 190488827315 + 282429536481 z. -/
def route241 : Chain :=
  ⟨⟨53393909116690, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53393909116690 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 5658301 (mod 8388608): B = 53398429527826 (mod 79164837199872), clock 43, endpoint 190504954397 + 282429536481 z. -/
def route242 : Chain :=
  ⟨⟨53398429527826, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53398429527826 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 5658308 (mod 8388608): B = 53398495588114 (mod 79164837199872), clock 43, endpoint 571515570215 + 847288609443 z. -/
def route243 : Chain :=
  ⟨⟨53398495588114, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53398495588114 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 5658352 (mod 8388608): B = 53398910824210 (mod 79164837199872), clock 43, endpoint 63502223825 + 94143178827 z. -/
def route244 : Chain :=
  ⟨⟨53398910824210, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53398910824210 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 5658387 (mod 8388608): B = 53399241125650 (mod 79164837199872), clock 43, endpoint 63502616621 + 94143178827 z. -/
def route245 : Chain :=
  ⟨⟨53399241125650, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53399241125650 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 5658578 (mod 8388608): B = 53401043627794 (mod 79164837199872), clock 43, endpoint 190514280494 + 282429536481 z. -/
def route246 : Chain :=
  ⟨⟨53401043627794, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53401043627794 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 5658633 (mod 8388608): B = 53401562672914 (mod 79164837199872), clock 43, endpoint 7056153047 + 10460353203 z. -/
def route247 : Chain :=
  ⟨⟨53401562672914, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53401562672914 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 5658671 (mod 8388608): B = 53401921285906 (mod 79164837199872), clock 43, endpoint 7056200432 + 10460353203 z. -/
def route248 : Chain :=
  ⟨⟨53401921285906, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53401921285906 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 5658934 (mod 8388608): B = 53404403265298 (mod 79164837199872), clock 43, endpoint 21169585154 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨53404403265298, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53404403265298 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 5659561 (mod 8388608): B = 53410320379666 (mod 79164837199872), clock 43, endpoint 21171930707 + 31381059609 z. -/
def route250 : Chain :=
  ⟨⟨53410320379666, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53410320379666 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 5660023 (mod 8388608): B = 53414680358674 (mod 79164837199872), clock 43, endpoint 63520977026 + 94143178827 z. -/
def route251 : Chain :=
  ⟨⟨53414680358674, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53414680358674 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 5660250 (mod 8388608): B = 53416822599442 (mod 79164837199872), clock 43, endpoint 571711721291 + 847288609443 z. -/
def route252 : Chain :=
  ⟨⟨53416822599442, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53416822599442 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 5660429 (mod 8388608): B = 53418511855378 (mod 79164837199872), clock 43, endpoint 7058392607 + 10460353203 z. -/
def route253 : Chain :=
  ⟨⟨53418511855378, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53418511855378 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 5660946 (mod 8388608): B = 53423390879506 (mod 79164837199872), clock 43, endpoint 190594006850 + 282429536481 z. -/
def route254 : Chain :=
  ⟨⟨53423390879506, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53423390879506 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 5661454 (mod 8388608): B = 53428184968978 (mod 79164837199872), clock 43, endpoint 190611110306 + 282429536481 z. -/
def route255 : Chain :=
  ⟨⟨53428184968978, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53428184968978 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 5661686 (mod 8388608): B = 53430374395666 (mod 79164837199872), clock 43, endpoint 190618921334 + 282429536481 z. -/
def route256 : Chain :=
  ⟨⟨53430374395666, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53430374395666 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 5661729 (mod 8388608): B = 53430780194578 (mod 79164837199872), clock 43, endpoint 63540123023 + 94143178827 z. -/
def route257 : Chain :=
  ⟨⟨53430780194578, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53430780194578 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 5661919 (mod 8388608): B = 53432573259538 (mod 79164837199872), clock 43, endpoint 190626766031 + 282429536481 z. -/
def route258 : Chain :=
  ⟨⟨53432573259538, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53432573259538 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 5662020 (mod 8388608): B = 53433526415122 (mod 79164837199872), clock 43, endpoint 571890499562 + 847288609443 z. -/
def route259 : Chain :=
  ⟨⟨53433526415122, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53433526415122 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 5662130 (mod 8388608): B = 53434564505362 (mod 79164837199872), clock 43, endpoint 190633870028 + 282429536481 z. -/
def route260 : Chain :=
  ⟨⟨53434564505362, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53434564505362 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 5662287 (mod 8388608): B = 53436046143250 (mod 79164837199872), clock 43, endpoint 63546385313 + 94143178827 z. -/
def route261 : Chain :=
  ⟨⟨53436046143250, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53436046143250 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 5662524 (mod 8388608): B = 53438282755858 (mod 79164837199872), clock 43, endpoint 571941405917 + 847288609443 z. -/
def route262 : Chain :=
  ⟨⟨53438282755858, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53438282755858 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 5662843 (mod 8388608): B = 53441293217554 (mod 79164837199872), clock 43, endpoint 63552625157 + 94143178827 z. -/
def route263 : Chain :=
  ⟨⟨53441293217554, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53441293217554 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 5662951 (mod 8388608): B = 53442312433426 (mod 79164837199872), clock 43, endpoint 63553837214 + 94143178827 z. -/
def route264 : Chain :=
  ⟨⟨53442312433426, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53442312433426 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 5663040 (mod 8388608): B = 53443152342802 (mod 79164837199872), clock 43, endpoint 21184945346 + 31381059609 z. -/
def route265 : Chain :=
  ⟨⟨53443152342802, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53443152342802 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 5663123 (mod 8388608): B = 53443935629074 (mod 79164837199872), clock 43, endpoint 63555767525 + 94143178827 z. -/
def route266 : Chain :=
  ⟨⟨53443935629074, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53443935629074 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 5663451 (mod 8388608): B = 53447031025426 (mod 79164837199872), clock 43, endpoint 190678345751 + 282429536481 z. -/
def route267 : Chain :=
  ⟨⟨53447031025426, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53447031025426 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 5663855 (mod 8388608): B = 53450843647762 (mod 79164837199872), clock 43, endpoint 63563982572 + 94143178827 z. -/
def route268 : Chain :=
  ⟨⟨53450843647762, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53450843647762 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 5664471 (mod 8388608): B = 53456656953106 (mod 79164837199872), clock 43, endpoint 190712687339 + 282429536481 z. -/
def route269 : Chain :=
  ⟨⟨53456656953106, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53456656953106 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 5664921 (mod 8388608): B = 53460903685906 (mod 79164837199872), clock 43, endpoint 21191982005 + 31381059609 z. -/
def route270 : Chain :=
  ⟨⟨53460903685906, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53460903685906 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 5664967 (mod 8388608): B = 53461337796370 (mod 79164837199872), clock 43, endpoint 63576462260 + 94143178827 z. -/
def route271 : Chain :=
  ⟨⟨53461337796370, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53461337796370 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 5664982 (mod 8388608): B = 53461479354130 (mod 79164837199872), clock 43, endpoint 190729891802 + 282429536481 z. -/
def route272 : Chain :=
  ⟨⟨53461479354130, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53461479354130 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 5665411 (mod 8388608): B = 53465527906066 (mod 79164837199872), clock 43, endpoint 190744335470 + 282429536481 z. -/
def route273 : Chain :=
  ⟨⟨53465527906066, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53465527906066 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 5665547 (mod 8388608): B = 53466811363090 (mod 79164837199872), clock 43, endpoint 7064774606 + 10460353203 z. -/
def route274 : Chain :=
  ⟨⟨53466811363090, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53466811363090 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 5665572 (mod 8388608): B = 53467047292690 (mod 79164837199872), clock 43, endpoint 572249268161 + 847288609443 z. -/
def route275 : Chain :=
  ⟨⟨53467047292690, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53467047292690 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 5665805 (mod 8388608): B = 53469246156562 (mod 79164837199872), clock 43, endpoint 21195288974 + 31381059609 z. -/
def route276 : Chain :=
  ⟨⟨53469246156562, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53469246156562 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 5665897 (mod 8388608): B = 53470114377490 (mod 79164837199872), clock 43, endpoint 2355070349 + 3486784401 z. -/
def route277 : Chain :=
  ⟨⟨53470114377490, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53470114377490 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 5665968 (mod 8388608): B = 53470784417554 (mod 79164837199872), clock 43, endpoint 190763088671 + 282429536481 z. -/
def route278 : Chain :=
  ⟨⟨53470784417554, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53470784417554 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 5666236 (mod 8388608): B = 53473313582866 (mod 79164837199872), clock 43, endpoint 190772111756 + 282429536481 z. -/
def route279 : Chain :=
  ⟨⟨53473313582866, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53473313582866 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 5666463 (mod 8388608): B = 53475455823634 (mod 79164837199872), clock 43, endpoint 63593251481 + 94143178827 z. -/
def route280 : Chain :=
  ⟨⟨53475455823634, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53475455823634 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 5666768 (mod 8388608): B = 53478334164754 (mod 79164837199872), clock 43, endpoint 1717110209252 + 2541865828329 z. -/
def route281 : Chain :=
  ⟨⟨53478334164754, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53478334164754 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 5666792 (mod 8388608): B = 53478560657170 (mod 79164837199872), clock 43, endpoint 190790831288 + 282429536481 z. -/
def route282 : Chain :=
  ⟨⟨53478560657170, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53478560657170 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 5666987 (mod 8388608): B = 53480400908050 (mod 79164837199872), clock 43, endpoint 63599132198 + 94143178827 z. -/
def route283 : Chain :=
  ⟨⟨53480400908050, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53480400908050 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 5667070 (mod 8388608): B = 53481184194322 (mod 79164837199872), clock 43, endpoint 1717201719488 + 2541865828329 z. -/
def route284 : Chain :=
  ⟨⟨53481184194322, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53481184194322 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 5667105 (mod 8388608): B = 53481514495762 (mod 79164837199872), clock 43, endpoint 1717212324980 + 2541865828329 z. -/
def route285 : Chain :=
  ⟨⟨53481514495762, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53481514495762 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 5667369 (mod 8388608): B = 53484005912338 (mod 79164837199872), clock 43, endpoint 63603419285 + 94143178827 z. -/
def route286 : Chain :=
  ⟨⟨53484005912338, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53484005912338 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 5667490 (mod 8388608): B = 53485147811602 (mod 79164837199872), clock 43, endpoint 190814331710 + 282429536481 z. -/
def route287 : Chain :=
  ⟨⟨53485147811602, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53485147811602 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 5668011 (mod 8388608): B = 53490064584466 (mod 79164837199872), clock 43, endpoint 190831872854 + 282429536481 z. -/
def route288 : Chain :=
  ⟨⟨53490064584466, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53490064584466 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 5668066 (mod 8388608): B = 53490583629586 (mod 79164837199872), clock 43, endpoint 63611241536 + 94143178827 z. -/
def route289 : Chain :=
  ⟨⟨53490583629586, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53490583629586 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 5668192 (mod 8388608): B = 53491772714770 (mod 79164837199872), clock 43, endpoint 7068072845 + 10460353203 z. -/
def route290 : Chain :=
  ⟨⟨53491772714770, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53491772714770 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 5668441 (mod 8388608): B = 53494122573586 (mod 79164837199872), clock 43, endpoint 21205150022 + 31381059609 z. -/
def route291 : Chain :=
  ⟨⟨53494122573586, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53494122573586 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 5669129 (mod 8388608): B = 53500615356178 (mod 79164837199872), clock 43, endpoint 190869513932 + 282429536481 z. -/
def route292 : Chain :=
  ⟨⟨53500615356178, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53500615356178 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 5669315 (mod 8388608): B = 53502370672402 (mod 79164837199872), clock 43, endpoint 572627328653 + 847288609443 z. -/
def route293 : Chain :=
  ⟨⟨53502370672402, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53502370672402 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 5669682 (mod 8388608): B = 53505834118930 (mod 79164837199872), clock 43, endpoint 190888132457 + 282429536481 z. -/
def route294 : Chain :=
  ⟨⟨53505834118930, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53505834118930 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 5669840 (mod 8388608): B = 53507325194002 (mod 79164837199872), clock 43, endpoint 63631150679 + 94143178827 z. -/
def route295 : Chain :=
  ⟨⟨53507325194002, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53507325194002 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 5669902 (mod 8388608): B = 53507910299410 (mod 79164837199872), clock 43, endpoint 190895539466 + 282429536481 z. -/
def route296 : Chain :=
  ⟨⟨53507910299410, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53507910299410 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 5669995 (mod 8388608): B = 53508787957522 (mod 79164837199872), clock 43, endpoint 190898670611 + 282429536481 z. -/
def route297 : Chain :=
  ⟨⟨53508787957522, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53508787957522 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 5670376 (mod 8388608): B = 53512383524626 (mod 79164837199872), clock 43, endpoint 572734494611 + 847288609443 z. -/
def route298 : Chain :=
  ⟨⟨53512383524626, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53512383524626 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 5670691 (mod 8388608): B = 53515356237586 (mod 79164837199872), clock 43, endpoint 190922103695 + 282429536481 z. -/
def route299 : Chain :=
  ⟨⟨53515356237586, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53515356237586 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 5670726 (mod 8388608): B = 53515686539026 (mod 79164837199872), clock 43, endpoint 190923282083 + 282429536481 z. -/
def route300 : Chain :=
  ⟨⟨53515686539026, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53515686539026 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 5671294 (mod 8388608): B = 53521046859538 (mod 79164837199872), clock 43, endpoint 190942405634 + 282429536481 z. -/
def route301 : Chain :=
  ⟨⟨53521046859538, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53521046859538 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 5672015 (mod 8388608): B = 53527851069202 (mod 79164837199872), clock 43, endpoint 190966680425 + 282429536481 z. -/
def route302 : Chain :=
  ⟨⟨53527851069202, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53527851069202 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 5672105 (mod 8388608): B = 53528700415762 (mod 79164837199872), clock 43, endpoint 63656570189 + 94143178827 z. -/
def route303 : Chain :=
  ⟨⟨53528700415762, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53528700415762 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 5672158 (mod 8388608): B = 53529200586514 (mod 79164837199872), clock 43, endpoint 572914484939 + 847288609443 z. -/
def route304 : Chain :=
  ⟨⟨53529200586514, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53529200586514 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 5672430 (mod 8388608): B = 53531767500562 (mod 79164837199872), clock 43, endpoint 572941958210 + 847288609443 z. -/
def route305 : Chain :=
  ⟨⟨53531767500562, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53531767500562 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 5672536 (mod 8388608): B = 53532767842066 (mod 79164837199872), clock 43, endpoint 190984221569 + 282429536481 z. -/
def route306 : Chain :=
  ⟨⟨53532767842066, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53532767842066 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 5672576 (mod 8388608): B = 53533145329426 (mod 79164837199872), clock 43, endpoint 572956704893 + 847288609443 z. -/
def route307 : Chain :=
  ⟨⟨53533145329426, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53533145329426 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 5672936 (mod 8388608): B = 53536542715666 (mod 79164837199872), clock 43, endpoint 572993066576 + 847288609443 z. -/
def route308 : Chain :=
  ⟨⟨53536542715666, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53536542715666 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 5673174 (mod 8388608): B = 53538788765458 (mod 79164837199872), clock 43, endpoint 191005701896 + 282429536481 z. -/
def route309 : Chain :=
  ⟨⟨53538788765458, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53538788765458 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 5673696 (mod 8388608): B = 53543714975506 (mod 79164837199872), clock 43, endpoint 191023276709 + 282429536481 z. -/
def route310 : Chain :=
  ⟨⟨53543714975506, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53543714975506 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 5673998 (mod 8388608): B = 53546565005074 (mod 79164837199872), clock 43, endpoint 191033444513 + 282429536481 z. -/
def route311 : Chain :=
  ⟨⟨53546565005074, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53546565005074 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 5674209 (mod 8388608): B = 53548556250898 (mod 79164837199872), clock 43, endpoint 191040548510 + 282429536481 z. -/
def route312 : Chain :=
  ⟨⟨53548556250898, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53548556250898 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 5674473 (mod 8388608): B = 53551047667474 (mod 79164837199872), clock 43, endpoint 63683145641 + 94143178827 z. -/
def route313 : Chain :=
  ⟨⟨53551047667474, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53551047667474 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 5674984 (mod 8388608): B = 53555870068498 (mod 79164837199872), clock 43, endpoint 191066641382 + 282429536481 z. -/
def route314 : Chain :=
  ⟨⟨53555870068498, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53555870068498 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 5675148 (mod 8388608): B = 53557417766674 (mod 79164837199872), clock 43, endpoint 191072162972 + 282429536481 z. -/
def route315 : Chain :=
  ⟨⟨53557417766674, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53557417766674 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 5675342 (mod 8388608): B = 53559248580370 (mod 79164837199872), clock 43, endpoint 63692898203 + 94143178827 z. -/
def route316 : Chain :=
  ⟨⟨53559248580370, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53559248580370 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 5675794 (mod 8388608): B = 53563514187538 (mod 79164837199872), clock 43, endpoint 63697970882 + 94143178827 z. -/
def route317 : Chain :=
  ⟨⟨53563514187538, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53563514187538 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 5675924 (mod 8388608): B = 53564741021458 (mod 79164837199872), clock 43, endpoint 191098289513 + 282429536481 z. -/
def route318 : Chain :=
  ⟨⟨53564741021458, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53564741021458 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 5676026 (mod 8388608): B = 53565703614226 (mod 79164837199872), clock 43, endpoint 21233524853 + 31381059609 z. -/
def route319 : Chain :=
  ⟨⟨53565703614226, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53565703614226 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 5676036 (mod 8388608): B = 53565797986066 (mod 79164837199872), clock 43, endpoint 63700686785 + 94143178827 z. -/
def route320 : Chain :=
  ⟨⟨53565797986066, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53565797986066 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 5676342 (mod 8388608): B = 53568685764370 (mod 79164837199872), clock 43, endpoint 191112362831 + 282429536481 z. -/
def route321 : Chain :=
  ⟨⟨53568685764370, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53568685764370 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 5676594 (mod 8388608): B = 53571063934738 (mod 79164837199872), clock 43, endpoint 63706949075 + 94143178827 z. -/
def route322 : Chain :=
  ⟨⟨53571063934738, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53571063934738 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 5676909 (mod 8388608): B = 53574036647698 (mod 79164837199872), clock 43, endpoint 7078942694 + 10460353203 z. -/
def route323 : Chain :=
  ⟨⟨53574036647698, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53574036647698 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 5677592 (mod 8388608): B = 53580482244370 (mod 79164837199872), clock 43, endpoint 21239383124 + 31381059609 z. -/
def route324 : Chain :=
  ⟨⟨53580482244370, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53580482244370 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 5677770 (mod 8388608): B = 53582162063122 (mod 79164837199872), clock 43, endpoint 21240049007 + 31381059609 z. -/
def route325 : Chain :=
  ⟨⟨53582162063122, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53582162063122 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 5677812 (mod 8388608): B = 53582558424850 (mod 79164837199872), clock 43, endpoint 1720456696082 + 2541865828329 z. -/
def route326 : Chain :=
  ⟨⟨53582558424850, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53582558424850 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 5677844 (mod 8388608): B = 53582860414738 (mod 79164837199872), clock 43, endpoint 573488797511 + 847288609443 z. -/
def route327 : Chain :=
  ⟨⟨53582860414738, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53582860414738 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 5677885 (mod 8388608): B = 53583247339282 (mod 79164837199872), clock 43, endpoint 63721437635 + 94143178827 z. -/
def route328 : Chain :=
  ⟨⟨53583247339282, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53583247339282 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 5678093 (mod 8388608): B = 53585210273554 (mod 79164837199872), clock 43, endpoint 7080419108 + 10460353203 z. -/
def route329 : Chain :=
  ⟨⟨53585210273554, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53585210273554 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 5678160 (mod 8388608): B = 53585842564882 (mod 79164837199872), clock 43, endpoint 63724523888 + 94143178827 z. -/
def route330 : Chain :=
  ⟨⟨53585842564882, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53585842564882 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 5678187 (mod 8388608): B = 53586097368850 (mod 79164837199872), clock 43, endpoint 191174480705 + 282429536481 z. -/
def route331 : Chain :=
  ⟨⟨53586097368850, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53586097368850 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 5678308 (mod 8388608): B = 53587239268114 (mod 79164837199872), clock 43, endpoint 573535663679 + 847288609443 z. -/
def route332 : Chain :=
  ⟨⟨53587239268114, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53587239268114 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 5678524 (mod 8388608): B = 53589277699858 (mod 79164837199872), clock 43, endpoint 191185826897 + 282429536481 z. -/
def route333 : Chain :=
  ⟨⟨53589277699858, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53589277699858 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 5679137 (mod 8388608): B = 53595062693650 (mod 79164837199872), clock 43, endpoint 573619396553 + 847288609443 z. -/
def route334 : Chain :=
  ⟨⟨53595062693650, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53595062693650 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 5679614 (mod 8388608): B = 53599564230418 (mod 79164837199872), clock 43, endpoint 191222525261 + 282429536481 z. -/
def route335 : Chain :=
  ⟨⟨53599564230418, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53599564230418 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 5679984 (mod 8388608): B = 53603055988498 (mod 79164837199872), clock 43, endpoint 573704947511 + 847288609443 z. -/
def route336 : Chain :=
  ⟨⟨53603055988498, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53603055988498 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 5680353 (mod 8388608): B = 53606538309394 (mod 79164837199872), clock 43, endpoint 63749135360 + 94143178827 z. -/
def route337 : Chain :=
  ⟨⟨53606538309394, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53606538309394 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 5680736 (mod 8388608): B = 53610152750866 (mod 79164837199872), clock 43, endpoint 63753433670 + 94143178827 z. -/
def route338 : Chain :=
  ⟨⟨53610152750866, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53610152750866 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 5680759 (mod 8388608): B = 53610369806098 (mod 79164837199872), clock 43, endpoint 21251230598 + 31381059609 z. -/
def route339 : Chain :=
  ⟨⟨53610369806098, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53610369806098 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 5680910 (mod 8388608): B = 53611794820882 (mod 79164837199872), clock 43, endpoint 63755386427 + 94143178827 z. -/
def route340 : Chain :=
  ⟨⟨53611794820882, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53611794820882 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 5681351 (mod 8388608): B = 53615956619026 (mod 79164837199872), clock 43, endpoint 21253445219 + 31381059609 z. -/
def route341 : Chain :=
  ⟨⟨53615956619026, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53615956619026 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 5681587 (mod 8388608): B = 53618183794450 (mod 79164837199872), clock 43, endpoint 191288952668 + 282429536481 z. -/
def route342 : Chain :=
  ⟨⟨53618183794450, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53618183794450 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 5682198 (mod 8388608): B = 53623949913874 (mod 79164837199872), clock 43, endpoint 63769841318 + 94143178827 z. -/
def route343 : Chain :=
  ⟨⟨53623949913874, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53623949913874 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 5682493 (mod 8388608): B = 53626733883154 (mod 79164837199872), clock 43, endpoint 191319456080 + 282429536481 z. -/
def route344 : Chain :=
  ⟨⟨53626733883154, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53626733883154 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 5682887 (mod 8388608): B = 53630452133650 (mod 79164837199872), clock 43, endpoint 191332721360 + 282429536481 z. -/
def route345 : Chain :=
  ⟨⟨53630452133650, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53630452133650 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 5682962 (mod 8388608): B = 53631159922450 (mod 79164837199872), clock 43, endpoint 574005739430 + 847288609443 z. -/
def route346 : Chain :=
  ⟨⟨53631159922450, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53631159922450 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 5682999 (mod 8388608): B = 53631509098258 (mod 79164837199872), clock 43, endpoint 63778830734 + 94143178827 z. -/
def route347 : Chain :=
  ⟨⟨53631509098258, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53631509098258 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 5683031 (mod 8388608): B = 53631811088146 (mod 79164837199872), clock 43, endpoint 574012708751 + 847288609443 z. -/
def route348 : Chain :=
  ⟨⟨53631811088146, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53631811088146 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 5683490 (mod 8388608): B = 53636142755602 (mod 79164837199872), clock 43, endpoint 63784341101 + 94143178827 z. -/
def route349 : Chain :=
  ⟨⟨53636142755602, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53636142755602 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 5684235 (mod 8388608): B = 53643173457682 (mod 79164837199872), clock 43, endpoint 191378106128 + 282429536481 z. -/
def route350 : Chain :=
  ⟨⟨53643173457682, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53643173457682 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 5684671 (mod 8388608): B = 53647288069906 (mod 79164837199872), clock 43, endpoint 63797595158 + 94143178827 z. -/
def route351 : Chain :=
  ⟨⟨53647288069906, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53647288069906 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 5684868 (mod 8388608): B = 53649147195154 (mod 79164837199872), clock 43, endpoint 574198254335 + 847288609443 z. -/
def route352 : Chain :=
  ⟨⟨53649147195154, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53649147195154 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 5684980 (mod 8388608): B = 53650204159762 (mod 79164837199872), clock 43, endpoint 5167886101724 + 7625597484987 z. -/
def route353 : Chain :=
  ⟨⟨53650204159762, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53650204159762 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 5685120 (mod 8388608): B = 53651525365522 (mod 79164837199872), clock 43, endpoint 574223707514 + 847288609443 z. -/
def route354 : Chain :=
  ⟨⟨53651525365522, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53651525365522 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 5685401 (mod 8388608): B = 53654177214226 (mod 79164837199872), clock 43, endpoint 63805787759 + 94143178827 z. -/
def route355 : Chain :=
  ⟨⟨53654177214226, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53654177214226 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 5685730 (mod 8388608): B = 53657282047762 (mod 79164837199872), clock 43, endpoint 191428440122 + 282429536481 z. -/
def route356 : Chain :=
  ⟨⟨53657282047762, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53657282047762 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 5686317 (mod 8388608): B = 53662821674770 (mod 79164837199872), clock 43, endpoint 63816067790 + 94143178827 z. -/
def route357 : Chain :=
  ⟨⟨53662821674770, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53662821674770 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 5686704 (mod 8388608): B = 53666473864978 (mod 79164837199872), clock 43, endpoint 191461232972 + 282429536481 z. -/
def route358 : Chain :=
  ⟨⟨53666473864978, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53666473864978 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 5687039 (mod 8388608): B = 53669635321618 (mod 79164837199872), clock 43, endpoint 63824170610 + 94143178827 z. -/
def route359 : Chain :=
  ⟨⟨53669635321618, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53669635321618 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 5687092 (mod 8388608): B = 53670135492370 (mod 79164837199872), clock 43, endpoint 574422888728 + 847288609443 z. -/
def route360 : Chain :=
  ⟨⟨53670135492370, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53670135492370 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 5687168 (mod 8388608): B = 53670852718354 (mod 79164837199872), clock 43, endpoint 191476855028 + 282429536481 z. -/
def route361 : Chain :=
  ⟨⟨53670852718354, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53670852718354 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 5687506 (mod 8388608): B = 53674042486546 (mod 79164837199872), clock 43, endpoint 574464704663 + 847288609443 z. -/
def route362 : Chain :=
  ⟨⟨53674042486546, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53674042486546 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 5687583 (mod 8388608): B = 53674769149714 (mod 79164837199872), clock 43, endpoint 21276758594 + 31381059609 z. -/
def route363 : Chain :=
  ⟨⟨53674769149714, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53674769149714 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 5687901 (mod 8388608): B = 53677770174226 (mod 79164837199872), clock 43, endpoint 21277948205 + 31381059609 z. -/
def route364 : Chain :=
  ⟨⟨53677770174226, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53677770174226 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 5687966 (mod 8388608): B = 53678383591186 (mod 79164837199872), clock 43, endpoint 574511166812 + 847288609443 z. -/
def route365 : Chain :=
  ⟨⟨53678383591186, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53678383591186 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 5688210 (mod 8388608): B = 53680686264082 (mod 79164837199872), clock 43, endpoint 21279104147 + 31381059609 z. -/
def route366 : Chain :=
  ⟨⟨53680686264082, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53680686264082 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 5688740 (mod 8388608): B = 53685687971602 (mod 79164837199872), clock 43, endpoint 574589344430 + 847288609443 z. -/
def route367 : Chain :=
  ⟨⟨53685687971602, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53685687971602 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 5688964 (mod 8388608): B = 53687801900818 (mod 79164837199872), clock 43, endpoint 574611969476 + 847288609443 z. -/
def route368 : Chain :=
  ⟨⟨53687801900818, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53687801900818 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 5689003 (mod 8388608): B = 53688169950994 (mod 79164837199872), clock 43, endpoint 191538636221 + 282429536481 z. -/
def route369 : Chain :=
  ⟨⟨53688169950994, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53688169950994 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 5689085 (mod 8388608): B = 53688943800082 (mod 79164837199872), clock 43, endpoint 21282377447 + 31381059609 z. -/
def route370 : Chain :=
  ⟨⟨53688943800082, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53688943800082 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 5689361 (mod 8388608): B = 53691548462866 (mod 79164837199872), clock 43, endpoint 7094469980 + 10460353203 z. -/
def route371 : Chain :=
  ⟨⟨53691548462866, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53691548462866 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 5689566 (mod 8388608): B = 53693483085586 (mod 79164837199872), clock 43, endpoint 21284176826 + 31381059609 z. -/
def route372 : Chain :=
  ⟨⟨53693483085586, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53693483085586 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 5689629 (mod 8388608): B = 53694077628178 (mod 79164837199872), clock 43, endpoint 191559712529 + 282429536481 z. -/
def route373 : Chain :=
  ⟨⟨53694077628178, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53694077628178 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 5689677 (mod 8388608): B = 53694530613010 (mod 79164837199872), clock 43, endpoint 21284592068 + 31381059609 z. -/
def route374 : Chain :=
  ⟨⟨53694530613010, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53694530613010 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 5689779 (mod 8388608): B = 53695493205778 (mod 79164837199872), clock 43, endpoint 191564762762 + 282429536481 z. -/
def route375 : Chain :=
  ⟨⟨53695493205778, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53695493205778 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 5689787 (mod 8388608): B = 53695568703250 (mod 79164837199872), clock 43, endpoint 63855010703 + 94143178827 z. -/
def route376 : Chain :=
  ⟨⟨53695568703250, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53695568703250 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 5689951 (mod 8388608): B = 53697116401426 (mod 79164837199872), clock 43, endpoint 21285617078 + 31381059609 z. -/
def route377 : Chain :=
  ⟨⟨53697116401426, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53697116401426 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 5690065 (mod 8388608): B = 53698192240402 (mod 79164837199872), clock 43, endpoint 63858130625 + 94143178827 z. -/
def route378 : Chain :=
  ⟨⟨53698192240402, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53698192240402 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 5690082 (mod 8388608): B = 53698352672530 (mod 79164837199872), clock 43, endpoint 191574964235 + 282429536481 z. -/
def route379 : Chain :=
  ⟨⟨53698352672530, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53698352672530 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 5690151 (mod 8388608): B = 53699003838226 (mod 79164837199872), clock 43, endpoint 191577287342 + 282429536481 z. -/
def route380 : Chain :=
  ⟨⟨53699003838226, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53699003838226 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 5690279 (mod 8388608): B = 53700211797778 (mod 79164837199872), clock 43, endpoint 63860532293 + 94143178827 z. -/
def route381 : Chain :=
  ⟨⟨53700211797778, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53700211797778 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 5690441 (mod 8388608): B = 53701740621586 (mod 79164837199872), clock 43, endpoint 21287450126 + 31381059609 z. -/
def route382 : Chain :=
  ⟨⟨53701740621586, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53701740621586 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 5690479 (mod 8388608): B = 53702099234578 (mod 79164837199872), clock 43, endpoint 21287592281 + 31381059609 z. -/
def route383 : Chain :=
  ⟨⟨53702099234578, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53702099234578 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 5690546 (mod 8388608): B = 53702731525906 (mod 79164837199872), clock 43, endpoint 21287842922 + 31381059609 z. -/
def route384 : Chain :=
  ⟨⟨53702731525906, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53702731525906 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 5690795 (mod 8388608): B = 53705081384722 (mod 79164837199872), clock 43, endpoint 574796909036 + 847288609443 z. -/
def route385 : Chain :=
  ⟨⟨53705081384722, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53705081384722 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 5690846 (mod 8388608): B = 53705562681106 (mod 79164837199872), clock 43, endpoint 1724406180815 + 2541865828329 z. -/
def route386 : Chain :=
  ⟨⟨53705562681106, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53705562681106 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 5691056 (mod 8388608): B = 53707544489746 (mod 79164837199872), clock 43, endpoint 191607757085 + 282429536481 z. -/
def route387 : Chain :=
  ⟨⟨53707544489746, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53707544489746 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 5691195 (mod 8388608): B = 53708856258322 (mod 79164837199872), clock 43, endpoint 191612436968 + 282429536481 z. -/
def route388 : Chain :=
  ⟨⟨53708856258322, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53708856258322 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 5691481 (mod 8388608): B = 53711555292946 (mod 79164837199872), clock 43, endpoint 7097113559 + 10460353203 z. -/
def route389 : Chain :=
  ⟨⟨53711555292946, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53711555292946 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 5692599 (mod 8388608): B = 53722106064658 (mod 79164837199872), clock 43, endpoint 21295523018 + 31381059609 z. -/
def route390 : Chain :=
  ⟨⟨53722106064658, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53722106064658 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 5692832 (mod 8388608): B = 53724304928530 (mod 79164837199872), clock 43, endpoint 191667551852 + 282429536481 z. -/
def route391 : Chain :=
  ⟨⟨53724304928530, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53724304928530 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 5693153 (mod 8388608): B = 53727334264594 (mod 79164837199872), clock 43, endpoint 21297595484 + 31381059609 z. -/
def route392 : Chain :=
  ⟨⟨53727334264594, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53727334264594 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 5693407 (mod 8388608): B = 53729731309330 (mod 79164837199872), clock 43, endpoint 63895637027 + 94143178827 z. -/
def route393 : Chain :=
  ⟨⟨53729731309330, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53729731309330 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 5693458 (mod 8388608): B = 53730212605714 (mod 79164837199872), clock 43, endpoint 191688628160 + 282429536481 z. -/
def route394 : Chain :=
  ⟨⟨53730212605714, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53730212605714 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 5693506 (mod 8388608): B = 53730665590546 (mod 79164837199872), clock 43, endpoint 21298916027 + 31381059609 z. -/
def route395 : Chain :=
  ⟨⟨53730665590546, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53730665590546 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 5693879 (mod 8388608): B = 53734185660178 (mod 79164837199872), clock 43, endpoint 191702802485 + 282429536481 z. -/
def route396 : Chain :=
  ⟨⟨53734185660178, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53734185660178 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 5694375 (mod 8388608): B = 53738866503442 (mod 79164837199872), clock 43, endpoint 21302166881 + 31381059609 z. -/
def route397 : Chain :=
  ⟨⟨53738866503442, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53738866503442 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 5694528 (mod 8388608): B = 53740310392594 (mod 79164837199872), clock 43, endpoint 63908217722 + 94143178827 z. -/
def route398 : Chain :=
  ⟨⟨53740310392594, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53740310392594 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 5694931 (mod 8388608): B = 53744113577746 (mod 79164837199872), clock 43, endpoint 191738221454 + 282429536481 z. -/
def route399 : Chain :=
  ⟨⟨53744113577746, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53744113577746 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 5695047 (mod 8388608): B = 53745208291090 (mod 79164837199872), clock 43, endpoint 191742126968 + 282429536481 z. -/
def route400 : Chain :=
  ⟨⟨53745208291090, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53745208291090 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 5695209 (mod 8388608): B = 53746737114898 (mod 79164837199872), clock 43, endpoint 21305286803 + 31381059609 z. -/
def route401 : Chain :=
  ⟨⟨53746737114898, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53746737114898 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 5695216 (mod 8388608): B = 53746803175186 (mod 79164837199872), clock 43, endpoint 575243450696 + 847288609443 z. -/
def route402 : Chain :=
  ⟨⟨53746803175186, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53746803175186 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 5695582 (mod 8388608): B = 53750257184530 (mod 79164837199872), clock 43, endpoint 191760139469 + 282429536481 z. -/
def route403 : Chain :=
  ⟨⟨53750257184530, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53750257184530 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 5695798 (mod 8388608): B = 53752295616274 (mod 79164837199872), clock 43, endpoint 21307490201 + 31381059609 z. -/
def route404 : Chain :=
  ⟨⟨53752295616274, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53752295616274 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 5696078 (mod 8388608): B = 53754938027794 (mod 79164837199872), clock 43, endpoint 21308537657 + 31381059609 z. -/
def route405 : Chain :=
  ⟨⟨53754938027794, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53754938027794 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 5696174 (mod 8388608): B = 53755843997458 (mod 79164837199872), clock 43, endpoint 191780071058 + 282429536481 z. -/
def route406 : Chain :=
  ⟨⟨53755843997458, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53755843997458 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 5696766 (mod 8388608): B = 53761430810386 (mod 79164837199872), clock 43, endpoint 191800002647 + 282429536481 z. -/
def route407 : Chain :=
  ⟨⟨53761430810386, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53761430810386 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 5696958 (mod 8388608): B = 53763242749714 (mod 79164837199872), clock 43, endpoint 63935488982 + 94143178827 z. -/
def route408 : Chain :=
  ⟨⟨53763242749714, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53763242749714 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 5697065 (mod 8388608): B = 53764252528402 (mod 79164837199872), clock 43, endpoint 63936689816 + 94143178827 z. -/
def route409 : Chain :=
  ⟨⟨53764252528402, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53764252528402 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 5697110 (mod 8388608): B = 53764677201682 (mod 79164837199872), clock 43, endpoint 575434753544 + 847288609443 z. -/
def route410 : Chain :=
  ⟨⟨53764677201682, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53764677201682 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 5697368 (mod 8388608): B = 53767111995154 (mod 79164837199872), clock 43, endpoint 191820270917 + 282429536481 z. -/
def route411 : Chain :=
  ⟨⟨53767111995154, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53767111995154 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 5697480 (mod 8388608): B = 53768168959762 (mod 79164837199872), clock 43, endpoint 63941347253 + 94143178827 z. -/
def route412 : Chain :=
  ⟨⟨53768168959762, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53768168959762 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 5697495 (mod 8388608): B = 53768310517522 (mod 79164837199872), clock 43, endpoint 1726420921031 + 2541865828329 z. -/
def route413 : Chain :=
  ⟨⟨53768310517522, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53768310517522 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 5697577 (mod 8388608): B = 53769084366610 (mod 79164837199872), clock 43, endpoint 191827307576 + 282429536481 z. -/
def route414 : Chain :=
  ⟨⟨53769084366610, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53769084366610 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 5697844 (mod 8388608): B = 53771604094738 (mod 79164837199872), clock 43, endpoint 191836296992 + 282429536481 z. -/
def route415 : Chain :=
  ⟨⟨53771604094738, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53771604094738 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 5698024 (mod 8388608): B = 53773302787858 (mod 79164837199872), clock 43, endpoint 575527071815 + 847288609443 z. -/
def route416 : Chain :=
  ⟨⟨53773302787858, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53773302787858 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 5698107 (mod 8388608): B = 53774086074130 (mod 79164837199872), clock 43, endpoint 63948383912 + 94143178827 z. -/
def route417 : Chain :=
  ⟨⟨53774086074130, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53774086074130 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 5698734 (mod 8388608): B = 53780003188498 (mod 79164837199872), clock 43, endpoint 63955420571 + 94143178827 z. -/
def route418 : Chain :=
  ⟨⟨53780003188498, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53780003188498 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 5698804 (mod 8388608): B = 53780663791378 (mod 79164837199872), clock 43, endpoint 575605855460 + 847288609443 z. -/
def route419 : Chain :=
  ⟨⟨53780663791378, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53780663791378 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 5698911 (mod 8388608): B = 53781673570066 (mod 79164837199872), clock 43, endpoint 63957406997 + 94143178827 z. -/
def route420 : Chain :=
  ⟨⟨53781673570066, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53781673570066 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 5699526 (mod 8388608): B = 53787477438226 (mod 79164837199872), clock 43, endpoint 191892926945 + 282429536481 z. -/
def route421 : Chain :=
  ⟨⟨53787477438226, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53787477438226 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 5700267 (mod 8388608): B = 53794470391570 (mod 79164837199872), clock 43, endpoint 63972625034 + 94143178827 z. -/
def route422 : Chain :=
  ⟨⟨53794470391570, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53794470391570 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 5700370 (mod 8388608): B = 53795442421522 (mod 79164837199872), clock 43, endpoint 63973780976 + 94143178827 z. -/
def route423 : Chain :=
  ⟨⟨53795442421522, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53795442421522 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 5700569 (mod 8388608): B = 53797320421138 (mod 79164837199872), clock 43, endpoint 21325338101 + 31381059609 z. -/
def route424 : Chain :=
  ⟨⟨53797320421138, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53797320421138 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 5700595 (mod 8388608): B = 53797565787922 (mod 79164837199872), clock 43, endpoint 191928918278 + 282429536481 z. -/
def route425 : Chain :=
  ⟨⟨53797565787922, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53797565787922 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 5700684 (mod 8388608): B = 53798405697298 (mod 79164837199872), clock 43, endpoint 63977304917 + 94143178827 z. -/
def route426 : Chain :=
  ⟨⟨53798405697298, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53798405697298 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 5701479 (mod 8388608): B = 53805908258578 (mod 79164837199872), clock 43, endpoint 21328742333 + 31381059609 z. -/
def route427 : Chain :=
  ⟨⟨53805908258578, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53805908258578 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 5701591 (mod 8388608): B = 53806965223186 (mod 79164837199872), clock 43, endpoint 1727662066454 + 2541865828329 z. -/
def route428 : Chain :=
  ⟨⟨53806965223186, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53806965223186 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 5702528 (mod 8388608): B = 53815807864594 (mod 79164837199872), clock 43, endpoint 63997999652 + 94143178827 z. -/
def route429 : Chain :=
  ⟨⟨53815807864594, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53815807864594 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 5702552 (mod 8388608): B = 53816034357010 (mod 79164837199872), clock 43, endpoint 21332756333 + 31381059609 z. -/
def route430 : Chain :=
  ⟨⟨53816034357010, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53816034357010 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 5702659 (mod 8388608): B = 53817044135698 (mod 79164837199872), clock 43, endpoint 191998409492 + 282429536481 z. -/
def route431 : Chain :=
  ⟨⟨53817044135698, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53817044135698 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 5703152 (mod 8388608): B = 53821696667410 (mod 79164837199872), clock 43, endpoint 576045023780 + 847288609443 z. -/
def route432 : Chain :=
  ⟨⟨53821696667410, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53821696667410 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 5703179 (mod 8388608): B = 53821951471378 (mod 79164837199872), clock 43, endpoint 21335101886 + 31381059609 z. -/
def route433 : Chain :=
  ⟨⟨53821951471378, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53821951471378 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 5703217 (mod 8388608): B = 53822310084370 (mod 79164837199872), clock 43, endpoint 21335244041 + 31381059609 z. -/
def route434 : Chain :=
  ⟨⟨53822310084370, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53822310084370 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 5704497 (mod 8388608): B = 53834389679890 (mod 79164837199872), clock 43, endpoint 192060291692 + 282429536481 z. -/
def route435 : Chain :=
  ⟨⟨53834389679890, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53834389679890 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 5705096 (mod 8388608): B = 53840042553106 (mod 79164837199872), clock 43, endpoint 192080458955 + 282429536481 z. -/
def route436 : Chain :=
  ⟨⟨53840042553106, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53840042553106 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 5705243 (mod 8388608): B = 53841429819154 (mod 79164837199872), clock 43, endpoint 64028469395 + 94143178827 z. -/
def route437 : Chain :=
  ⟨⟨53841429819154, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53841429819154 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 5705546 (mod 8388608): B = 53844289285906 (mod 79164837199872), clock 43, endpoint 7114652210 + 10460353203 z. -/
def route438 : Chain :=
  ⟨⟨53844289285906, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53844289285906 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 5705780 (mod 8388608): B = 53846497586962 (mod 79164837199872), clock 43, endpoint 1728931392182 + 2541865828329 z. -/
def route439 : Chain :=
  ⟨⟨53846497586962, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53846497586962 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 5706384 (mod 8388608): B = 53852197646098 (mod 79164837199872), clock 43, endpoint 192123823628 + 282429536481 z. -/
def route440 : Chain :=
  ⟨⟨53852197646098, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53852197646098 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 5706772 (mod 8388608): B = 53855859273490 (mod 79164837199872), clock 43, endpoint 576410660696 + 847288609443 z. -/
def route441 : Chain :=
  ⟨⟨53855859273490, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53855859273490 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 5707608 (mod 8388608): B = 53863748759314 (mod 79164837199872), clock 43, endpoint 576495100604 + 847288609443 z. -/
def route442 : Chain :=
  ⟨⟨53863748759314, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53863748759314 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 5707947 (mod 8388608): B = 53866947964690 (mod 79164837199872), clock 43, endpoint 21352938563 + 31381059609 z. -/
def route443 : Chain :=
  ⟨⟨53866947964690, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53866947964690 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 5708158 (mod 8388608): B = 53868939210514 (mod 79164837199872), clock 43, endpoint 576550653173 + 847288609443 z. -/
def route444 : Chain :=
  ⟨⟨53868939210514, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53868939210514 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 5708323 (mod 8388608): B = 53870496345874 (mod 79164837199872), clock 43, endpoint 576567318944 + 847288609443 z. -/
def route445 : Chain :=
  ⟨⟨53870496345874, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53870496345874 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 5708749 (mod 8388608): B = 53874516586258 (mod 79164837199872), clock 43, endpoint 21355938776 + 31381059609 z. -/
def route446 : Chain :=
  ⟨⟨53874516586258, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53874516586258 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 5708996 (mod 8388608): B = 53876847570706 (mod 79164837199872), clock 43, endpoint 576635295089 + 847288609443 z. -/
def route447 : Chain :=
  ⟨⟨53876847570706, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53876847570706 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 5709026 (mod 8388608): B = 53877130686226 (mod 79164837199872), clock 43, endpoint 21356975009 + 31381059609 z. -/
def route448 : Chain :=
  ⟨⟨53877130686226, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53877130686226 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 5709663 (mod 8388608): B = 53883142172434 (mod 79164837199872), clock 43, endpoint 576702665210 + 847288609443 z. -/
def route449 : Chain :=
  ⟨⟨53883142172434, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53883142172434 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 5709838 (mod 8388608): B = 53884793679634 (mod 79164837199872), clock 43, endpoint 64080037892 + 94143178827 z. -/
def route450 : Chain :=
  ⟨⟨53884793679634, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53884793679634 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 5709884 (mod 8388608): B = 53885227790098 (mod 79164837199872), clock 43, endpoint 1730174961716 + 2541865828329 z. -/
def route451 : Chain :=
  ⟨⟨53885227790098, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53885227790098 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 5709924 (mod 8388608): B = 53885605277458 (mod 79164837199872), clock 43, endpoint 192243009143 + 282429536481 z. -/
def route452 : Chain :=
  ⟨⟨53885605277458, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53885605277458 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 5710358 (mod 8388608): B = 53889701015314 (mod 79164837199872), clock 43, endpoint 576772863455 + 847288609443 z. -/
def route453 : Chain :=
  ⟨⟨53889701015314, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53889701015314 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 5710747 (mod 8388608): B = 53893372079890 (mod 79164837199872), clock 43, endpoint 192270718091 + 282429536481 z. -/
def route454 : Chain :=
  ⟨⟨53893372079890, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53893372079890 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 5711177 (mod 8388608): B = 53897430069010 (mod 79164837199872), clock 43, endpoint 192285195428 + 282429536481 z. -/
def route455 : Chain :=
  ⟨⟨53897430069010, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53897430069010 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 5711219 (mod 8388608): B = 53897826430738 (mod 79164837199872), clock 43, endpoint 21365178833 + 31381059609 z. -/
def route456 : Chain :=
  ⟨⟨53897826430738, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53897826430738 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 5711305 (mod 8388608): B = 53898638028562 (mod 79164837199872), clock 43, endpoint 64096501655 + 94143178827 z. -/
def route457 : Chain :=
  ⟨⟨53898638028562, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53898638028562 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 5711563 (mod 8388608): B = 53901072822034 (mod 79164837199872), clock 43, endpoint 192298191365 + 282429536481 z. -/
def route458 : Chain :=
  ⟨⟨53901072822034, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53901072822034 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 5711710 (mod 8388608): B = 53902460088082 (mod 79164837199872), clock 43, endpoint 192303140591 + 282429536481 z. -/
def route459 : Chain :=
  ⟨⟨53902460088082, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53902460088082 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 5711881 (mod 8388608): B = 53904073846546 (mod 79164837199872), clock 43, endpoint 21367655318 + 31381059609 z. -/
def route460 : Chain :=
  ⟨⟨53904073846546, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53904073846546 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 5712174 (mod 8388608): B = 53906838941458 (mod 79164837199872), clock 43, endpoint 64106254217 + 94143178827 z. -/
def route461 : Chain :=
  ⟨⟨53906838941458, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53906838941458 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 5712473 (mod 8388608): B = 53909660659474 (mod 79164837199872), clock 43, endpoint 21369869939 + 31381059609 z. -/
def route462 : Chain :=
  ⟨⟨53909660659474, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53909660659474 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 5712484 (mod 8388608): B = 53909764468498 (mod 79164837199872), clock 43, endpoint 64109733266 + 94143178827 z. -/
def route463 : Chain :=
  ⟨⟨53909764468498, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53909764468498 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 5712554 (mod 8388608): B = 53910425071378 (mod 79164837199872), clock 43, endpoint 64110518858 + 94143178827 z. -/
def route464 : Chain :=
  ⟨⟨53910425071378, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53910425071378 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 5712960 (mod 8388608): B = 53914256568082 (mod 79164837199872), clock 43, endpoint 21371691764 + 31381059609 z. -/
def route465 : Chain :=
  ⟨⟨53914256568082, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53914256568082 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 5713087 (mod 8388608): B = 53915455090450 (mod 79164837199872), clock 43, endpoint 64116500579 + 94143178827 z. -/
def route466 : Chain :=
  ⟨⟨53915455090450, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53915455090450 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 5713170 (mod 8388608): B = 53916238376722 (mod 79164837199872), clock 43, endpoint 21372477356 + 31381059609 z. -/
def route467 : Chain :=
  ⟨⟨53916238376722, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53916238376722 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 5713403 (mod 8388608): B = 53918437240594 (mod 79164837199872), clock 43, endpoint 577080422684 + 847288609443 z. -/
def route468 : Chain :=
  ⟨⟨53918437240594, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53918437240594 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 5713519 (mod 8388608): B = 53919531953938 (mod 79164837199872), clock 43, endpoint 7124594312 + 10460353203 z. -/
def route469 : Chain :=
  ⟨⟨53919531953938, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53919531953938 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 5713737 (mod 8388608): B = 53921589260050 (mod 79164837199872), clock 43, endpoint 64123795361 + 94143178827 z. -/
def route470 : Chain :=
  ⟨⟨53921589260050, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53921589260050 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 5713762 (mod 8388608): B = 53921825189650 (mod 79164837199872), clock 43, endpoint 21374691977 + 31381059609 z. -/
def route471 : Chain :=
  ⟨⟨53921825189650, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53921825189650 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 5715296 (mod 8388608): B = 53936301829906 (mod 79164837199872), clock 43, endpoint 21380430539 + 31381059609 z. -/
def route472 : Chain :=
  ⟨⟨53936301829906, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53936301829906 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 5715930 (mod 8388608): B = 53942285004562 (mod 79164837199872), clock 43, endpoint 64148406833 + 94143178827 z. -/
def route473 : Chain :=
  ⟨⟨53942285004562, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53942285004562 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 5716084 (mod 8388608): B = 53943738330898 (mod 79164837199872), clock 43, endpoint 1732053648638 + 2541865828329 z. -/
def route474 : Chain :=
  ⟨⟨53943738330898, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53943738330898 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 5716120 (mod 8388608): B = 53944078069522 (mod 79164837199872), clock 43, endpoint 192451617461 + 282429536481 z. -/
def route475 : Chain :=
  ⟨⟨53944078069522, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53944078069522 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 5716155 (mod 8388608): B = 53944408370962 (mod 79164837199872), clock 43, endpoint 192452795849 + 282429536481 z. -/
def route476 : Chain :=
  ⟨⟨53944408370962, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53944408370962 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 5716407 (mod 8388608): B = 53946786541330 (mod 79164837199872), clock 43, endpoint 21384586694 + 31381059609 z. -/
def route477 : Chain :=
  ⟨⟨53946786541330, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53946786541330 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 5716833 (mod 8388608): B = 53950806781714 (mod 79164837199872), clock 43, endpoint 577426868714 + 847288609443 z. -/
def route478 : Chain :=
  ⟨⟨53950806781714, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53950806781714 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 5716907 (mod 8388608): B = 53951505133330 (mod 79164837199872), clock 43, endpoint 64159371452 + 94143178827 z. -/
def route479 : Chain :=
  ⟨⟨53951505133330, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53951505133330 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 5717010 (mod 8388608): B = 53952477163282 (mod 79164837199872), clock 43, endpoint 64160527394 + 94143178827 z. -/
def route480 : Chain :=
  ⟨⟨53952477163282, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53952477163282 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 5717251 (mod 8388608): B = 53954751524626 (mod 79164837199872), clock 43, endpoint 577469088668 + 847288609443 z. -/
def route481 : Chain :=
  ⟨⟨53954751524626, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53954751524626 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 5717462 (mod 8388608): B = 53956742770450 (mod 79164837199872), clock 43, endpoint 64165600073 + 94143178827 z. -/
def route482 : Chain :=
  ⟨⟨53956742770450, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53956742770450 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 5718510 (mod 8388608): B = 53966632939282 (mod 79164837199872), clock 43, endpoint 192532084517 + 282429536481 z. -/
def route483 : Chain :=
  ⟨⟨53966632939282, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53966632939282 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 5718766 (mod 8388608): B = 53969048858386 (mod 79164837199872), clock 43, endpoint 192540703583 + 282429536481 z. -/
def route484 : Chain :=
  ⟨⟨53969048858386, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53969048858386 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 5718782 (mod 8388608): B = 53969199853330 (mod 79164837199872), clock 43, endpoint 5198613541391 + 7625597484987 z. -/
def route485 : Chain :=
  ⟨⟨53969199853330, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53969199853330 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 5718858 (mod 8388608): B = 53969917079314 (mod 79164837199872), clock 43, endpoint 64181267021 + 94143178827 z. -/
def route486 : Chain :=
  ⟨⟨53969917079314, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53969917079314 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 5718941 (mod 8388608): B = 53970700365586 (mod 79164837199872), clock 43, endpoint 192546595523 + 282429536481 z. -/
def route487 : Chain :=
  ⟨⟨53970700365586, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53970700365586 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 5719168 (mod 8388608): B = 53972842606354 (mod 79164837199872), clock 43, endpoint 64184746070 + 94143178827 z. -/
def route488 : Chain :=
  ⟨⟨53972842606354, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53972842606354 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 5719393 (mod 8388608): B = 53974965972754 (mod 79164837199872), clock 43, endpoint 192561813560 + 282429536481 z. -/
def route489 : Chain :=
  ⟨⟨53974965972754, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53974965972754 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 5719401 (mod 8388608): B = 53975041470226 (mod 79164837199872), clock 43, endpoint 7131928997 + 10460353203 z. -/
def route490 : Chain :=
  ⟨⟨53975041470226, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53975041470226 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 5719740 (mod 8388608): B = 53978240675602 (mod 79164837199872), clock 43, endpoint 192573496433 + 282429536481 z. -/
def route491 : Chain :=
  ⟨⟨53978240675602, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53978240675602 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 5720001 (mod 8388608): B = 53980703780626 (mod 79164837199872), clock 43, endpoint 577746851519 + 847288609443 z. -/
def route492 : Chain :=
  ⟨⟨53980703780626, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53980703780626 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 5720082 (mod 8388608): B = 53981468192530 (mod 79164837199872), clock 43, endpoint 577755032897 + 847288609443 z. -/
def route493 : Chain :=
  ⟨⟨53981468192530, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53981468192530 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 5720185 (mod 8388608): B = 53982440222482 (mod 79164837199872), clock 43, endpoint 64196159600 + 94143178827 z. -/
def route494 : Chain :=
  ⟨⟨53982440222482, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53982440222482 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 5720874 (mod 8388608): B = 53988942442258 (mod 79164837199872), clock 43, endpoint 64203892067 + 94143178827 z. -/
def route495 : Chain :=
  ⟨⟨53988942442258, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53988942442258 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 5721223 (mod 8388608): B = 53992236019474 (mod 79164837199872), clock 43, endpoint 64207808804 + 94143178827 z. -/
def route496 : Chain :=
  ⟨⟨53992236019474, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53992236019474 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 5721463 (mod 8388608): B = 53994500943634 (mod 79164837199872), clock 43, endpoint 577894520351 + 847288609443 z. -/
def route497 : Chain :=
  ⟨⟨53994500943634, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53994500943634 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 5721594 (mod 8388608): B = 53995737214738 (mod 79164837199872), clock 43, endpoint 2378221202 + 3486784401 z. -/
def route498 : Chain :=
  ⟨⟨53995737214738, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53995737214738 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 5722212 (mod 8388608): B = 54001569394450 (mod 79164837199872), clock 43, endpoint 192656724284 + 282429536481 z. -/
def route499 : Chain :=
  ⟨⟨54001569394450, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54001569394450 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 5722267 (mod 8388608): B = 54002088439570 (mod 79164837199872), clock 43, endpoint 64219525346 + 94143178827 z. -/
def route500 : Chain :=
  ⟨⟨54002088439570, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54002088439570 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 5722303 (mod 8388608): B = 54002428178194 (mod 79164837199872), clock 43, endpoint 7135547708 + 10460353203 z. -/
def route501 : Chain :=
  ⟨⟨54002428178194, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54002428178194 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 5722372 (mod 8388608): B = 54003079343890 (mod 79164837199872), clock 43, endpoint 64220703734 + 94143178827 z. -/
def route502 : Chain :=
  ⟨⟨54003079343890, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54003079343890 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 5722475 (mod 8388608): B = 54004051373842 (mod 79164837199872), clock 43, endpoint 64221859676 + 94143178827 z. -/
def route503 : Chain :=
  ⟨⟨54004051373842, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54004051373842 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 5722560 (mod 8388608): B = 54004853534482 (mod 79164837199872), clock 43, endpoint 192668440826 + 282429536481 z. -/
def route504 : Chain :=
  ⟨⟨54004853534482, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54004853534482 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 5723171 (mod 8388608): B = 54010619653906 (mod 79164837199872), clock 43, endpoint 64229670704 + 94143178827 z. -/
def route505 : Chain :=
  ⟨⟨54010619653906, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54010619653906 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 5723231 (mod 8388608): B = 54011185884946 (mod 79164837199872), clock 43, endpoint 21410114690 + 31381059609 z. -/
def route506 : Chain :=
  ⟨⟨54011185884946, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54011185884946 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 5723640 (mod 8388608): B = 54015045693202 (mod 79164837199872), clock 43, endpoint 192704802509 + 282429536481 z. -/
def route507 : Chain :=
  ⟨⟨54015045693202, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54015045693202 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 5724071 (mod 8388608): B = 54019113119506 (mod 79164837199872), clock 43, endpoint 21413257058 + 31381059609 z. -/
def route508 : Chain :=
  ⟨⟨54019113119506, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54019113119506 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 5724451 (mod 8388608): B = 54022699249426 (mod 79164837199872), clock 43, endpoint 192732107438 + 282429536481 z. -/
def route509 : Chain :=
  ⟨⟨54022699249426, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54022699249426 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 5724657 (mod 8388608): B = 54024643309330 (mod 79164837199872), clock 43, endpoint 21415449233 + 31381059609 z. -/
def route510 : Chain :=
  ⟨⟨54024643309330, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54024643309330 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 5725249 (mod 8388608): B = 54030230122258 (mod 79164837199872), clock 43, endpoint 21417663854 + 31381059609 z. -/
def route511 : Chain :=
  ⟨⟨54030230122258, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54030230122258 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 5725914 (mod 8388608): B = 54036505849618 (mod 79164837199872), clock 43, endpoint 21420151562 + 31381059609 z. -/
def route512 : Chain :=
  ⟨⟨54036505849618, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54036505849618 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 5726163 (mod 8388608): B = 54038855708434 (mod 79164837199872), clock 43, endpoint 578369242316 + 847288609443 z. -/
def route513 : Chain :=
  ⟨⟨54038855708434, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54038855708434 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 5726331 (mod 8388608): B = 54040441155346 (mod 79164837199872), clock 43, endpoint 192795403700 + 282429536481 z. -/
def route514 : Chain :=
  ⟨⟨54040441155346, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54040441155346 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 5726617 (mod 8388608): B = 54043140189970 (mod 79164837199872), clock 43, endpoint 64268344271 + 94143178827 z. -/
def route515 : Chain :=
  ⟨⟨54043140189970, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54043140189970 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 5726621 (mod 8388608): B = 54043177938706 (mod 79164837199872), clock 43, endpoint 64268389163 + 94143178827 z. -/
def route516 : Chain :=
  ⟨⟨54043177938706, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54043177938706 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 5726791 (mod 8388608): B = 54044782259986 (mod 79164837199872), clock 43, endpoint 64270297028 + 94143178827 z. -/
def route517 : Chain :=
  ⟨⟨54044782259986, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54044782259986 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 5726793 (mod 8388608): B = 54044801134354 (mod 79164837199872), clock 43, endpoint 64270319474 + 94143178827 z. -/
def route518 : Chain :=
  ⟨⟨54044801134354, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54044801134354 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 5728176 (mod 8388608): B = 54057852759826 (mod 79164837199872), clock 43, endpoint 192857521574 + 282429536481 z. -/
def route519 : Chain :=
  ⟨⟨54057852759826, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54057852759826 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 5728193 (mod 8388608): B = 54058013191954 (mod 79164837199872), clock 43, endpoint 578574281801 + 847288609443 z. -/
def route520 : Chain :=
  ⟨⟨54058013191954, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54058013191954 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 5728445 (mod 8388608): B = 54060391362322 (mod 79164837199872), clock 43, endpoint 192866578328 + 282429536481 z. -/
def route521 : Chain :=
  ⟨⟨54060391362322, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54060391362322 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 5728591 (mod 8388608): B = 54061769191186 (mod 79164837199872), clock 43, endpoint 21430165988 + 31381059609 z. -/
def route522 : Chain :=
  ⟨⟨54061769191186, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54061769191186 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 5728896 (mod 8388608): B = 54064647532306 (mod 79164837199872), clock 43, endpoint 192881762696 + 282429536481 z. -/
def route523 : Chain :=
  ⟨⟨54064647532306, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54064647532306 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 5728903 (mod 8388608): B = 54064713592594 (mod 79164837199872), clock 43, endpoint 21431333153 + 31381059609 z. -/
def route524 : Chain :=
  ⟨⟨54064713592594, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54064713592594 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 5728929 (mod 8388608): B = 54064958959378 (mod 79164837199872), clock 43, endpoint 578648621240 + 847288609443 z. -/
def route525 : Chain :=
  ⟨⟨54064958959378, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54064958959378 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 5729089 (mod 8388608): B = 54066468908818 (mod 79164837199872), clock 43, endpoint 64296086888 + 94143178827 z. -/
def route526 : Chain :=
  ⟨⟨54066468908818, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54066468908818 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 5729156 (mod 8388608): B = 54067101200146 (mod 79164837199872), clock 43, endpoint 578671549301 + 847288609443 z. -/
def route527 : Chain :=
  ⟨⟨54067101200146, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54067101200146 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 5729437 (mod 8388608): B = 54069753048850 (mod 79164837199872), clock 43, endpoint 21433330802 + 31381059609 z. -/
def route528 : Chain :=
  ⟨⟨54069753048850, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54069753048850 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 5729775 (mod 8388608): B = 54072942817042 (mod 79164837199872), clock 43, endpoint 21434595230 + 31381059609 z. -/
def route529 : Chain :=
  ⟨⟨54072942817042, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54072942817042 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 5729928 (mod 8388608): B = 54074386706194 (mod 79164837199872), clock 43, endpoint 192916508303 + 282429536481 z. -/
def route530 : Chain :=
  ⟨⟨54074386706194, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54074386706194 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 5730027 (mod 8388608): B = 54075320987410 (mod 79164837199872), clock 43, endpoint 578759524373 + 847288609443 z. -/
def route531 : Chain :=
  ⟨⟨54075320987410, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54075320987410 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 5730238 (mod 8388608): B = 54077312233234 (mod 79164837199872), clock 43, endpoint 64308981818 + 94143178827 z. -/
def route532 : Chain :=
  ⟨⟨54077312233234, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54077312233234 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 5731039 (mod 8388608): B = 54084871417618 (mod 79164837199872), clock 43, endpoint 64317971234 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨54084871417618, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54084871417618 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 5731144 (mod 8388608): B = 54085862321938 (mod 79164837199872), clock 43, endpoint 64319149622 + 94143178827 z. -/
def route534 : Chain :=
  ⟨⟨54085862321938, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54085862321938 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 5731736 (mod 8388608): B = 54091449134866 (mod 79164837199872), clock 43, endpoint 64325793485 + 94143178827 z. -/
def route535 : Chain :=
  ⟨⟨54091449134866, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54091449134866 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 5732584 (mod 8388608): B = 54099451866898 (mod 79164837199872), clock 43, endpoint 579017793320 + 847288609443 z. -/
def route536 : Chain :=
  ⟨⟨54099451866898, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54099451866898 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 5732814 (mod 8388608): B = 54101622419218 (mod 79164837199872), clock 43, endpoint 64337891600 + 94143178827 z. -/
def route537 : Chain :=
  ⟨⟨54101622419218, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54101622419218 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 5732942 (mod 8388608): B = 54102830378770 (mod 79164837199872), clock 43, endpoint 21446442704 + 31381059609 z. -/
def route538 : Chain :=
  ⟨⟨54102830378770, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54102830378770 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 5733252 (mod 8388608): B = 54105755905810 (mod 79164837199872), clock 43, endpoint 579085264442 + 847288609443 z. -/
def route539 : Chain :=
  ⟨⟨54105755905810, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54105755905810 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 5733609 (mod 8388608): B = 54109124980498 (mod 79164837199872), clock 43, endpoint 7149645965 + 10460353203 z. -/
def route540 : Chain :=
  ⟨⟨54109124980498, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54109124980498 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 5733665 (mod 8388608): B = 54109653462802 (mod 79164837199872), clock 43, endpoint 193042326458 + 282429536481 z. -/
def route541 : Chain :=
  ⟨⟨54109653462802, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54109653462802 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 5734396 (mod 8388608): B = 54116552044306 (mod 79164837199872), clock 43, endpoint 193066937930 + 282429536481 z. -/
def route542 : Chain :=
  ⟨⟨54116552044306, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54116552044306 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 5734659 (mod 8388608): B = 54119034023698 (mod 79164837199872), clock 43, endpoint 64358597558 + 94143178827 z. -/
def route543 : Chain :=
  ⟨⟨54119034023698, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54119034023698 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 5734745 (mod 8388608): B = 54119845621522 (mod 79164837199872), clock 43, endpoint 193078688141 + 282429536481 z. -/
def route544 : Chain :=
  ⟨⟨54119845621522, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54119845621522 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 5735060 (mod 8388608): B = 54122818334482 (mod 79164837199872), clock 43, endpoint 1737803642672 + 2541865828329 z. -/
def route545 : Chain :=
  ⟨⟨54122818334482, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54122818334482 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 5735325 (mod 8388608): B = 54125319188242 (mod 79164837199872), clock 43, endpoint 193098215711 + 282429536481 z. -/
def route546 : Chain :=
  ⟨⟨54125319188242, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54125319188242 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 5735356 (mod 8388608): B = 54125611740946 (mod 79164837199872), clock 43, endpoint 579297778274 + 847288609443 z. -/
def route547 : Chain :=
  ⟨⟨54125611740946, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54125611740946 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 5735734 (mod 8388608): B = 54129178996498 (mod 79164837199872), clock 43, endpoint 193111986014 + 282429536481 z. -/
def route548 : Chain :=
  ⟨⟨54129178996498, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54129178996498 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 5735773 (mod 8388608): B = 54129547046674 (mod 79164837199872), clock 43, endpoint 64371099692 + 94143178827 z. -/
def route549 : Chain :=
  ⟨⟨54129547046674, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54129547046674 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 5735775 (mod 8388608): B = 54129565921042 (mod 79164837199872), clock 43, endpoint 64371122138 + 94143178827 z. -/
def route550 : Chain :=
  ⟨⟨54129565921042, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54129565921042 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 5736067 (mod 8388608): B = 54132321578770 (mod 79164837199872), clock 43, endpoint 193123197533 + 282429536481 z. -/
def route551 : Chain :=
  ⟨⟨54132321578770, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54132321578770 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 5736137 (mod 8388608): B = 54132982181650 (mod 79164837199872), clock 43, endpoint 193125554309 + 282429536481 z. -/
def route552 : Chain :=
  ⟨⟨54132982181650, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54132982181650 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 5736179 (mod 8388608): B = 54133378543378 (mod 79164837199872), clock 43, endpoint 21458552042 + 31381059609 z. -/
def route553 : Chain :=
  ⟨⟨54133378543378, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54133378543378 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 5736321 (mod 8388608): B = 54134718623506 (mod 79164837199872), clock 43, endpoint 7153027751 + 10460353203 z. -/
def route554 : Chain :=
  ⟨⟨54134718623506, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54134718623506 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 5736427 (mod 8388608): B = 54135718965010 (mod 79164837199872), clock 43, endpoint 21459479789 + 31381059609 z. -/
def route555 : Chain :=
  ⟨⟨54135718965010, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54135718965010 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 5736434 (mod 8388608): B = 54135785025298 (mod 79164837199872), clock 43, endpoint 64378517924 + 94143178827 z. -/
def route556 : Chain :=
  ⟨⟨54135785025298, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54135785025298 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 5737134 (mod 8388608): B = 54142391054098 (mod 79164837199872), clock 43, endpoint 64386373844 + 94143178827 z. -/
def route557 : Chain :=
  ⟨⟨54142391054098, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54142391054098 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 5737147 (mod 8388608): B = 54142513737490 (mod 79164837199872), clock 43, endpoint 193159559216 + 282429536481 z. -/
def route558 : Chain :=
  ⟨⟨54142513737490, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54142513737490 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 5737284 (mod 8388608): B = 54143806631698 (mod 79164837199872), clock 43, endpoint 15646297912661 + 22876792454961 z. -/
def route559 : Chain :=
  ⟨⟨54143806631698, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54143806631698 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 5737287 (mod 8388608): B = 54143834943250 (mod 79164837199872), clock 43, endpoint 193164272768 + 282429536481 z. -/
def route560 : Chain :=
  ⟨⟨54143834943250, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54143834943250 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 5737449 (mod 8388608): B = 54145363767058 (mod 79164837199872), clock 43, endpoint 64389909008 + 94143178827 z. -/
def route561 : Chain :=
  ⟨⟨54145363767058, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54145363767058 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 5737479 (mod 8388608): B = 54145646882578 (mod 79164837199872), clock 43, endpoint 64390245689 + 94143178827 z. -/
def route562 : Chain :=
  ⟨⟨54145646882578, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54145646882578 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 5738515 (mod 8388608): B = 54155423805202 (mod 79164837199872), clock 43, endpoint 193205617346 + 282429536481 z. -/
def route563 : Chain :=
  ⟨⟨54155423805202, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54155423805202 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 5738863 (mod 8388608): B = 54158707945234 (mod 79164837199872), clock 43, endpoint 21468592655 + 31381059609 z. -/
def route564 : Chain :=
  ⟨⟨54158707945234, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54158707945234 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 5738907 (mod 8388608): B = 54159123181330 (mod 79164837199872), clock 43, endpoint 64406271764 + 94143178827 z. -/
def route565 : Chain :=
  ⟨⟨54159123181330, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54159123181330 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 5738939 (mod 8388608): B = 54159425171218 (mod 79164837199872), clock 43, endpoint 579659678021 + 847288609443 z. -/
def route566 : Chain :=
  ⟨⟨54159425171218, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54159425171218 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 5739273 (mod 8388608): B = 54162577190674 (mod 79164837199872), clock 43, endpoint 193231137863 + 282429536481 z. -/
def route567 : Chain :=
  ⟨⟨54162577190674, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54162577190674 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 5740091 (mod 8388608): B = 54170296807186 (mod 79164837199872), clock 43, endpoint 64419559490 + 94143178827 z. -/
def route568 : Chain :=
  ⟨⟨54170296807186, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54170296807186 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 5740237 (mod 8388608): B = 54171674636050 (mod 79164837199872), clock 43, endpoint 64421198012 + 94143178827 z. -/
def route569 : Chain :=
  ⟨⟨54171674636050, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54171674636050 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 5740368 (mod 8388608): B = 54172910907154 (mod 79164837199872), clock 43, endpoint 64422668189 + 94143178827 z. -/
def route570 : Chain :=
  ⟨⟨54172910907154, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54172910907154 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 5740667 (mod 8388608): B = 54175732625170 (mod 79164837199872), clock 43, endpoint 579834214094 + 847288609443 z. -/
def route571 : Chain :=
  ⟨⟨54175732625170, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54175732625170 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 5741207 (mod 8388608): B = 54180828704530 (mod 79164837199872), clock 43, endpoint 193296252206 + 282429536481 z. -/
def route572 : Chain :=
  ⟨⟨54180828704530, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54180828704530 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 5741398 (mod 8388608): B = 54182631206674 (mod 79164837199872), clock 43, endpoint 579908048510 + 847288609443 z. -/
def route573 : Chain :=
  ⟨⟨54182631206674, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54182631206674 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 5741602 (mod 8388608): B = 54184556392210 (mod 79164837199872), clock 43, endpoint 193309551155 + 282429536481 z. -/
def route574 : Chain :=
  ⟨⟨54184556392210, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54184556392210 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 5741857 (mod 8388608): B = 54186962874130 (mod 79164837199872), clock 43, endpoint 193318136552 + 282429536481 z. -/
def route575 : Chain :=
  ⟨⟨54186962874130, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54186962874130 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 5741950 (mod 8388608): B = 54187840532242 (mod 79164837199872), clock 43, endpoint 193321267697 + 282429536481 z. -/
def route576 : Chain :=
  ⟨⟨54187840532242, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54187840532242 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 5742125 (mod 8388608): B = 54189492039442 (mod 79164837199872), clock 43, endpoint 193327159637 + 282429536481 z. -/
def route577 : Chain :=
  ⟨⟨54189492039442, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54189492039442 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 5742553 (mod 8388608): B = 54193531154194 (mod 79164837199872), clock 43, endpoint 2386932959 + 3486784401 z. -/
def route578 : Chain :=
  ⟨⟨54193531154194, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54193531154194 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 5742882 (mod 8388608): B = 54196635987730 (mod 79164837199872), clock 43, endpoint 64450882163 + 94143178827 z. -/
def route579 : Chain :=
  ⟨⟨54196635987730, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54196635987730 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 5742936 (mod 8388608): B = 54197145595666 (mod 79164837199872), clock 43, endpoint 193354464566 + 282429536481 z. -/
def route580 : Chain :=
  ⟨⟨54197145595666, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54197145595666 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 5743913 (mod 8388608): B = 54206365724434 (mod 79164837199872), clock 43, endpoint 21487484270 + 31381059609 z. -/
def route581 : Chain :=
  ⟨⟨54206365724434, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54206365724434 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 5744144 (mod 8388608): B = 54208545713938 (mod 79164837199872), clock 43, endpoint 580185407342 + 847288609443 z. -/
def route582 : Chain :=
  ⟨⟨54208545713938, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54208545713938 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 5744318 (mod 8388608): B = 54210187783954 (mod 79164837199872), clock 43, endpoint 193400994053 + 282429536481 z. -/
def route583 : Chain :=
  ⟨⟨54210187783954, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54210187783954 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 5744402 (mod 8388608): B = 54210980507410 (mod 79164837199872), clock 43, endpoint 193403822183 + 282429536481 z. -/
def route584 : Chain :=
  ⟨⟨54210980507410, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54210980507410 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 5744840 (mod 8388608): B = 54215113994002 (mod 79164837199872), clock 43, endpoint 193418568866 + 282429536481 z. -/
def route585 : Chain :=
  ⟨⟨54215113994002, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54215113994002 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 5745262 (mod 8388608): B = 54219096485650 (mod 79164837199872), clock 43, endpoint 580298330567 + 847288609443 z. -/
def route586 : Chain :=
  ⟨⟨54219096485650, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54219096485650 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 5745373 (mod 8388608): B = 54220144013074 (mod 79164837199872), clock 43, endpoint 7164315335 + 10460353203 z. -/
def route587 : Chain :=
  ⟨⟨54220144013074, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54220144013074 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 5745521 (mod 8388608): B = 54221540716306 (mod 79164837199872), clock 43, endpoint 64480498976 + 94143178827 z. -/
def route588 : Chain :=
  ⟨⟨54221540716306, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54221540716306 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 5745927 (mod 8388608): B = 54225372213010 (mod 79164837199872), clock 43, endpoint 7165006157 + 10460353203 z. -/
def route589 : Chain :=
  ⟨⟨54225372213010, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54225372213010 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 5746251 (mod 8388608): B = 54228429860626 (mod 79164837199872), clock 43, endpoint 64488691577 + 94143178827 z. -/
def route590 : Chain :=
  ⟨⟨54228429860626, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54228429860626 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 5746436 (mod 8388608): B = 54230175739666 (mod 79164837199872), clock 43, endpoint 1741250730158 + 2541865828329 z. -/
def route591 : Chain :=
  ⟨⟨54230175739666, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54230175739666 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 5746670 (mod 8388608): B = 54232384040722 (mod 79164837199872), clock 43, endpoint 64493393906 + 94143178827 z. -/
def route592 : Chain :=
  ⟨⟨54232384040722, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54232384040722 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 5747137 (mod 8388608): B = 54236791205650 (mod 79164837199872), clock 43, endpoint 193495904777 + 282429536481 z. -/
def route593 : Chain :=
  ⟨⟨54236791205650, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54236791205650 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 5747160 (mod 8388608): B = 54237008260882 (mod 79164837199872), clock 43, endpoint 64498893050 + 94143178827 z. -/
def route594 : Chain :=
  ⟨⟨54237008260882, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54237008260882 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 5747218 (mod 8388608): B = 54237555617554 (mod 79164837199872), clock 43, endpoint 193498631903 + 282429536481 z. -/
def route595 : Chain :=
  ⟨⟨54237555617554, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54237555617554 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 5747485 (mod 8388608): B = 54240075345682 (mod 79164837199872), clock 43, endpoint 1741568591873 + 2541865828329 z. -/
def route596 : Chain :=
  ⟨⟨54240075345682, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54240075345682 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 5747771 (mod 8388608): B = 54242774380306 (mod 79164837199872), clock 43, endpoint 21501916715 + 31381059609 z. -/
def route597 : Chain :=
  ⟨⟨54242774380306, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54242774380306 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 5748182 (mod 8388608): B = 54246653062930 (mod 79164837199872), clock 43, endpoint 193531088072 + 282429536481 z. -/
def route598 : Chain :=
  ⟨⟨54246653062930, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54246653062930 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 5748251 (mod 8388608): B = 54247304228626 (mod 79164837199872), clock 43, endpoint 193533411179 + 282429536481 z. -/
def route599 : Chain :=
  ⟨⟨54247304228626, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54247304228626 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 5748257 (mod 8388608): B = 54247360851730 (mod 79164837199872), clock 43, endpoint 580600839563 + 847288609443 z. -/
def route600 : Chain :=
  ⟨⟨54247360851730, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54247360851730 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 5748514 (mod 8388608): B = 54249786208018 (mod 79164837199872), clock 43, endpoint 64514088641 + 94143178827 z. -/
def route601 : Chain :=
  ⟨⟨54249786208018, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54249786208018 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 5749038 (mod 8388608): B = 54254731292434 (mod 79164837199872), clock 43, endpoint 64519969358 + 94143178827 z. -/
def route602 : Chain :=
  ⟨⟨54254731292434, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54254731292434 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 5749071 (mod 8388608): B = 54255042719506 (mod 79164837199872), clock 43, endpoint 64520339708 + 94143178827 z. -/
def route603 : Chain :=
  ⟨⟨54255042719506, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54255042719506 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 5749140 (mod 8388608): B = 54255693885202 (mod 79164837199872), clock 43, endpoint 64521114077 + 94143178827 z. -/
def route604 : Chain :=
  ⟨⟨54255693885202, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54255693885202 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 5749517 (mod 8388608): B = 54259251703570 (mod 79164837199872), clock 43, endpoint 7169482784 + 10460353203 z. -/
def route605 : Chain :=
  ⟨⟨54259251703570, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54259251703570 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 5749581 (mod 8388608): B = 54259855683346 (mod 79164837199872), clock 43, endpoint 2389854197 + 3486784401 z. -/
def route606 : Chain :=
  ⟨⟨54259855683346, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54259855683346 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 5749853 (mod 8388608): B = 54262422597394 (mod 79164837199872), clock 43, endpoint 1742286129077 + 2541865828329 z. -/
def route607 : Chain :=
  ⟨⟨54262422597394, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54262422597394 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 5750142 (mod 8388608): B = 54265149943570 (mod 79164837199872), clock 43, endpoint 193597077791 + 282429536481 z. -/
def route608 : Chain :=
  ⟨⟨54265149943570, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54265149943570 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 5750314 (mod 8388608): B = 54266773139218 (mod 79164837199872), clock 43, endpoint 21511429859 + 31381059609 z. -/
def route609 : Chain :=
  ⟨⟨54266773139218, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54266773139218 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 5750514 (mod 8388608): B = 54268660576018 (mod 79164837199872), clock 43, endpoint 193609602371 + 282429536481 z. -/
def route610 : Chain :=
  ⟨⟨54268660576018, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54268660576018 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 5750569 (mod 8388608): B = 54269179621138 (mod 79164837199872), clock 43, endpoint 64537151375 + 94143178827 z. -/
def route611 : Chain :=
  ⟨⟨54269179621138, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54269179621138 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 5751194 (mod 8388608): B = 54275077861138 (mod 79164837199872), clock 43, endpoint 64544165588 + 94143178827 z. -/
def route612 : Chain :=
  ⟨⟨54275077861138, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54275077861138 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 5751331 (mod 8388608): B = 54276370755346 (mod 79164837199872), clock 43, endpoint 580911327929 + 847288609443 z. -/
def route613 : Chain :=
  ⟨⟨54276370755346, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54276370755346 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 5751369 (mod 8388608): B = 54276729368338 (mod 79164837199872), clock 43, endpoint 64546129568 + 94143178827 z. -/
def route614 : Chain :=
  ⟨⟨54276729368338, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54276729368338 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 5751419 (mod 8388608): B = 54277201227538 (mod 79164837199872), clock 43, endpoint 193640072114 + 282429536481 z. -/
def route615 : Chain :=
  ⟨⟨54277201227538, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54277201227538 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 5751471 (mod 8388608): B = 54277691961106 (mod 79164837199872), clock 43, endpoint 2390639789 + 3486784401 z. -/
def route616 : Chain :=
  ⟨⟨54277691961106, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54277691961106 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 5751498 (mod 8388608): B = 54277946765074 (mod 79164837199872), clock 43, endpoint 21515859101 + 31381059609 z. -/
def route617 : Chain :=
  ⟨⟨54277946765074, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54277946765074 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 5751645 (mod 8388608): B = 54279334031122 (mod 79164837199872), clock 43, endpoint 580943043398 + 847288609443 z. -/
def route618 : Chain :=
  ⟨⟨54279334031122, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54279334031122 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 5751720 (mod 8388608): B = 54280041819922 (mod 79164837199872), clock 43, endpoint 193650206249 + 282429536481 z. -/
def route619 : Chain :=
  ⟨⟨54280041819922, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54280041819922 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 5751766 (mod 8388608): B = 54280475930386 (mod 79164837199872), clock 43, endpoint 1742865794885 + 2541865828329 z. -/
def route620 : Chain :=
  ⟨⟨54280475930386, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54280475930386 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 5752259 (mod 8388608): B = 54285128462098 (mod 79164837199872), clock 43, endpoint 581005060265 + 847288609443 z. -/
def route621 : Chain :=
  ⟨⟨54285128462098, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54285128462098 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 5752673 (mod 8388608): B = 54289035456274 (mod 79164837199872), clock 43, endpoint 193682292068 + 282429536481 z. -/
def route622 : Chain :=
  ⟨⟨54289035456274, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54289035456274 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 5752749 (mod 8388608): B = 54289752682258 (mod 79164837199872), clock 43, endpoint 21520538984 + 31381059609 z. -/
def route623 : Chain :=
  ⟨⟨54289752682258, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54289752682258 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 5752762 (mod 8388608): B = 54289875365650 (mod 79164837199872), clock 43, endpoint 64561762847 + 94143178827 z. -/
def route624 : Chain :=
  ⟨⟨54289875365650, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54289875365650 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 5753551 (mod 8388608): B = 54297321303826 (mod 79164837199872), clock 43, endpoint 21523539197 + 31381059609 z. -/
def route625 : Chain :=
  ⟨⟨54297321303826, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54297321303826 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 5753752 (mod 8388608): B = 54299218177810 (mod 79164837199872), clock 43, endpoint 193718620082 + 282429536481 z. -/
def route626 : Chain :=
  ⟨⟨54299218177810, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54299218177810 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 5753863 (mod 8388608): B = 54300265705234 (mod 79164837199872), clock 43, endpoint 21524706362 + 31381059609 z. -/
def route627 : Chain :=
  ⟨⟨54300265705234, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54300265705234 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 5753949 (mod 8388608): B = 54301077303058 (mod 79164837199872), clock 43, endpoint 64575084242 + 94143178827 z. -/
def route628 : Chain :=
  ⟨⟨54301077303058, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54301077303058 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 5754111 (mod 8388608): B = 54302606126866 (mod 79164837199872), clock 43, endpoint 21525634109 + 31381059609 z. -/
def route629 : Chain :=
  ⟨⟨54302606126866, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54302606126866 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 5754116 (mod 8388608): B = 54302653312786 (mod 79164837199872), clock 43, endpoint 581192625944 + 847288609443 z. -/
def route630 : Chain :=
  ⟨⟨54302653312786, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54302653312786 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 5754465 (mod 8388608): B = 54305946890002 (mod 79164837199872), clock 43, endpoint 581227876577 + 847288609443 z. -/
def route631 : Chain :=
  ⟨⟨54305946890002, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54305946890002 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 5754538 (mod 8388608): B = 54306635804434 (mod 79164837199872), clock 43, endpoint 64581694436 + 94143178827 z. -/
def route632 : Chain :=
  ⟨⟨54306635804434, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54306635804434 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 5754907 (mod 8388608): B = 54310118125330 (mod 79164837199872), clock 43, endpoint 21528611876 + 31381059609 z. -/
def route633 : Chain :=
  ⟨⟨54310118125330, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54310118125330 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 5755151 (mod 8388608): B = 54312420798226 (mod 79164837199872), clock 43, endpoint 7176508220 + 10460353203 z. -/
def route634 : Chain :=
  ⟨⟨54312420798226, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54312420798226 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 5755562 (mod 8388608): B = 54316299480850 (mod 79164837199872), clock 43, endpoint 193779559568 + 282429536481 z. -/
def route635 : Chain :=
  ⟨⟨54316299480850, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54316299480850 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 5755709 (mod 8388608): B = 54317686746898 (mod 79164837199872), clock 43, endpoint 21531612089 + 31381059609 z. -/
def route636 : Chain :=
  ⟨⟨54317686746898, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54317686746898 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 5755755 (mod 8388608): B = 54318120857362 (mod 79164837199872), clock 43, endpoint 1744074517808 + 2541865828329 z. -/
def route637 : Chain :=
  ⟨⟨54318120857362, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54318120857362 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 5755994 (mod 8388608): B = 54320376344338 (mod 79164837199872), clock 43, endpoint 193794104240 + 282429536481 z. -/
def route638 : Chain :=
  ⟨⟨54320376344338, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54320376344338 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 5756014 (mod 8388608): B = 54320565088018 (mod 79164837199872), clock 43, endpoint 193794777605 + 282429536481 z. -/
def route639 : Chain :=
  ⟨⟨54320565088018, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54320565088018 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 5756266 (mod 8388608): B = 54322943258386 (mod 79164837199872), clock 43, endpoint 21533695778 + 31381059609 z. -/
def route640 : Chain :=
  ⟨⟨54322943258386, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54322943258386 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 5756732 (mod 8388608): B = 54327340986130 (mod 79164837199872), clock 43, endpoint 1744370562503 + 2541865828329 z. -/
def route641 : Chain :=
  ⟨⟨54327340986130, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54327340986130 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 5757033 (mod 8388608): B = 54330181578514 (mod 79164837199872), clock 43, endpoint 193829085533 + 282429536481 z. -/
def route642 : Chain :=
  ⟨⟨54330181578514, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54330181578514 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 5757128 (mod 8388608): B = 54331078110994 (mod 79164837199872), clock 43, endpoint 193832284007 + 282429536481 z. -/
def route643 : Chain :=
  ⟨⟨54331078110994, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54331078110994 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 5758172 (mod 8388608): B = 54340930531090 (mod 79164837199872), clock 43, endpoint 193867433633 + 282429536481 z. -/
def route644 : Chain :=
  ⟨⟨54340930531090, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54340930531090 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 5758212 (mod 8388608): B = 54341308018450 (mod 79164837199872), clock 43, endpoint 581606341085 + 847288609443 z. -/
def route645 : Chain :=
  ⟨⟨54341308018450, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54341308018450 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 5758354 (mod 8388608): B = 54342648098578 (mod 79164837199872), clock 43, endpoint 21541506806 + 31381059609 z. -/
def route646 : Chain :=
  ⟨⟨54342648098578, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54342648098578 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 5758418 (mod 8388608): B = 54343252078354 (mod 79164837199872), clock 43, endpoint 193875716018 + 282429536481 z. -/
def route647 : Chain :=
  ⟨⟨54343252078354, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54343252078354 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 5758509 (mod 8388608): B = 54344110862098 (mod 79164837199872), clock 43, endpoint 193878779825 + 282429536481 z. -/
def route648 : Chain :=
  ⟨⟨54344110862098, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54344110862098 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 5758669 (mod 8388608): B = 54345620811538 (mod 79164837199872), clock 43, endpoint 21542685194 + 31381059609 z. -/
def route649 : Chain :=
  ⟨⟨54345620811538, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54345620811538 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 5759086 (mod 8388608): B = 54349556117266 (mod 79164837199872), clock 43, endpoint 581694619169 + 847288609443 z. -/
def route650 : Chain :=
  ⟨⟨54349556117266, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54349556117266 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 5759105 (mod 8388608): B = 54349735423762 (mod 79164837199872), clock 43, endpoint 64632948698 + 94143178827 z. -/
def route651 : Chain :=
  ⟨⟨54349735423762, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54349735423762 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 5759320 (mod 8388608): B = 54351764418322 (mod 79164837199872), clock 43, endpoint 1745154762788 + 2541865828329 z. -/
def route652 : Chain :=
  ⟨⟨54351764418322, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54351764418322 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 5759428 (mod 8388608): B = 54352783634194 (mod 79164837199872), clock 43, endpoint 1745187488300 + 2541865828329 z. -/
def route653 : Chain :=
  ⟨⟨54352783634194, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54352783634194 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 5759844 (mod 8388608): B = 54356709502738 (mod 79164837199872), clock 43, endpoint 193923726905 + 282429536481 z. -/
def route654 : Chain :=
  ⟨⟨54356709502738, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54356709502738 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 5760132 (mod 8388608): B = 54359427411730 (mod 79164837199872), clock 43, endpoint 1745400810170 + 2541865828329 z. -/
def route655 : Chain :=
  ⟨⟨54359427411730, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54359427411730 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 5760208 (mod 8388608): B = 54360144637714 (mod 79164837199872), clock 43, endpoint 581807946413 + 847288609443 z. -/
def route656 : Chain :=
  ⟨⟨54360144637714, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54360144637714 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 5760423 (mod 8388608): B = 54362173632274 (mod 79164837199872), clock 43, endpoint 64647740270 + 94143178827 z. -/
def route657 : Chain :=
  ⟨⟨54362173632274, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54362173632274 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 5760470 (mod 8388608): B = 54362617179922 (mod 79164837199872), clock 43, endpoint 193944803213 + 282429536481 z. -/
def route658 : Chain :=
  ⟨⟨54362617179922, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54362617179922 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 5760735 (mod 8388608): B = 54365118033682 (mod 79164837199872), clock 43, endpoint 64651241765 + 94143178827 z. -/
def route659 : Chain :=
  ⟨⟨54365118033682, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54365118033682 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 5761038 (mod 8388608): B = 54367977500434 (mod 79164837199872), clock 43, endpoint 193963926764 + 282429536481 z. -/
def route660 : Chain :=
  ⟨⟨54367977500434, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54367977500434 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 5761247 (mod 8388608): B = 54369949871890 (mod 79164837199872), clock 43, endpoint 193970963423 + 282429536481 z. -/
def route661 : Chain :=
  ⟨⟨54369949871890, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54369949871890 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 5761314 (mod 8388608): B = 54370582163218 (mod 79164837199872), clock 43, endpoint 21552579911 + 31381059609 z. -/
def route662 : Chain :=
  ⟨⟨54370582163218, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54370582163218 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 5761636 (mod 8388608): B = 54373620936466 (mod 79164837199872), clock 43, endpoint 581952181088 + 847288609443 z. -/
def route663 : Chain :=
  ⟨⟨54373620936466, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54373620936466 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 5762299 (mod 8388608): B = 54379877789458 (mod 79164837199872), clock 43, endpoint 64668794132 + 94143178827 z. -/
def route664 : Chain :=
  ⟨⟨54379877789458, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54379877789458 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 5763307 (mod 8388608): B = 54389390470930 (mod 79164837199872), clock 43, endpoint 582120959897 + 847288609443 z. -/
def route665 : Chain :=
  ⟨⟨54389390470930, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54389390470930 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 5763687 (mod 8388608): B = 54392976600850 (mod 79164837199872), clock 43, endpoint 7187152367 + 10460353203 z. -/
def route666 : Chain :=
  ⟨⟨54392976600850, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54392976600850 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 5763707 (mod 8388608): B = 54393165344530 (mod 79164837199872), clock 43, endpoint 194053787255 + 282429536481 z. -/
def route667 : Chain :=
  ⟨⟨54393165344530, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54393165344530 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 5764169 (mod 8388608): B = 54397525323538 (mod 79164837199872), clock 43, endpoint 21563260220 + 31381059609 z. -/
def route668 : Chain :=
  ⟨⟨54397525323538, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54397525323538 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 5764867 (mod 8388608): B = 54404112477970 (mod 79164837199872), clock 43, endpoint 194092842395 + 282429536481 z. -/
def route669 : Chain :=
  ⟨⟨54404112477970, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54404112477970 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 5765014 (mod 8388608): B = 54405499744018 (mod 79164837199872), clock 43, endpoint 64699263875 + 94143178827 z. -/
def route670 : Chain :=
  ⟨⟨54405499744018, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54405499744018 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 5765038 (mod 8388608): B = 54405726236434 (mod 79164837199872), clock 43, endpoint 21566511074 + 31381059609 z. -/
def route671 : Chain :=
  ⟨⟨54405726236434, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54405726236434 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 5765366 (mod 8388608): B = 54408821632786 (mod 79164837199872), clock 43, endpoint 194109642839 + 282429536481 z. -/
def route672 : Chain :=
  ⟨⟨54408821632786, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54408821632786 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 5765395 (mod 8388608): B = 54409095311122 (mod 79164837199872), clock 43, endpoint 582331857653 + 847288609443 z. -/
def route673 : Chain :=
  ⟨⟨54409095311122, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54409095311122 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 5765815 (mod 8388608): B = 54413058928402 (mod 79164837199872), clock 43, endpoint 64708253291 + 94143178827 z. -/
def route674 : Chain :=
  ⟨⟨54413058928402, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54413058928402 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 5766527 (mod 8388608): B = 54419778203410 (mod 79164837199872), clock 43, endpoint 194148731648 + 282429536481 z. -/
def route675 : Chain :=
  ⟨⟨54419778203410, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54419778203410 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 5766528 (mod 8388608): B = 54419787640594 (mod 79164837199872), clock 43, endpoint 194148765317 + 282429536481 z. -/
def route676 : Chain :=
  ⟨⟨54419787640594, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54419787640594 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 5766562 (mod 8388608): B = 54420108504850 (mod 79164837199872), clock 43, endpoint 194149910036 + 282429536481 z. -/
def route677 : Chain :=
  ⟨⟨54420108504850, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54420108504850 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 5766720 (mod 8388608): B = 54421599579922 (mod 79164837199872), clock 43, endpoint 64718409872 + 94143178827 z. -/
def route678 : Chain :=
  ⟨⟨54421599579922, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54421599579922 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 5766887 (mod 8388608): B = 54423175589650 (mod 79164837199872), clock 43, endpoint 21573428024 + 31381059609 z. -/
def route679 : Chain :=
  ⟨⟨54423175589650, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54423175589650 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 5766894 (mod 8388608): B = 54423241649938 (mod 79164837199872), clock 43, endpoint 64720362629 + 94143178827 z. -/
def route680 : Chain :=
  ⟨⟨54423241649938, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54423241649938 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 5767126 (mod 8388608): B = 54425431076626 (mod 79164837199872), clock 43, endpoint 21574322102 + 31381059609 z. -/
def route681 : Chain :=
  ⟨⟨54425431076626, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54425431076626 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 5767314 (mod 8388608): B = 54427205267218 (mod 79164837199872), clock 43, endpoint 64725076181 + 94143178827 z. -/
def route682 : Chain :=
  ⟨⟨54427205267218, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54427205267218 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 5767794 (mod 8388608): B = 54431735115538 (mod 79164837199872), clock 43, endpoint 21576821033 + 31381059609 z. -/
def route683 : Chain :=
  ⟨⟨54431735115538, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54431735115538 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 5767936 (mod 8388608): B = 54433075195666 (mod 79164837199872), clock 43, endpoint 582588510527 + 847288609443 z. -/
def route684 : Chain :=
  ⟨⟨54433075195666, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54433075195666 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 5768032 (mod 8388608): B = 54433981165330 (mod 79164837199872), clock 43, endpoint 7192570457 + 10460353203 z. -/
def route685 : Chain :=
  ⟨⟨54433981165330, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54433981165330 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 5768167 (mod 8388608): B = 54435255185170 (mod 79164837199872), clock 43, endpoint 194203947539 + 282429536481 z. -/
def route686 : Chain :=
  ⟨⟨54435255185170, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54435255185170 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 5768199 (mod 8388608): B = 54435557175058 (mod 79164837199872), clock 43, endpoint 194205024920 + 282429536481 z. -/
def route687 : Chain :=
  ⟨⟨54435557175058, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54435557175058 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 5768352 (mod 8388608): B = 54437001064210 (mod 79164837199872), clock 43, endpoint 194210176157 + 282429536481 z. -/
def route688 : Chain :=
  ⟨⟨54437001064210, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54437001064210 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 5768579 (mod 8388608): B = 54439143304978 (mod 79164837199872), clock 43, endpoint 582653456531 + 847288609443 z. -/
def route689 : Chain :=
  ⟨⟨54439143304978, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54439143304978 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 5768662 (mod 8388608): B = 54439926591250 (mod 79164837199872), clock 43, endpoint 194220613307 + 282429536481 z. -/
def route690 : Chain :=
  ⟨⟨54439926591250, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54439926591250 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 5768686 (mod 8388608): B = 54440153083666 (mod 79164837199872), clock 43, endpoint 194221421345 + 282429536481 z. -/
def route691 : Chain :=
  ⟨⟨54440153083666, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54440153083666 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 5768790 (mod 8388608): B = 54441134550802 (mod 79164837199872), clock 43, endpoint 194224922840 + 282429536481 z. -/
def route692 : Chain :=
  ⟨⟨54441134550802, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54441134550802 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 5769053 (mod 8388608): B = 54443616530194 (mod 79164837199872), clock 43, endpoint 64744592528 + 94143178827 z. -/
def route693 : Chain :=
  ⟨⟨54443616530194, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54443616530194 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 5769321 (mod 8388608): B = 54446145695506 (mod 79164837199872), clock 43, endpoint 7194177803 + 10460353203 z. -/
def route694 : Chain :=
  ⟨⟨54446145695506, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54446145695506 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 5769529 (mod 8388608): B = 54448108629778 (mod 79164837199872), clock 43, endpoint 21583311518 + 31381059609 z. -/
def route695 : Chain :=
  ⟨⟨54448108629778, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54448108629778 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 5769959 (mod 8388608): B = 54452166618898 (mod 79164837199872), clock 43, endpoint 64754760332 + 94143178827 z. -/
def route696 : Chain :=
  ⟨⟨54452166618898, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54452166618898 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 5770014 (mod 8388608): B = 54452685664018 (mod 79164837199872), clock 43, endpoint 582798398237 + 847288609443 z. -/
def route697 : Chain :=
  ⟨⟨54452685664018, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54452685664018 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 5770167 (mod 8388608): B = 54454129553170 (mod 79164837199872), clock 43, endpoint 64757094662 + 94143178827 z. -/
def route698 : Chain :=
  ⟨⟨54454129553170, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54454129553170 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 5770450 (mod 8388608): B = 54456800276242 (mod 79164837199872), clock 43, endpoint 582842436275 + 847288609443 z. -/
def route699 : Chain :=
  ⟨⟨54456800276242, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54456800276242 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 5770556 (mod 8388608): B = 54457800617746 (mod 79164837199872), clock 43, endpoint 1748559428309 + 2541865828329 z. -/
def route700 : Chain :=
  ⟨⟨54457800617746, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54457800617746 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 5770619 (mod 8388608): B = 54458395160338 (mod 79164837199872), clock 43, endpoint 64762167341 + 94143178827 z. -/
def route701 : Chain :=
  ⟨⟨54458395160338, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54458395160338 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 5770878 (mod 8388608): B = 54460839390994 (mod 79164837199872), clock 43, endpoint 194295222092 + 282429536481 z. -/
def route702 : Chain :=
  ⟨⟨54460839390994, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54460839390994 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 5771278 (mod 8388608): B = 54464614264594 (mod 79164837199872), clock 43, endpoint 582926068145 + 847288609443 z. -/
def route703 : Chain :=
  ⟨⟨54464614264594, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54464614264594 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 5771516 (mod 8388608): B = 54466860314386 (mod 79164837199872), clock 43, endpoint 194316702419 + 282429536481 z. -/
def route704 : Chain :=
  ⟨⟨54466860314386, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54466860314386 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 5771828 (mod 8388608): B = 54469804715794 (mod 79164837199872), clock 43, endpoint 582981620714 + 847288609443 z. -/
def route705 : Chain :=
  ⟨⟨54469804715794, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54469804715794 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 5771899 (mod 8388608): B = 54470474755858 (mod 79164837199872), clock 43, endpoint 194329597349 + 282429536481 z. -/
def route706 : Chain :=
  ⟨⟨54470474755858, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54470474755858 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 5772696 (mod 8388608): B = 54477996191506 (mod 79164837199872), clock 43, endpoint 21595158992 + 31381059609 z. -/
def route707 : Chain :=
  ⟨⟨54477996191506, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54477996191506 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 5773142 (mod 8388608): B = 54482205175570 (mod 79164837199872), clock 43, endpoint 194371446953 + 282429536481 z. -/
def route708 : Chain :=
  ⟨⟨54482205175570, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54482205175570 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 5773200 (mod 8388608): B = 54482752532242 (mod 79164837199872), clock 43, endpoint 583120199126 + 847288609443 z. -/
def route709 : Chain :=
  ⟨⟨54482752532242, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54482752532242 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 5773474 (mod 8388608): B = 54485338320658 (mod 79164837199872), clock 43, endpoint 64794208268 + 94143178827 z. -/
def route710 : Chain :=
  ⟨⟨54485338320658, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54485338320658 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 5773579 (mod 8388608): B = 54486329224978 (mod 79164837199872), clock 43, endpoint 7199487407 + 10460353203 z. -/
def route711 : Chain :=
  ⟨⟨54486329224978, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54486329224978 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 5773726 (mod 8388608): B = 54487716491026 (mod 79164837199872), clock 43, endpoint 583173327584 + 847288609443 z. -/
def route712 : Chain :=
  ⟨⟨54487716491026, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54487716491026 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 5774507 (mod 8388608): B = 54495086931730 (mod 79164837199872), clock 43, endpoint 21601933787 + 31381059609 z. -/
def route713 : Chain :=
  ⟨⟨54495086931730, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54495086931730 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 5774638 (mod 8388608): B = 54496323202834 (mod 79164837199872), clock 43, endpoint 194421814616 + 282429536481 z. -/
def route714 : Chain :=
  ⟨⟨54496323202834, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54496323202834 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 5774847 (mod 8388608): B = 54498295574290 (mod 79164837199872), clock 43, endpoint 194428851275 + 282429536481 z. -/
def route715 : Chain :=
  ⟨⟨54498295574290, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54498295574290 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 5775145 (mod 8388608): B = 54501107855122 (mod 79164837199872), clock 43, endpoint 64812961469 + 94143178827 z. -/
def route716 : Chain :=
  ⟨⟨54501107855122, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54501107855122 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 5775474 (mod 8388608): B = 54504212688658 (mod 79164837199872), clock 43, endpoint 194449961252 + 282429536481 z. -/
def route717 : Chain :=
  ⟨⟨54504212688658, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54504212688658 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 5775551 (mod 8388608): B = 54504939351826 (mod 79164837199872), clock 43, endpoint 21605839301 + 31381059609 z. -/
def route718 : Chain :=
  ⟨⟨54504939351826, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54504939351826 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 5775956 (mod 8388608): B = 54508761411346 (mod 79164837199872), clock 43, endpoint 1750195704014 + 2541865828329 z. -/
def route719 : Chain :=
  ⟨⟨54508761411346, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54508761411346 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 5776082 (mod 8388608): B = 54509950496530 (mod 79164837199872), clock 43, endpoint 583411294595 + 847288609443 z. -/
def route720 : Chain :=
  ⟨⟨54509950496530, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54509950496530 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 5776207 (mod 8388608): B = 54511130144530 (mod 79164837199872), clock 43, endpoint 194474640062 + 282429536481 z. -/
def route721 : Chain :=
  ⟨⟨54511130144530, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54511130144530 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 5776244 (mod 8388608): B = 54511479320338 (mod 79164837199872), clock 43, endpoint 583427657351 + 847288609443 z. -/
def route722 : Chain :=
  ⟨⟨54511479320338, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54511479320338 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 5776320 (mod 8388608): B = 54512196546322 (mod 79164837199872), clock 43, endpoint 194478444569 + 282429536481 z. -/
def route723 : Chain :=
  ⟨⟨54512196546322, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54512196546322 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 5776500 (mod 8388608): B = 54513895239442 (mod 79164837199872), clock 43, endpoint 583453514549 + 847288609443 z. -/
def route724 : Chain :=
  ⟨⟨54513895239442, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54513895239442 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 5776529 (mod 8388608): B = 54514168917778 (mod 79164837199872), clock 43, endpoint 194485481228 + 282429536481 z. -/
def route725 : Chain :=
  ⟨⟨54514168917778, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54514168917778 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 5776711 (mod 8388608): B = 54515886485266 (mod 79164837199872), clock 43, endpoint 64830536282 + 94143178827 z. -/
def route726 : Chain :=
  ⟨⟨54515886485266, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54515886485266 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 5776874 (mod 8388608): B = 54517424746258 (mod 79164837199872), clock 43, endpoint 7203596177 + 10460353203 z. -/
def route727 : Chain :=
  ⟨⟨54517424746258, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54517424746258 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 5777040 (mod 8388608): B = 54518991318802 (mod 79164837199872), clock 43, endpoint 194502685691 + 282429536481 z. -/
def route728 : Chain :=
  ⟨⟨54518991318802, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54518991318802 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 5777407 (mod 8388608): B = 54522454765330 (mod 79164837199872), clock 43, endpoint 64838347310 + 94143178827 z. -/
def route729 : Chain :=
  ⟨⟨54522454765330, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54522454765330 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 5777792 (mod 8388608): B = 54526088081170 (mod 79164837199872), clock 43, endpoint 64842668066 + 94143178827 z. -/
def route730 : Chain :=
  ⟨⟨54526088081170, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54526088081170 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 5777956 (mod 8388608): B = 54527635779346 (mod 79164837199872), clock 43, endpoint 194533525784 + 282429536481 z. -/
def route731 : Chain :=
  ⟨⟨54527635779346, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54527635779346 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 5778107 (mod 8388608): B = 54529060794130 (mod 79164837199872), clock 43, endpoint 64846203230 + 94143178827 z. -/
def route732 : Chain :=
  ⟨⟨54529060794130, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54529060794130 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 5778793 (mod 8388608): B = 54535534702354 (mod 79164837199872), clock 43, endpoint 7205989115 + 10460353203 z. -/
def route733 : Chain :=
  ⟨⟨54535534702354, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54535534702354 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 5778884 (mod 8388608): B = 54536393486098 (mod 79164837199872), clock 43, endpoint 1751082929066 + 2541865828329 z. -/
def route734 : Chain :=
  ⟨⟨54536393486098, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54536393486098 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 5779092 (mod 8388608): B = 54538356420370 (mod 79164837199872), clock 43, endpoint 583715318660 + 847288609443 z. -/
def route735 : Chain :=
  ⟨⟨54538356420370, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54538356420370 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 5779233 (mod 8388608): B = 54539687063314 (mod 79164837199872), clock 43, endpoint 194576520107 + 282429536481 z. -/
def route736 : Chain :=
  ⟨⟨54539687063314, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54539687063314 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 5779275 (mod 8388608): B = 54540083425042 (mod 79164837199872), clock 43, endpoint 21619770464 + 31381059609 z. -/
def route737 : Chain :=
  ⟨⟨54540083425042, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54540083425042 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 5779434 (mod 8388608): B = 54541583937298 (mod 79164837199872), clock 43, endpoint 64861095809 + 94143178827 z. -/
def route738 : Chain :=
  ⟨⟨54541583937298, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54541583937298 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 5780347 (mod 8388608): B = 54550200086290 (mod 79164837199872), clock 43, endpoint 194614026509 + 282429536481 z. -/
def route739 : Chain :=
  ⟨⟨54550200086290, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54550200086290 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 5780577 (mod 8388608): B = 54552370638610 (mod 79164837199872), clock 43, endpoint 64873923401 + 94143178827 z. -/
def route740 : Chain :=
  ⟨⟨54552370638610, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54552370638610 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 5780590 (mod 8388608): B = 54552493322002 (mod 79164837199872), clock 43, endpoint 1751599870985 + 2541865828329 z. -/
def route741 : Chain :=
  ⟨⟨54552493322002, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54552493322002 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 5781132 (mod 8388608): B = 54557608275730 (mod 79164837199872), clock 43, endpoint 64880152022 + 94143178827 z. -/
def route742 : Chain :=
  ⟨⟨54557608275730, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54557608275730 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 5781577 (mod 8388608): B = 54561807822610 (mod 79164837199872), clock 43, endpoint 194655438425 + 282429536481 z. -/
def route743 : Chain :=
  ⟨⟨54561807822610, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54561807822610 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 5781623 (mod 8388608): B = 54562241933074 (mod 79164837199872), clock 43, endpoint 194656987163 + 282429536481 z. -/
def route744 : Chain :=
  ⟨⟨54562241933074, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54562241933074 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 5782143 (mod 8388608): B = 54567149268754 (mod 79164837199872), clock 43, endpoint 64891498214 + 94143178827 z. -/
def route745 : Chain :=
  ⟨⟨54567149268754, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54567149268754 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 5782238 (mod 8388608): B = 54568045801234 (mod 79164837199872), clock 43, endpoint 194677693121 + 282429536481 z. -/
def route746 : Chain :=
  ⟨⟨54568045801234, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54568045801234 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 5782412 (mod 8388608): B = 54569687871250 (mod 79164837199872), clock 43, endpoint 194683551392 + 282429536481 z. -/
def route747 : Chain :=
  ⟨⟨54569687871250, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54569687871250 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 5782420 (mod 8388608): B = 54569763368722 (mod 79164837199872), clock 43, endpoint 64894606913 + 94143178827 z. -/
def route748 : Chain :=
  ⟨⟨54569763368722, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54569763368722 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 5782830 (mod 8388608): B = 54573632614162 (mod 79164837199872), clock 43, endpoint 194697624710 + 282429536481 z. -/
def route749 : Chain :=
  ⟨⟨54573632614162, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54573632614162 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 5782833 (mod 8388608): B = 54573660925714 (mod 79164837199872), clock 43, endpoint 21633080636 + 31381059609 z. -/
def route750 : Chain :=
  ⟨⟨54573660925714, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54573660925714 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 5783427 (mod 8388608): B = 54579266613010 (mod 79164837199872), clock 43, endpoint 584153173919 + 847288609443 z. -/
def route751 : Chain :=
  ⟨⟨54579266613010, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54579266613010 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 5783689 (mod 8388608): B = 54581739155218 (mod 79164837199872), clock 43, endpoint 194726545715 + 282429536481 z. -/
def route752 : Chain :=
  ⟨⟨54581739155218, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54581739155218 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 5783702 (mod 8388608): B = 54581861838610 (mod 79164837199872), clock 43, endpoint 21636331490 + 31381059609 z. -/
def route753 : Chain :=
  ⟨⟨54581861838610, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54581861838610 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 5783752 (mod 8388608): B = 54582333697810 (mod 79164837199872), clock 43, endpoint 584186000438 + 847288609443 z. -/
def route754 : Chain :=
  ⟨⟨54582333697810, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54582333697810 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 5783984 (mod 8388608): B = 54584523124498 (mod 79164837199872), clock 43, endpoint 584209433522 + 847288609443 z. -/
def route755 : Chain :=
  ⟨⟨54584523124498, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54584523124498 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 5785195 (mod 8388608): B = 54595951554322 (mod 79164837199872), clock 43, endpoint 21641916674 + 31381059609 z. -/
def route756 : Chain :=
  ⟨⟨54595951554322, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54595951554322 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 5785326 (mod 8388608): B = 54597187825426 (mod 79164837199872), clock 43, endpoint 194781660599 + 282429536481 z. -/
def route757 : Chain :=
  ⟨⟨54597187825426, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54597187825426 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 5785449 (mod 8388608): B = 54598348599058 (mod 79164837199872), clock 43, endpoint 21642866867 + 31381059609 z. -/
def route758 : Chain :=
  ⟨⟨54598348599058, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54598348599058 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 5785534 (mod 8388608): B = 54599150759698 (mod 79164837199872), clock 43, endpoint 194788663589 + 282429536481 z. -/
def route759 : Chain :=
  ⟨⟨54599150759698, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54599150759698 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 5785732 (mod 8388608): B = 54601019322130 (mod 79164837199872), clock 43, endpoint 584385989690 + 847288609443 z. -/
def route760 : Chain :=
  ⟨⟨54601019322130, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54601019322130 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 5786145 (mod 8388608): B = 54604916879122 (mod 79164837199872), clock 43, endpoint 64936411625 + 94143178827 z. -/
def route761 : Chain :=
  ⟨⟨54604916879122, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54604916879122 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 5786354 (mod 8388608): B = 54606889250578 (mod 79164837199872), clock 43, endpoint 64938757178 + 94143178827 z. -/
def route762 : Chain :=
  ⟨⟨54606889250578, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54606889250578 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 5787378 (mod 8388608): B = 54616552926994 (mod 79164837199872), clock 43, endpoint 1753656730148 + 2541865828329 z. -/
def route763 : Chain :=
  ⟨⟨54616552926994, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54616552926994 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 5787438 (mod 8388608): B = 54617119158034 (mod 79164837199872), clock 43, endpoint 584558303663 + 847288609443 z. -/
def route764 : Chain :=
  ⟨⟨54617119158034, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54617119158034 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 5787484 (mod 8388608): B = 54617553268498 (mod 79164837199872), clock 43, endpoint 194854316627 + 282429536481 z. -/
def route765 : Chain :=
  ⟨⟨54617553268498, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54617553268498 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 5787554 (mod 8388608): B = 54618213871378 (mod 79164837199872), clock 43, endpoint 194856673403 + 282429536481 z. -/
def route766 : Chain :=
  ⟨⟨54618213871378, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54618213871378 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 5787634 (mod 8388608): B = 54618968846098 (mod 79164837199872), clock 43, endpoint 194859366860 + 282429536481 z. -/
def route767 : Chain :=
  ⟨⟨54618968846098, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54618968846098 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 5787642 (mod 8388608): B = 54619044343570 (mod 79164837199872), clock 43, endpoint 64953212069 + 94143178827 z. -/
def route768 : Chain :=
  ⟨⟨54619044343570, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54619044343570 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 5787818 (mod 8388608): B = 54620705287954 (mod 79164837199872), clock 43, endpoint 64955187272 + 94143178827 z. -/
def route769 : Chain :=
  ⟨⟨54620705287954, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54620705287954 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 5788092 (mod 8388608): B = 54623291076370 (mod 79164837199872), clock 43, endpoint 584624360720 + 847288609443 z. -/
def route770 : Chain :=
  ⟨⟨54623291076370, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54623291076370 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 5788238 (mod 8388608): B = 54624668905234 (mod 79164837199872), clock 43, endpoint 64959900824 + 94143178827 z. -/
def route771 : Chain :=
  ⟨⟨54624668905234, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54624668905234 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 5788268 (mod 8388608): B = 54624952020754 (mod 79164837199872), clock 43, endpoint 64960237505 + 94143178827 z. -/
def route772 : Chain :=
  ⟨⟨54624952020754, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54624952020754 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 5788842 (mod 8388608): B = 54630368964370 (mod 79164837199872), clock 43, endpoint 194900038076 + 282429536481 z. -/
def route773 : Chain :=
  ⟨⟨54630368964370, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54630368964370 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 5788948 (mod 8388608): B = 54631369305874 (mod 79164837199872), clock 43, endpoint 1754132462156 + 2541865828329 z. -/
def route774 : Chain :=
  ⟨⟨54631369305874, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54631369305874 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 5789330 (mod 8388608): B = 54634974310162 (mod 79164837199872), clock 43, endpoint 194916468170 + 282429536481 z. -/
def route775 : Chain :=
  ⟨⟨54634974310162, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54634974310162 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 5789419 (mod 8388608): B = 54635814219538 (mod 79164837199872), clock 43, endpoint 64973154881 + 94143178827 z. -/
def route776 : Chain :=
  ⟨⟨54635814219538, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54635814219538 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 5789938 (mod 8388608): B = 54640712118034 (mod 79164837199872), clock 43, endpoint 584810815349 + 847288609443 z. -/
def route777 : Chain :=
  ⟨⟨54640712118034, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54640712118034 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 5790463 (mod 8388608): B = 54645666639634 (mod 79164837199872), clock 43, endpoint 64984871423 + 94143178827 z. -/
def route778 : Chain :=
  ⟨⟨54645666639634, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54645666639634 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 5790498 (mod 8388608): B = 54645996941074 (mod 79164837199872), clock 43, endpoint 64985264219 + 94143178827 z. -/
def route779 : Chain :=
  ⟨⟨54645996941074, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54645996941074 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 5790652 (mod 8388608): B = 54647450267410 (mod 79164837199872), clock 43, endpoint 584882932682 + 847288609443 z. -/
def route780 : Chain :=
  ⟨⟨54647450267410, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54647450267410 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 5790928 (mod 8388608): B = 54650054930194 (mod 79164837199872), clock 43, endpoint 584910809972 + 847288609443 z. -/
def route781 : Chain :=
  ⟨⟨54650054930194, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54650054930194 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 5791090 (mod 8388608): B = 54651583754002 (mod 79164837199872), clock 43, endpoint 64991908082 + 94143178827 z. -/
def route782 : Chain :=
  ⟨⟨54651583754002, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54651583754002 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 5791847 (mod 8388608): B = 54658727702290 (mod 79164837199872), clock 43, endpoint 21666801233 + 31381059609 z. -/
def route783 : Chain :=
  ⟨⟨54658727702290, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54658727702290 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 5791863 (mod 8388608): B = 54658878697234 (mod 79164837199872), clock 43, endpoint 585005249342 + 847288609443 z. -/
def route784 : Chain :=
  ⟨⟨54658878697234, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54658878697234 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 5791913 (mod 8388608): B = 54659350556434 (mod 79164837199872), clock 43, endpoint 7222349378 + 10460353203 z. -/
def route785 : Chain :=
  ⟨⟨54659350556434, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54659350556434 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 5792064 (mod 8388608): B = 54660775571218 (mod 79164837199872), clock 43, endpoint 65002839032 + 94143178827 z. -/
def route786 : Chain :=
  ⟨⟨54660775571218, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54660775571218 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 5792112 (mod 8388608): B = 54661228556050 (mod 79164837199872), clock 43, endpoint 15795820786628 + 22876792454961 z. -/
def route787 : Chain :=
  ⟨⟨54661228556050, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54661228556050 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 5792580 (mod 8388608): B = 54665645158162 (mod 79164837199872), clock 43, endpoint 1755233009075 + 2541865828329 z. -/
def route788 : Chain :=
  ⟨⟨54665645158162, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54665645158162 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 5792759 (mod 8388608): B = 54667334414098 (mod 79164837199872), clock 43, endpoint 65010638837 + 94143178827 z. -/
def route789 : Chain :=
  ⟨⟨54667334414098, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54667334414098 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 5794202 (mod 8388608): B = 54680952270610 (mod 79164837199872), clock 43, endpoint 195080499758 + 282429536481 z. -/
def route790 : Chain :=
  ⟨⟨54680952270610, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54680952270610 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 5794792 (mod 8388608): B = 54686520209170 (mod 79164837199872), clock 43, endpoint 585301092029 + 847288609443 z. -/
def route791 : Chain :=
  ⟨⟨54686520209170, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54686520209170 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 5795014 (mod 8388608): B = 54688615264018 (mod 79164837199872), clock 43, endpoint 195107838356 + 282429536481 z. -/
def route792 : Chain :=
  ⟨⟨54688615264018, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54688615264018 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 5795126 (mod 8388608): B = 54689672228626 (mod 79164837199872), clock 43, endpoint 65037203066 + 94143178827 z. -/
def route793 : Chain :=
  ⟨⟨54689672228626, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54689672228626 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 5795393 (mod 8388608): B = 54692191956754 (mod 79164837199872), clock 43, endpoint 21680066513 + 31381059609 z. -/
def route794 : Chain :=
  ⟨⟨54692191956754, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54692191956754 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 5795460 (mod 8388608): B = 54692824248082 (mod 79164837199872), clock 43, endpoint 585368563151 + 847288609443 z. -/
def route795 : Chain :=
  ⟨⟨54692824248082, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54692824248082 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 5795498 (mod 8388608): B = 54693182861074 (mod 79164837199872), clock 43, endpoint 21680459309 + 31381059609 z. -/
def route796 : Chain :=
  ⟨⟨54693182861074, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54693182861074 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 5796994 (mod 8388608): B = 54707300888338 (mod 79164837199872), clock 43, endpoint 21686055716 + 31381059609 z. -/
def route797 : Chain :=
  ⟨⟨54707300888338, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54707300888338 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 5797011 (mod 8388608): B = 54707461320466 (mod 79164837199872), clock 43, endpoint 585525221399 + 847288609443 z. -/
def route798 : Chain :=
  ⟨⟨54707461320466, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54707461320466 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 5797241 (mod 8388608): B = 54709631872786 (mod 79164837199872), clock 43, endpoint 7228993241 + 10460353203 z. -/
def route799 : Chain :=
  ⟨⟨54709631872786, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54709631872786 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 5797667 (mod 8388608): B = 54713652113170 (mod 79164837199872), clock 43, endpoint 65065720052 + 94143178827 z. -/
def route800 : Chain :=
  ⟨⟨54713652113170, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54713652113170 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 5798426 (mod 8388608): B = 54720814935826 (mod 79164837199872), clock 43, endpoint 21691412705 + 31381059609 z. -/
def route801 : Chain :=
  ⟨⟨54720814935826, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54720814935826 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 5798448 (mod 8388608): B = 54721022553874 (mod 79164837199872), clock 43, endpoint 1757011095344 + 2541865828329 z. -/
def route802 : Chain :=
  ⟨⟨54721022553874, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54721022553874 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 5798770 (mod 8388608): B = 54724061327122 (mod 79164837199872), clock 43, endpoint 21692699579 + 31381059609 z. -/
def route803 : Chain :=
  ⟨⟨54724061327122, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54724061327122 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 5798878 (mod 8388608): B = 54725080542994 (mod 79164837199872), clock 43, endpoint 195237932375 + 282429536481 z. -/
def route804 : Chain :=
  ⟨⟨54725080542994, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54725080542994 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 5798959 (mod 8388608): B = 54725844954898 (mod 79164837199872), clock 43, endpoint 7231135538 + 10460353203 z. -/
def route805 : Chain :=
  ⟨⟨54725844954898, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54725844954898 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 5799400 (mod 8388608): B = 54730006753042 (mod 79164837199872), clock 43, endpoint 195255507188 + 282429536481 z. -/
def route806 : Chain :=
  ⟨⟨54730006753042, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54730006753042 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 5799807 (mod 8388608): B = 54733847686930 (mod 79164837199872), clock 43, endpoint 195269210156 + 282429536481 z. -/
def route807 : Chain :=
  ⟨⟨54733847686930, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54733847686930 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 5800067 (mod 8388608): B = 54736301354770 (mod 79164837199872), clock 43, endpoint 585833891681 + 847288609443 z. -/
def route808 : Chain :=
  ⟨⟨54736301354770, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54736301354770 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 5800260 (mod 8388608): B = 54738122731282 (mod 79164837199872), clock 43, endpoint 195284461862 + 282429536481 z. -/
def route809 : Chain :=
  ⟨⟨54738122731282, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54738122731282 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 5801033 (mod 8388608): B = 54745417674514 (mod 79164837199872), clock 43, endpoint 21701165267 + 31381059609 z. -/
def route810 : Chain :=
  ⟨⟨54745417674514, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54745417674514 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 5801036 (mod 8388608): B = 54745445986066 (mod 79164837199872), clock 43, endpoint 195310588403 + 282429536481 z. -/
def route811 : Chain :=
  ⟨⟨54745445986066, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54745445986066 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 5801566 (mod 8388608): B = 54750447693586 (mod 79164837199872), clock 43, endpoint 65109477521 + 94143178827 z. -/
def route812 : Chain :=
  ⟨⟨54750447693586, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54750447693586 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 5801671 (mod 8388608): B = 54751438597906 (mod 79164837199872), clock 43, endpoint 65110655909 + 94143178827 z. -/
def route813 : Chain :=
  ⟨⟨54751438597906, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54751438597906 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 5802577 (mod 8388608): B = 54759988686610 (mod 79164837199872), clock 43, endpoint 65120823713 + 94143178827 z. -/
def route814 : Chain :=
  ⟨⟨54759988686610, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54759988686610 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 5802607 (mod 8388608): B = 54760271802130 (mod 79164837199872), clock 43, endpoint 7235684489 + 10460353203 z. -/
def route815 : Chain :=
  ⟨⟨54760271802130, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54760271802130 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 5802750 (mod 8388608): B = 54761621319442 (mod 79164837199872), clock 43, endpoint 65122765247 + 94143178827 z. -/
def route816 : Chain :=
  ⟨⟨54761621319442, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54761621319442 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 5803272 (mod 8388608): B = 54766547529490 (mod 79164837199872), clock 43, endpoint 65128623518 + 94143178827 z. -/
def route817 : Chain :=
  ⟨⟨54766547529490, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54766547529490 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 5803342 (mod 8388608): B = 54767208132370 (mod 79164837199872), clock 43, endpoint 65129409110 + 94143178827 z. -/
def route818 : Chain :=
  ⟨⟨54767208132370, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54767208132370 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 5803566 (mod 8388608): B = 54769322061586 (mod 79164837199872), clock 43, endpoint 195395769011 + 282429536481 z. -/
def route819 : Chain :=
  ⟨⟨54769322061586, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54769322061586 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 5803649 (mod 8388608): B = 54770105347858 (mod 79164837199872), clock 43, endpoint 21710951498 + 31381059609 z. -/
def route820 : Chain :=
  ⟨⟨54770105347858, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54770105347858 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 5803652 (mod 8388608): B = 54770133659410 (mod 79164837199872), clock 43, endpoint 5275763940899 + 7625597484987 z. -/
def route821 : Chain :=
  ⟨⟨54770133659410, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54770133659410 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 5803774 (mod 8388608): B = 54771284995858 (mod 79164837199872), clock 43, endpoint 15827624532101 + 22876792454961 z. -/
def route822 : Chain :=
  ⟨⟨54771284995858, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54771284995858 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 5803856 (mod 8388608): B = 54772058844946 (mod 79164837199872), clock 43, endpoint 195405532796 + 282429536481 z. -/
def route823 : Chain :=
  ⟨⟨54772058844946, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54772058844946 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 5804080 (mod 8388608): B = 54774172774162 (mod 79164837199872), clock 43, endpoint 5276153010899 + 7625597484987 z. -/
def route824 : Chain :=
  ⟨⟨54774172774162, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54774172774162 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 5804193 (mod 8388608): B = 54775239175954 (mod 79164837199872), clock 43, endpoint 195416878988 + 282429536481 z. -/
def route825 : Chain :=
  ⟨⟨54775239175954, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54775239175954 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 5804194 (mod 8388608): B = 54775248613138 (mod 79164837199872), clock 43, endpoint 195416912657 + 282429536481 z. -/
def route826 : Chain :=
  ⟨⟨54775248613138, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54775248613138 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 5804417 (mod 8388608): B = 54777353105170 (mod 79164837199872), clock 43, endpoint 195424420670 + 282429536481 z. -/
def route827 : Chain :=
  ⟨⟨54777353105170, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54777353105170 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 5804447 (mod 8388608): B = 54777636220690 (mod 79164837199872), clock 43, endpoint 2412659639 + 3486784401 z. -/
def route828 : Chain :=
  ⟨⟨54777636220690, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54777636220690 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 5804509 (mod 8388608): B = 54778221326098 (mod 79164837199872), clock 43, endpoint 195427518149 + 282429536481 z. -/
def route829 : Chain :=
  ⟨⟨54778221326098, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54778221326098 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 5804623 (mod 8388608): B = 54779297165074 (mod 79164837199872), clock 43, endpoint 21714595148 + 31381059609 z. -/
def route830 : Chain :=
  ⟨⟨54779297165074, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54779297165074 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 5804751 (mod 8388608): B = 54780505124626 (mod 79164837199872), clock 43, endpoint 195435665858 + 282429536481 z. -/
def route831 : Chain :=
  ⟨⟨54780505124626, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54780505124626 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 5805272 (mod 8388608): B = 54785421897490 (mod 79164837199872), clock 43, endpoint 195453207002 + 282429536481 z. -/
def route832 : Chain :=
  ⟨⟨54785421897490, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54785421897490 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 5805319 (mod 8388608): B = 54785865445138 (mod 79164837199872), clock 43, endpoint 7239066275 + 10460353203 z. -/
def route833 : Chain :=
  ⟨⟨54785865445138, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54785865445138 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 5805537 (mod 8388608): B = 54787922751250 (mod 79164837199872), clock 43, endpoint 65154043028 + 94143178827 z. -/
def route834 : Chain :=
  ⟨⟨54787922751250, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54787922751250 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 5806212 (mod 8388608): B = 54794292850450 (mod 79164837199872), clock 43, endpoint 195484855133 + 282429536481 z. -/
def route835 : Chain :=
  ⟨⟨54794292850450, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54794292850450 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 5806552 (mod 8388608): B = 54797501493010 (mod 79164837199872), clock 43, endpoint 65165434112 + 94143178827 z. -/
def route836 : Chain :=
  ⟨⟨54797501493010, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54797501493010 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 5806606 (mod 8388608): B = 54798011100946 (mod 79164837199872), clock 43, endpoint 195498120413 + 282429536481 z. -/
def route837 : Chain :=
  ⟨⟨54798011100946, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54798011100946 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 5807407 (mod 8388608): B = 54805570285330 (mod 79164837199872), clock 43, endpoint 2413889984 + 3486784401 z. -/
def route838 : Chain :=
  ⟨⟨54805570285330, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54805570285330 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 5807583 (mod 8388608): B = 54807231229714 (mod 79164837199872), clock 43, endpoint 21725668253 + 31381059609 z. -/
def route839 : Chain :=
  ⟨⟨54807231229714, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54807231229714 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 5807763 (mod 8388608): B = 54808929922834 (mod 79164837199872), clock 43, endpoint 65179024850 + 94143178827 z. -/
def route840 : Chain :=
  ⟨⟨54808929922834, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54808929922834 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 5807942 (mod 8388608): B = 54810619178770 (mod 79164837199872), clock 43, endpoint 586629303482 + 847288609443 z. -/
def route841 : Chain :=
  ⟨⟨54810619178770, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54810619178770 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 5808068 (mod 8388608): B = 54811808263954 (mod 79164837199872), clock 43, endpoint 195547343357 + 282429536481 z. -/
def route842 : Chain :=
  ⟨⟨54811808263954, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54811808263954 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 5808072 (mod 8388608): B = 54811846012690 (mod 79164837199872), clock 43, endpoint 195547478030 + 282429536481 z. -/
def route843 : Chain :=
  ⟨⟨54811846012690, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54811846012690 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 5808380 (mod 8388608): B = 54814752665362 (mod 79164837199872), clock 43, endpoint 586673543528 + 847288609443 z. -/
def route844 : Chain :=
  ⟨⟨54814752665362, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54814752665362 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 5808567 (mod 8388608): B = 54816517418770 (mod 79164837199872), clock 43, endpoint 65188047935 + 94143178827 z. -/
def route845 : Chain :=
  ⟨⟨54816517418770, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54816517418770 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 5808823 (mod 8388608): B = 54818933337874 (mod 79164837199872), clock 43, endpoint 195572762867 + 282429536481 z. -/
def route846 : Chain :=
  ⟨⟨54818933337874, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54818933337874 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 5808838 (mod 8388608): B = 54819074895634 (mod 79164837199872), clock 43, endpoint 195573267890 + 282429536481 z. -/
def route847 : Chain :=
  ⟨⟨54819074895634, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54819074895634 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 5809008 (mod 8388608): B = 54820679216914 (mod 79164837199872), clock 43, endpoint 195578991488 + 282429536481 z. -/
def route848 : Chain :=
  ⟨⟨54820679216914, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54820679216914 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 5809747 (mod 8388608): B = 54827653295890 (mod 79164837199872), clock 43, endpoint 65201290769 + 94143178827 z. -/
def route849 : Chain :=
  ⟨⟨54827653295890, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54827653295890 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 5809833 (mod 8388608): B = 54828464893714 (mod 79164837199872), clock 43, endpoint 195606767774 + 282429536481 z. -/
def route850 : Chain :=
  ⟨⟨54828464893714, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54828464893714 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 5809869 (mod 8388608): B = 54828804632338 (mod 79164837199872), clock 43, endpoint 195607979831 + 282429536481 z. -/
def route851 : Chain :=
  ⟨⟨54828804632338, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54828804632338 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 5810135 (mod 8388608): B = 54831314923282 (mod 79164837199872), clock 43, endpoint 586850806730 + 847288609443 z. -/
def route852 : Chain :=
  ⟨⟨54831314923282, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54831314923282 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 5810155 (mod 8388608): B = 54831503666962 (mod 79164837199872), clock 43, endpoint 21735289883 + 31381059609 z. -/
def route853 : Chain :=
  ⟨⟨54831503666962, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54831503666962 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 5810799 (mod 8388608): B = 54837581213458 (mod 79164837199872), clock 43, endpoint 7245899678 + 10460353203 z. -/
def route854 : Chain :=
  ⟨⟨54837581213458, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54837581213458 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 5810807 (mod 8388608): B = 54837656710930 (mod 79164837199872), clock 43, endpoint 195639560624 + 282429536481 z. -/
def route855 : Chain :=
  ⟨⟨54837656710930, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54837656710930 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 5811410 (mod 8388608): B = 54843347332882 (mod 79164837199872), clock 43, endpoint 195659862563 + 282429536481 z. -/
def route856 : Chain :=
  ⟨⟨54843347332882, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54843347332882 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 5811491 (mod 8388608): B = 54844111744786 (mod 79164837199872), clock 43, endpoint 195662589689 + 282429536481 z. -/
def route857 : Chain :=
  ⟨⟨54844111744786, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54844111744786 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 5811798 (mod 8388608): B = 54847008960274 (mod 79164837199872), clock 43, endpoint 5283168997511 + 7625597484987 z. -/
def route858 : Chain :=
  ⟨⟨54847008960274, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54847008960274 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 5811932 (mod 8388608): B = 54848273542930 (mod 79164837199872), clock 43, endpoint 195677437376 + 282429536481 z. -/
def route859 : Chain :=
  ⟨⟨54848273542930, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54848273542930 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 5812157 (mod 8388608): B = 54850396909330 (mod 79164837199872), clock 43, endpoint 65228337578 + 94143178827 z. -/
def route860 : Chain :=
  ⟨⟨54850396909330, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54850396909330 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 5812184 (mod 8388608): B = 54850651713298 (mod 79164837199872), clock 43, endpoint 65228640590 + 94143178827 z. -/
def route861 : Chain :=
  ⟨⟨54850651713298, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54850651713298 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 5812221 (mod 8388608): B = 54851000889106 (mod 79164837199872), clock 43, endpoint 65229055832 + 94143178827 z. -/
def route862 : Chain :=
  ⟨⟨54851000889106, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54851000889106 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 5812377 (mod 8388608): B = 54852473089810 (mod 79164837199872), clock 43, endpoint 195692419739 + 282429536481 z. -/
def route863 : Chain :=
  ⟨⟨54852473089810, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54852473089810 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 5812706 (mod 8388608): B = 54855577923346 (mod 79164837199872), clock 43, endpoint 65234498861 + 94143178827 z. -/
def route864 : Chain :=
  ⟨⟨54855577923346, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54855577923346 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 5812796 (mod 8388608): B = 54856427269906 (mod 79164837199872), clock 43, endpoint 587119580165 + 847288609443 z. -/
def route865 : Chain :=
  ⟨⟨54856427269906, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54856427269906 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 5813070 (mod 8388608): B = 54859013058322 (mod 79164837199872), clock 43, endpoint 195715751816 + 282429536481 z. -/
def route866 : Chain :=
  ⟨⟨54859013058322, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54859013058322 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 5813106 (mod 8388608): B = 54859352796946 (mod 79164837199872), clock 43, endpoint 195716963873 + 282429536481 z. -/
def route867 : Chain :=
  ⟨⟨54859352796946, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54859352796946 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 5813225 (mod 8388608): B = 54860475821842 (mod 79164837199872), clock 43, endpoint 7248924830 + 10460353203 z. -/
def route868 : Chain :=
  ⟨⟨54860475821842, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54860475821842 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 5813298 (mod 8388608): B = 54861164736274 (mod 79164837199872), clock 43, endpoint 65241142724 + 94143178827 z. -/
def route869 : Chain :=
  ⟨⟨54861164736274, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54861164736274 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 5813699 (mod 8388608): B = 54864949047058 (mod 79164837199872), clock 43, endpoint 1761632362154 + 2541865828329 z. -/
def route870 : Chain :=
  ⟨⟨54864949047058, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54864949047058 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 5814160 (mod 8388608): B = 54869299588882 (mod 79164837199872), clock 43, endpoint 195752450180 + 282429536481 z. -/
def route871 : Chain :=
  ⟨⟨54869299588882, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54869299588882 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 5814239 (mod 8388608): B = 54870045126418 (mod 79164837199872), clock 43, endpoint 65251703324 + 94143178827 z. -/
def route872 : Chain :=
  ⟨⟨54870045126418, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54870045126418 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 5814256 (mod 8388608): B = 54870205558546 (mod 79164837199872), clock 43, endpoint 1761801140963 + 2541865828329 z. -/
def route873 : Chain :=
  ⟨⟨54870205558546, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54870205558546 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 5814306 (mod 8388608): B = 54870677417746 (mod 79164837199872), clock 43, endpoint 587272097225 + 847288609443 z. -/
def route874 : Chain :=
  ⟨⟨54870677417746, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54870677417746 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 5814323 (mod 8388608): B = 54870837849874 (mod 79164837199872), clock 43, endpoint 195757938101 + 282429536481 z. -/
def route875 : Chain :=
  ⟨⟨54870837849874, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54870837849874 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 5814379 (mod 8388608): B = 54871366332178 (mod 79164837199872), clock 43, endpoint 65253274508 + 94143178827 z. -/
def route876 : Chain :=
  ⟨⟨54871366332178, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54871366332178 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 5814430 (mod 8388608): B = 54871847628562 (mod 79164837199872), clock 43, endpoint 1761853865402 + 2541865828329 z. -/
def route877 : Chain :=
  ⟨⟨54871847628562, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54871847628562 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 5814467 (mod 8388608): B = 54872196804370 (mod 79164837199872), clock 43, endpoint 587288358974 + 847288609443 z. -/
def route878 : Chain :=
  ⟨⟨54872196804370, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54872196804370 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 5814578 (mod 8388608): B = 54873244331794 (mod 79164837199872), clock 43, endpoint 195766523498 + 282429536481 z. -/
def route879 : Chain :=
  ⟨⟨54873244331794, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54873244331794 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 5814601 (mod 8388608): B = 54873461387026 (mod 79164837199872), clock 43, endpoint 195767297867 + 282429536481 z. -/
def route880 : Chain :=
  ⟨⟨54873461387026, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54873461387026 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 5814672 (mod 8388608): B = 54874131427090 (mod 79164837199872), clock 43, endpoint 195769688312 + 282429536481 z. -/
def route881 : Chain :=
  ⟨⟨54874131427090, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54874131427090 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 5814960 (mod 8388608): B = 54876849336082 (mod 79164837199872), clock 43, endpoint 1762014462833 + 2541865828329 z. -/
def route882 : Chain :=
  ⟨⟨54876849336082, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54876849336082 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 5815039 (mod 8388608): B = 54877594873618 (mod 79164837199872), clock 43, endpoint 65260681517 + 94143178827 z. -/
def route883 : Chain :=
  ⟨⟨54877594873618, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54877594873618 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 5815241 (mod 8388608): B = 54879501184786 (mod 79164837199872), clock 43, endpoint 21754316171 + 31381059609 z. -/
def route884 : Chain :=
  ⟨⟨54879501184786, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54879501184786 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 5815456 (mod 8388608): B = 54881530179346 (mod 79164837199872), clock 43, endpoint 65265361400 + 94143178827 z. -/
def route885 : Chain :=
  ⟨⟨54881530179346, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54881530179346 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 5815840 (mod 8388608): B = 54885154058002 (mod 79164837199872), clock 43, endpoint 65269670933 + 94143178827 z. -/
def route886 : Chain :=
  ⟨⟨54885154058002, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54885154058002 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 5815977 (mod 8388608): B = 54886446952210 (mod 79164837199872), clock 43, endpoint 587440876034 + 847288609443 z. -/
def route887 : Chain :=
  ⟨⟨54886446952210, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54886446952210 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 5816531 (mod 8388608): B = 54891675152146 (mod 79164837199872), clock 43, endpoint 195832277540 + 282429536481 z. -/
def route888 : Chain :=
  ⟨⟨54891675152146, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54891675152146 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 5817127 (mod 8388608): B = 54897299713810 (mod 79164837199872), clock 43, endpoint 65284114601 + 94143178827 z. -/
def route889 : Chain :=
  ⟨⟨54897299713810, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54897299713810 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 5817422 (mod 8388608): B = 54900083683090 (mod 79164837199872), clock 43, endpoint 195862275929 + 282429536481 z. -/
def route890 : Chain :=
  ⟨⟨54900083683090, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54900083683090 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 5818192 (mod 8388608): B = 54907350314770 (mod 79164837199872), clock 43, endpoint 587664601382 + 847288609443 z. -/
def route891 : Chain :=
  ⟨⟨54907350314770, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54907350314770 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 5819422 (mod 8388608): B = 54918958051090 (mod 79164837199872), clock 43, endpoint 587788837130 + 847288609443 z. -/
def route892 : Chain :=
  ⟨⟨54918958051090, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54918958051090 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 5819441 (mod 8388608): B = 54919137357586 (mod 79164837199872), clock 43, endpoint 195930252074 + 282429536481 z. -/
def route893 : Chain :=
  ⟨⟨54919137357586, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54919137357586 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 5820014 (mod 8388608): B = 54924544864018 (mod 79164837199872), clock 43, endpoint 1763545895687 + 2541865828329 z. -/
def route894 : Chain :=
  ⟨⟨54924544864018, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54924544864018 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 5820875 (mod 8388608): B = 54932670279442 (mod 79164837199872), clock 43, endpoint 21775392479 + 31381059609 z. -/
def route895 : Chain :=
  ⟨⟨54932670279442, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54932670279442 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 5821116 (mod 8388608): B = 54934944640786 (mod 79164837199872), clock 43, endpoint 587959939046 + 847288609443 z. -/
def route896 : Chain :=
  ⟨⟨54934944640786, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54934944640786 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 5821320 (mod 8388608): B = 54936869826322 (mod 79164837199872), clock 43, endpoint 195993514667 + 282429536481 z. -/
def route897 : Chain :=
  ⟨⟨54936869826322, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54936869826322 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 5821417 (mod 8388608): B = 54937785233170 (mod 79164837199872), clock 43, endpoint 7259140019 + 10460353203 z. -/
def route898 : Chain :=
  ⟨⟨54937785233170, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54937785233170 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 5821563 (mod 8388608): B = 54939163062034 (mod 79164837199872), clock 43, endpoint 1764015264407 + 2541865828329 z. -/
def route899 : Chain :=
  ⟨⟨54939163062034, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54939163062034 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 5821894 (mod 8388608): B = 54942286769938 (mod 79164837199872), clock 43, endpoint 588038520683 + 847288609443 z. -/
def route900 : Chain :=
  ⟨⟨54942286769938, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54942286769938 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 5822990 (mod 8388608): B = 54952629923602 (mod 79164837199872), clock 43, endpoint 1764447665411 + 2541865828329 z. -/
def route901 : Chain :=
  ⟨⟨54952629923602, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54952629923602 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 5823103 (mod 8388608): B = 54953696325394 (mod 79164837199872), clock 43, endpoint 21783727235 + 31381059609 z. -/
def route902 : Chain :=
  ⟨⟨54953696325394, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54953696325394 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 5823138 (mod 8388608): B = 54954026626834 (mod 79164837199872), clock 43, endpoint 21783858167 + 31381059609 z. -/
def route903 : Chain :=
  ⟨⟨54954026626834, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54954026626834 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 5823730 (mod 8388608): B = 54959613439762 (mod 79164837199872), clock 43, endpoint 21786072788 + 31381059609 z. -/
def route904 : Chain :=
  ⟨⟨54959613439762, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54959613439762 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 5823978 (mod 8388608): B = 54961953861394 (mod 79164837199872), clock 43, endpoint 21787000535 + 31381059609 z. -/
def route905 : Chain :=
  ⟨⟨54961953861394, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54961953861394 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 5824116 (mod 8388608): B = 54963256192786 (mod 79164837199872), clock 43, endpoint 196087651022 + 282429536481 z. -/
def route906 : Chain :=
  ⟨⟨54963256192786, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54963256192786 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 5824151 (mod 8388608): B = 54963586494226 (mod 79164837199872), clock 43, endpoint 196088829410 + 282429536481 z. -/
def route907 : Chain :=
  ⟨⟨54963586494226, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54963586494226 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 5824786 (mod 8388608): B = 54969579106066 (mod 79164837199872), clock 43, endpoint 65370069578 + 94143178827 z. -/
def route908 : Chain :=
  ⟨⟨54969579106066, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54969579106066 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 5824835 (mod 8388608): B = 54970041528082 (mod 79164837199872), clock 43, endpoint 1765006726277 + 2541865828329 z. -/
def route909 : Chain :=
  ⟨⟨54970041528082, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54970041528082 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 5824984 (mod 8388608): B = 54971447668498 (mod 79164837199872), clock 43, endpoint 21790763894 + 31381059609 z. -/
def route910 : Chain :=
  ⟨⟨54971447668498, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54971447668498 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 5825229 (mod 8388608): B = 54973759778578 (mod 79164837199872), clock 43, endpoint 21791680418 + 31381059609 z. -/
def route911 : Chain :=
  ⟨⟨54973759778578, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54973759778578 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 5825648 (mod 8388608): B = 54977713958674 (mod 79164837199872), clock 43, endpoint 196139230742 + 282429536481 z. -/
def route912 : Chain :=
  ⟨⟨54977713958674, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54977713958674 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 5825776 (mod 8388608): B = 54978921918226 (mod 79164837199872), clock 43, endpoint 196143540275 + 282429536481 z. -/
def route913 : Chain :=
  ⟨⟨54978921918226, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54978921918226 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 5825866 (mod 8388608): B = 54979771264786 (mod 79164837199872), clock 43, endpoint 65382190139 + 94143178827 z. -/
def route914 : Chain :=
  ⟨⟨54979771264786, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54979771264786 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 5826206 (mod 8388608): B = 54982979907346 (mod 79164837199872), clock 43, endpoint 588474052832 + 847288609443 z. -/
def route915 : Chain :=
  ⟨⟨54982979907346, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54982979907346 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 5826251 (mod 8388608): B = 54983404580626 (mod 79164837199872), clock 43, endpoint 65386510895 + 94143178827 z. -/
def route916 : Chain :=
  ⟨⟨54983404580626, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54983404580626 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 5826699 (mod 8388608): B = 54987632439058 (mod 79164837199872), clock 43, endpoint 21797179562 + 31381059609 z. -/
def route917 : Chain :=
  ⟨⟨54987632439058, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54987632439058 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 5826794 (mod 8388608): B = 54988528971538 (mod 79164837199872), clock 43, endpoint 7265844983 + 10460353203 z. -/
def route918 : Chain :=
  ⟨⟨54988528971538, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54988528971538 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 5827839 (mod 8388608): B = 54998390828818 (mod 79164837199872), clock 43, endpoint 21801444203 + 31381059609 z. -/
def route919 : Chain :=
  ⟨⟨54998390828818, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54998390828818 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 5827911 (mod 8388608): B = 54999070306066 (mod 79164837199872), clock 43, endpoint 196215421934 + 282429536481 z. -/
def route920 : Chain :=
  ⟨⟨54999070306066, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54999070306066 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 5828065 (mod 8388608): B = 55000523632402 (mod 79164837199872), clock 43, endpoint 65406868949 + 94143178827 z. -/
def route921 : Chain :=
  ⟨⟨55000523632402, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55000523632402 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 5828265 (mod 8388608): B = 55002411069202 (mod 79164837199872), clock 43, endpoint 588682021457 + 847288609443 z. -/
def route922 : Chain :=
  ⟨⟨55002411069202, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55002411069202 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 5828285 (mod 8388608): B = 55002599812882 (mod 79164837199872), clock 43, endpoint 196228013852 + 282429536481 z. -/
def route923 : Chain :=
  ⟨⟨55002599812882, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55002599812882 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 5828336 (mod 8388608): B = 55003081109266 (mod 79164837199872), clock 43, endpoint 65409910310 + 94143178827 z. -/
def route924 : Chain :=
  ⟨⟨55003081109266, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55003081109266 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 5828411 (mod 8388608): B = 55003788898066 (mod 79164837199872), clock 43, endpoint 588696768137 + 847288609443 z. -/
def route925 : Chain :=
  ⟨⟨55003788898066, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55003788898066 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 5828422 (mod 8388608): B = 55003892707090 (mod 79164837199872), clock 43, endpoint 196232626397 + 282429536481 z. -/
def route926 : Chain :=
  ⟨⟨55003892707090, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55003892707090 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 5828514 (mod 8388608): B = 55004760928018 (mod 79164837199872), clock 43, endpoint 65411907959 + 94143178827 z. -/
def route927 : Chain :=
  ⟨⟨55004760928018, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55004760928018 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 5828578 (mod 8388608): B = 55005364907794 (mod 79164837199872), clock 43, endpoint 588713635919 + 847288609443 z. -/
def route928 : Chain :=
  ⟨⟨55005364907794, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55005364907794 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 5828813 (mod 8388608): B = 55007582646034 (mod 79164837199872), clock 43, endpoint 21805087853 + 31381059609 z. -/
def route929 : Chain :=
  ⟨⟨55007582646034, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55007582646034 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 5828931 (mod 8388608): B = 55008696233746 (mod 79164837199872), clock 43, endpoint 1766247871700 + 2541865828329 z. -/
def route930 : Chain :=
  ⟨⟨55008696233746, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55008696233746 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 5829153 (mod 8388608): B = 55010791288594 (mod 79164837199872), clock 43, endpoint 196257237869 + 282429536481 z. -/
def route931 : Chain :=
  ⟨⟨55010791288594, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55010791288594 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 5829798 (mod 8388608): B = 55016878272274 (mod 79164837199872), clock 43, endpoint 65426317958 + 94143178827 z. -/
def route932 : Chain :=
  ⟨⟨55016878272274, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55016878272274 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 5829860 (mod 8388608): B = 55017463377682 (mod 79164837199872), clock 43, endpoint 196281041303 + 282429536481 z. -/
def route933 : Chain :=
  ⟨⟨55017463377682, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55017463377682 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 5830198 (mod 8388608): B = 55020653145874 (mod 79164837199872), clock 43, endpoint 196292421164 + 282429536481 z. -/
def route934 : Chain :=
  ⟨⟨55020653145874, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55020653145874 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 5830796 (mod 8388608): B = 55026296581906 (mod 79164837199872), clock 43, endpoint 21812506085 + 31381059609 z. -/
def route935 : Chain :=
  ⟨⟨55026296581906, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55026296581906 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 5831678 (mod 8388608): B = 55034620178194 (mod 79164837199872), clock 43, endpoint 65447416712 + 94143178827 z. -/
def route936 : Chain :=
  ⟨⟨55034620178194, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55034620178194 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 5831773 (mod 8388608): B = 55035516710674 (mod 79164837199872), clock 43, endpoint 21816160958 + 31381059609 z. -/
def route937 : Chain :=
  ⟨⟨55035516710674, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55035516710674 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 5831837 (mod 8388608): B = 55036120690450 (mod 79164837199872), clock 43, endpoint 196347603386 + 282429536481 z. -/
def route938 : Chain :=
  ⟨⟨55036120690450, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55036120690450 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 5831990 (mod 8388608): B = 55037564579602 (mod 79164837199872), clock 43, endpoint 589058263865 + 847288609443 z. -/
def route939 : Chain :=
  ⟨⟨55037564579602, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55037564579602 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 5832026 (mod 8388608): B = 55037904318226 (mod 79164837199872), clock 43, endpoint 65451322226 + 94143178827 z. -/
def route940 : Chain :=
  ⟨⟨55037904318226, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55037904318226 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 5832050 (mod 8388608): B = 55038130810642 (mod 79164837199872), clock 43, endpoint 21817197191 + 31381059609 z. -/
def route941 : Chain :=
  ⟨⟨55038130810642, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55038130810642 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 5832764 (mod 8388608): B = 55044868960018 (mod 79164837199872), clock 43, endpoint 1767409324436 + 2541865828329 z. -/
def route942 : Chain :=
  ⟨⟨55044868960018, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55044868960018 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 5832827 (mod 8388608): B = 55045463502610 (mod 79164837199872), clock 43, endpoint 65460311642 + 94143178827 z. -/
def route943 : Chain :=
  ⟨⟨55045463502610, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55045463502610 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 5832925 (mod 8388608): B = 55046388346642 (mod 79164837199872), clock 43, endpoint 21820470491 + 31381059609 z. -/
def route944 : Chain :=
  ⟨⟨55046388346642, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55046388346642 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 5832947 (mod 8388608): B = 55046595964690 (mod 79164837199872), clock 43, endpoint 196384975112 + 282429536481 z. -/
def route945 : Chain :=
  ⟨⟨55046595964690, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55046595964690 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 5833712 (mod 8388608): B = 55053815410450 (mod 79164837199872), clock 43, endpoint 1767696581729 + 2541865828329 z. -/
def route946 : Chain :=
  ⟨⟨55053815410450, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55053815410450 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 5834109 (mod 8388608): B = 55057561972498 (mod 79164837199872), clock 43, endpoint 21824899733 + 31381059609 z. -/
def route947 : Chain :=
  ⟨⟨55057561972498, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55057561972498 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 5834120 (mod 8388608): B = 55057665781522 (mod 79164837199872), clock 43, endpoint 589273403816 + 847288609443 z. -/
def route948 : Chain :=
  ⟨⟨55057665781522, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55057665781522 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 5834418 (mod 8388608): B = 55060478062354 (mod 79164837199872), clock 43, endpoint 21826055675 + 31381059609 z. -/
def route949 : Chain :=
  ⟨⟨55060478062354, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55060478062354 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 5834429 (mod 8388608): B = 55060581871378 (mod 79164837199872), clock 43, endpoint 65478290474 + 94143178827 z. -/
def route950 : Chain :=
  ⟨⟨55060581871378, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55060581871378 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 5834455 (mod 8388608): B = 55060827238162 (mod 79164837199872), clock 43, endpoint 196435746794 + 282429536481 z. -/
def route951 : Chain :=
  ⟨⟨55060827238162, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55060827238162 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 5834468 (mod 8388608): B = 55060949921554 (mod 79164837199872), clock 43, endpoint 589308553442 + 847288609443 z. -/
def route952 : Chain :=
  ⟨⟨55060949921554, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55060949921554 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 5834701 (mod 8388608): B = 55063148785426 (mod 79164837199872), clock 43, endpoint 21827114354 + 31381059609 z. -/
def route953 : Chain :=
  ⟨⟨55063148785426, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55063148785426 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 5834905 (mod 8388608): B = 55065073970962 (mod 79164837199872), clock 43, endpoint 21827877500 + 31381059609 z. -/
def route954 : Chain :=
  ⟨⟨55065073970962, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55065073970962 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 5835523 (mod 8388608): B = 55070906150674 (mod 79164837199872), clock 43, endpoint 196471704458 + 282429536481 z. -/
def route955 : Chain :=
  ⟨⟨55070906150674, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55070906150674 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 5835666 (mod 8388608): B = 55072255667986 (mod 79164837199872), clock 43, endpoint 196476519017 + 282429536481 z. -/
def route956 : Chain :=
  ⟨⟨55072255667986, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55072255667986 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 5836754 (mod 8388608): B = 55082523324178 (mod 79164837199872), clock 43, endpoint 21834794450 + 31381059609 z. -/
def route957 : Chain :=
  ⟨⟨55082523324178, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55082523324178 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 5837008 (mod 8388608): B = 55084920368914 (mod 79164837199872), clock 43, endpoint 196521701771 + 282429536481 z. -/
def route958 : Chain :=
  ⟨⟨55084920368914, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55084920368914 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 5837135 (mod 8388608): B = 55086118891282 (mod 79164837199872), clock 43, endpoint 7278739913 + 10460353203 z. -/
def route959 : Chain :=
  ⟨⟨55086118891282, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55086118891282 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 5837264 (mod 8388608): B = 55087336288018 (mod 79164837199872), clock 43, endpoint 196530320837 + 282429536481 z. -/
def route960 : Chain :=
  ⟨⟨55087336288018, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55087336288018 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 5837385 (mod 8388608): B = 55088478187282 (mod 79164837199872), clock 43, endpoint 5306428656677 + 7625597484987 z. -/
def route961 : Chain :=
  ⟨⟨55088478187282, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55088478187282 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 5837550 (mod 8388608): B = 55090035322642 (mod 79164837199872), clock 43, endpoint 21837772217 + 31381059609 z. -/
def route962 : Chain :=
  ⟨⟨55090035322642, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55090035322642 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 5837773 (mod 8388608): B = 55092139814674 (mod 79164837199872), clock 43, endpoint 65515819322 + 94143178827 z. -/
def route963 : Chain :=
  ⟨⟨55092139814674, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55092139814674 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 5838290 (mod 8388608): B = 55097018838802 (mod 79164837199872), clock 43, endpoint 589694593304 + 847288609443 z. -/
def route964 : Chain :=
  ⟨⟨55097018838802, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55097018838802 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 5838530 (mod 8388608): B = 55099283762962 (mod 79164837199872), clock 43, endpoint 21841438313 + 31381059609 z. -/
def route965 : Chain :=
  ⟨⟨55099283762962, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55099283762962 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 5838710 (mod 8388608): B = 55100982456082 (mod 79164837199872), clock 43, endpoint 65526335030 + 94143178827 z. -/
def route966 : Chain :=
  ⟨⟨55100982456082, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55100982456082 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 5838815 (mod 8388608): B = 55101973360402 (mod 79164837199872), clock 43, endpoint 65527513418 + 94143178827 z. -/
def route967 : Chain :=
  ⟨⟨55101973360402, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55101973360402 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 5838873 (mod 8388608): B = 55102520717074 (mod 79164837199872), clock 43, endpoint 7280907149 + 10460353203 z. -/
def route968 : Chain :=
  ⟨⟨55102520717074, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55102520717074 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 5839017 (mod 8388608): B = 55103879671570 (mod 79164837199872), clock 43, endpoint 21843260138 + 31381059609 z. -/
def route969 : Chain :=
  ⟨⟨55103879671570, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55103879671570 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 5839122 (mod 8388608): B = 55104870575890 (mod 79164837199872), clock 43, endpoint 21843652934 + 31381059609 z. -/
def route970 : Chain :=
  ⟨⟨55104870575890, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55104870575890 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 5839188 (mod 8388608): B = 55105493430034 (mod 79164837199872), clock 43, endpoint 589785295499 + 847288609443 z. -/
def route971 : Chain :=
  ⟨⟨55105493430034, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55105493430034 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 5839826 (mod 8388608): B = 55111514353426 (mod 79164837199872), clock 43, endpoint 65538859610 + 94143178827 z. -/
def route972 : Chain :=
  ⟨⟨55111514353426, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55111514353426 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 5840158 (mod 8388608): B = 55114647498514 (mod 79164837199872), clock 43, endpoint 589883270033 + 847288609443 z. -/
def route973 : Chain :=
  ⟨⟨55114647498514, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55114647498514 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 5840199 (mod 8388608): B = 55115034423058 (mod 79164837199872), clock 43, endpoint 196629137075 + 282429536481 z. -/
def route974 : Chain :=
  ⟨⟨55115034423058, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55115034423058 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 5840560 (mod 8388608): B = 55118441246482 (mod 79164837199872), clock 43, endpoint 589923873911 + 847288609443 z. -/
def route975 : Chain :=
  ⟨⟨55118441246482, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55118441246482 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 5840595 (mod 8388608): B = 55118771547922 (mod 79164837199872), clock 43, endpoint 589927409075 + 847288609443 z. -/
def route976 : Chain :=
  ⟨⟨55118771547922, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55118771547922 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 5840969 (mod 8388608): B = 55122301054738 (mod 79164837199872), clock 43, endpoint 196655061608 + 282429536481 z. -/
def route977 : Chain :=
  ⟨⟨55122301054738, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55122301054738 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 5841040 (mod 8388608): B = 55122971094802 (mod 79164837199872), clock 43, endpoint 589972356155 + 847288609443 z. -/
def route978 : Chain :=
  ⟨⟨55122971094802, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55122971094802 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 5841202 (mod 8388608): B = 55124499918610 (mod 79164837199872), clock 43, endpoint 5309898470201 + 7625597484987 z. -/
def route979 : Chain :=
  ⟨⟨55124499918610, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55124499918610 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 5841949 (mod 8388608): B = 55131549495058 (mod 79164837199872), clock 43, endpoint 65562685490 + 94143178827 z. -/
def route980 : Chain :=
  ⟨⟨55131549495058, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55131549495058 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 5841959 (mod 8388608): B = 55131643866898 (mod 79164837199872), clock 43, endpoint 65562797717 + 94143178827 z. -/
def route981 : Chain :=
  ⟨⟨55131643866898, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55131643866898 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 5842044 (mod 8388608): B = 55132446027538 (mod 79164837199872), clock 43, endpoint 196691254949 + 282429536481 z. -/
def route982 : Chain :=
  ⟨⟨55132446027538, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55132446027538 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 5842172 (mod 8388608): B = 55133653987090 (mod 79164837199872), clock 43, endpoint 196695564482 + 282429536481 z. -/
def route983 : Chain :=
  ⟨⟨55133653987090, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55133653987090 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 5842416 (mod 8388608): B = 55135956659986 (mod 79164837199872), clock 43, endpoint 196703779529 + 282429536481 z. -/
def route984 : Chain :=
  ⟨⟨55135956659986, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55135956659986 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 5842439 (mod 8388608): B = 55136173715218 (mod 79164837199872), clock 43, endpoint 196704553898 + 282429536481 z. -/
def route985 : Chain :=
  ⟨⟨55136173715218, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55136173715218 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 5842676 (mod 8388608): B = 55138410327826 (mod 79164837199872), clock 43, endpoint 590137599800 + 847288609443 z. -/
def route986 : Chain :=
  ⟨⟨55138410327826, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55138410327826 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 5843155 (mod 8388608): B = 55142930738962 (mod 79164837199872), clock 43, endpoint 21858740039 + 31381059609 z. -/
def route987 : Chain :=
  ⟨⟨55142930738962, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55142930738962 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 5843655 (mod 8388608): B = 55147649330962 (mod 79164837199872), clock 43, endpoint 65581831487 + 94143178827 z. -/
def route988 : Chain :=
  ⟨⟨55147649330962, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55147649330962 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 5843758 (mod 8388608): B = 55148621360914 (mod 79164837199872), clock 43, endpoint 65582987429 + 94143178827 z. -/
def route989 : Chain :=
  ⟨⟨55148621360914, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55148621360914 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 5844201 (mod 8388608): B = 55152802033426 (mod 79164837199872), clock 43, endpoint 7287551012 + 10460353203 z. -/
def route990 : Chain :=
  ⟨⟨55152802033426, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55152802033426 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 5844457 (mod 8388608): B = 55155217952530 (mod 79164837199872), clock 43, endpoint 65590832126 + 94143178827 z. -/
def route991 : Chain :=
  ⟨⟨55155217952530, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55155217952530 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 5845011 (mod 8388608): B = 55160446152466 (mod 79164837199872), clock 43, endpoint 65597049524 + 94143178827 z. -/
def route992 : Chain :=
  ⟨⟨55160446152466, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55160446152466 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 5845247 (mod 8388608): B = 55162673327890 (mod 79164837199872), clock 43, endpoint 196799094272 + 282429536481 z. -/
def route993 : Chain :=
  ⟨⟨55162673327890, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55162673327890 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 5845431 (mod 8388608): B = 55164409769746 (mod 79164837199872), clock 43, endpoint 65601763076 + 94143178827 z. -/
def route994 : Chain :=
  ⟨⟨55164409769746, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55164409769746 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 5845480 (mod 8388608): B = 55164872191762 (mod 79164837199872), clock 43, endpoint 590420816903 + 847288609443 z. -/
def route995 : Chain :=
  ⟨⟨55164872191762, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55164872191762 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 5845482 (mod 8388608): B = 55164891066130 (mod 79164837199872), clock 43, endpoint 196807006307 + 282429536481 z. -/
def route996 : Chain :=
  ⟨⟨55164891066130, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55164891066130 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 5845986 (mod 8388608): B = 55169647406866 (mod 79164837199872), clock 43, endpoint 65607991697 + 94143178827 z. -/
def route997 : Chain :=
  ⟨⟨55169647406866, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55169647406866 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 5846281 (mod 8388608): B = 55172431376146 (mod 79164837199872), clock 43, endpoint 196833907217 + 282429536481 z. -/
def route998 : Chain :=
  ⟨⟨55172431376146, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55172431376146 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 5846497 (mod 8388608): B = 55174469807890 (mod 79164837199872), clock 43, endpoint 21871242173 + 31381059609 z. -/
def route999 : Chain :=
  ⟨⟨55174469807890, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55174469807890 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 5846848 (mod 8388608): B = 55177782259474 (mod 79164837199872), clock 43, endpoint 196852997099 + 282429536481 z. -/
def route1000 : Chain :=
  ⟨⟨55177782259474, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55177782259474 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 5846995 (mod 8388608): B = 55179169525522 (mod 79164837199872), clock 43, endpoint 65619315443 + 94143178827 z. -/
def route1001 : Chain :=
  ⟨⟨55179169525522, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55179169525522 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 5847019 (mod 8388608): B = 55179396017938 (mod 79164837199872), clock 43, endpoint 21873194930 + 31381059609 z. -/
def route1002 : Chain :=
  ⟨⟨55179396017938, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55179396017938 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 5847250 (mod 8388608): B = 55181576007442 (mod 79164837199872), clock 43, endpoint 1771798785524 + 2541865828329 z. -/
def route1003 : Chain :=
  ⟨⟨55181576007442, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55181576007442 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 5847277 (mod 8388608): B = 55181830811410 (mod 79164837199872), clock 43, endpoint 65622480257 + 94143178827 z. -/
def route1004 : Chain :=
  ⟨⟨55181830811410, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55181830811410 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 5847486 (mod 8388608): B = 55183803182866 (mod 79164837199872), clock 43, endpoint 196874477426 + 282429536481 z. -/
def route1005 : Chain :=
  ⟨⟨55183803182866, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55183803182866 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 5848109 (mod 8388608): B = 55189682548498 (mod 79164837199872), clock 43, endpoint 65631817577 + 94143178827 z. -/
def route1006 : Chain :=
  ⟨⟨55189682548498, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55189682548498 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 5848484 (mod 8388608): B = 55193221492498 (mod 79164837199872), clock 43, endpoint 196908078314 + 282429536481 z. -/
def route1007 : Chain :=
  ⟨⟨55193221492498, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55193221492498 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 5848736 (mod 8388608): B = 55195599662866 (mod 79164837199872), clock 43, endpoint 65638854236 + 94143178827 z. -/
def route1008 : Chain :=
  ⟨⟨55195599662866, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55195599662866 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 5849372 (mod 8388608): B = 55201601711890 (mod 79164837199872), clock 43, endpoint 1772441781272 + 2541865828329 z. -/
def route1009 : Chain :=
  ⟨⟨55201601711890, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55201601711890 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 5849629 (mod 8388608): B = 55204027068178 (mod 79164837199872), clock 43, endpoint 21882958715 + 31381059609 z. -/
def route1010 : Chain :=
  ⟨⟨55204027068178, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55204027068178 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 5849633 (mod 8388608): B = 55204064816914 (mod 79164837199872), clock 43, endpoint 196946763104 + 282429536481 z. -/
def route1011 : Chain :=
  ⟨⟨55204064816914, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55204064816914 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 5849711 (mod 8388608): B = 55204800917266 (mod 79164837199872), clock 43, endpoint 21883265471 + 31381059609 z. -/
def route1012 : Chain :=
  ⟨⟨55204800917266, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55204800917266 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 5849731 (mod 8388608): B = 55204989660946 (mod 79164837199872), clock 43, endpoint 590850187769 + 847288609443 z. -/
def route1013 : Chain :=
  ⟨⟨55204989660946, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55204989660946 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 5850364 (mod 8388608): B = 55210963398418 (mod 79164837199872), clock 43, endpoint 196971374576 + 282429536481 z. -/
def route1014 : Chain :=
  ⟨⟨55210963398418, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55210963398418 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 5850736 (mod 8388608): B = 55214474030866 (mod 79164837199872), clock 43, endpoint 196983899156 + 282429536481 z. -/
def route1015 : Chain :=
  ⟨⟨55214474030866, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55214474030866 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 5851455 (mod 8388608): B = 55221259366162 (mod 79164837199872), clock 43, endpoint 197008106609 + 282429536481 z. -/
def route1016 : Chain :=
  ⟨⟨55221259366162, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55221259366162 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 5851536 (mod 8388608): B = 55222023778066 (mod 79164837199872), clock 43, endpoint 1773097503617 + 2541865828329 z. -/
def route1017 : Chain :=
  ⟨⟨55222023778066, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55222023778066 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 5853310 (mod 8388608): B = 55238765342482 (mod 79164837199872), clock 43, endpoint 591211683494 + 847288609443 z. -/
def route1018 : Chain :=
  ⟨⟨55238765342482, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55238765342482 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 5853694 (mod 8388608): B = 55242389221138 (mod 79164837199872), clock 43, endpoint 1773751407869 + 2541865828329 z. -/
def route1019 : Chain :=
  ⟨⟨55242389221138, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55242389221138 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 5853961 (mod 8388608): B = 55244908949266 (mod 79164837199872), clock 43, endpoint 65697493061 + 94143178827 z. -/
def route1020 : Chain :=
  ⟨⟨55244908949266, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55244908949266 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 5854168 (mod 8388608): B = 55246862446354 (mod 79164837199872), clock 43, endpoint 65699816168 + 94143178827 z. -/
def route1021 : Chain :=
  ⟨⟨55246862446354, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55246862446354 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 5854635 (mod 8388608): B = 55251269611282 (mod 79164837199872), clock 43, endpoint 197115171563 + 282429536481 z. -/
def route1022 : Chain :=
  ⟨⟨55251269611282, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55251269611282 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 5855088 (mod 8388608): B = 55255544655634 (mod 79164837199872), clock 43, endpoint 197130423269 + 282429536481 z. -/
def route1023 : Chain :=
  ⟨⟨55255544655634, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55255544655634 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 5855197 (mod 8388608): B = 55256573308690 (mod 79164837199872), clock 43, endpoint 591402279314 + 847288609443 z. -/
def route1024 : Chain :=
  ⟨⟨55256573308690, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55256573308690 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 5855549 (mod 8388608): B = 55259895197458 (mod 79164837199872), clock 43, endpoint 21905104925 + 31381059609 z. -/
def route1025 : Chain :=
  ⟨⟨55259895197458, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55259895197458 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 5855583 (mod 8388608): B = 55260216061714 (mod 79164837199872), clock 43, endpoint 7301744039 + 10460353203 z. -/
def route1026 : Chain :=
  ⟨⟨55260216061714, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55260216061714 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 5855785 (mod 8388608): B = 55262122372882 (mod 79164837199872), clock 43, endpoint 197153890022 + 282429536481 z. -/
def route1027 : Chain :=
  ⟨⟨55262122372882, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55262122372882 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 5855792 (mod 8388608): B = 55262188433170 (mod 79164837199872), clock 43, endpoint 591462377093 + 847288609443 z. -/
def route1028 : Chain :=
  ⟨⟨55262188433170, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55262188433170 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 5855931 (mod 8388608): B = 55263500201746 (mod 79164837199872), clock 43, endpoint 21906533954 + 31381059609 z. -/
def route1029 : Chain :=
  ⟨⟨55263500201746, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55263500201746 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 5856060 (mod 8388608): B = 55264717598482 (mod 79164837199872), clock 43, endpoint 591489446345 + 847288609443 z. -/
def route1030 : Chain :=
  ⟨⟨55264717598482, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55264717598482 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 5856490 (mod 8388608): B = 55268775587602 (mod 79164837199872), clock 43, endpoint 7302875042 + 10460353203 z. -/
def route1031 : Chain :=
  ⟨⟨55268775587602, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55268775587602 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 5856918 (mod 8388608): B = 55272814702354 (mod 79164837199872), clock 43, endpoint 65730678707 + 94143178827 z. -/
def route1032 : Chain :=
  ⟨⟨55272814702354, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55272814702354 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 5857707 (mod 8388608): B = 55280260640530 (mod 79164837199872), clock 43, endpoint 21913177817 + 31381059609 z. -/
def route1033 : Chain :=
  ⟨⟨55280260640530, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55280260640530 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 5858622 (mod 8388608): B = 55288895663890 (mod 79164837199872), clock 43, endpoint 65749802258 + 94143178827 z. -/
def route1034 : Chain :=
  ⟨⟨55288895663890, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55288895663890 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 5858673 (mod 8388608): B = 55289376960274 (mod 79164837199872), clock 43, endpoint 197251123853 + 282429536481 z. -/
def route1035 : Chain :=
  ⟨⟨55289376960274, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55289376960274 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 5858729 (mod 8388608): B = 55289905442578 (mod 79164837199872), clock 43, endpoint 65751003092 + 94143178827 z. -/
def route1036 : Chain :=
  ⟨⟨55289905442578, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55289905442578 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 5859026 (mod 8388608): B = 55292708286226 (mod 79164837199872), clock 43, endpoint 591789026207 + 847288609443 z. -/
def route1037 : Chain :=
  ⟨⟨55292708286226, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55292708286226 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 5859771 (mod 8388608): B = 55299738988306 (mod 79164837199872), clock 43, endpoint 65762697188 + 94143178827 z. -/
def route1038 : Chain :=
  ⟨⟨55299738988306, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55299738988306 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 5860066 (mod 8388608): B = 55302522957586 (mod 79164837199872), clock 43, endpoint 197298023690 + 282429536481 z. -/
def route1039 : Chain :=
  ⟨⟨55302522957586, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55302522957586 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 5860135 (mod 8388608): B = 55303174123282 (mod 79164837199872), clock 43, endpoint 197300346797 + 282429536481 z. -/
def route1040 : Chain :=
  ⟨⟨55303174123282, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55303174123282 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 5860244 (mod 8388608): B = 55304202776338 (mod 79164837199872), clock 43, endpoint 591912049898 + 847288609443 z. -/
def route1041 : Chain :=
  ⟨⟨55304202776338, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55304202776338 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 5860329 (mod 8388608): B = 55305004936978 (mod 79164837199872), clock 43, endpoint 21922986494 + 31381059609 z. -/
def route1042 : Chain :=
  ⟨⟨55305004936978, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55305004936978 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 5860830 (mod 8388608): B = 55309732966162 (mod 79164837199872), clock 43, endpoint 1775913715910 + 2541865828329 z. -/
def route1043 : Chain :=
  ⟨⟨55309732966162, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55309732966162 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 5860850 (mod 8388608): B = 55309921709842 (mod 79164837199872), clock 43, endpoint 65774806526 + 94143178827 z. -/
def route1044 : Chain :=
  ⟨⟨55309921709842, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55309921709842 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 5860900 (mod 8388608): B = 55310393569042 (mod 79164837199872), clock 43, endpoint 197326102988 + 282429536481 z. -/
def route1045 : Chain :=
  ⟨⟨55310393569042, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55310393569042 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 5861040 (mod 8388608): B = 55311714774802 (mod 79164837199872), clock 43, endpoint 197330816540 + 282429536481 z. -/
def route1046 : Chain :=
  ⟨⟨55311714774802, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55311714774802 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 5861431 (mod 8388608): B = 55315404713746 (mod 79164837199872), clock 43, endpoint 21927108980 + 31381059609 z. -/
def route1047 : Chain :=
  ⟨⟨55315404713746, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55315404713746 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 5861759 (mod 8388608): B = 55318500110098 (mod 79164837199872), clock 43, endpoint 197355023993 + 282429536481 z. -/
def route1048 : Chain :=
  ⟨⟨55318500110098, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55318500110098 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 5862014 (mod 8388608): B = 55320906592018 (mod 79164837199872), clock 43, endpoint 197363609390 + 282429536481 z. -/
def route1049 : Chain :=
  ⟨⟨55320906592018, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55320906592018 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 5862058 (mod 8388608): B = 55321321828114 (mod 79164837199872), clock 43, endpoint 21929454533 + 31381059609 z. -/
def route1050 : Chain :=
  ⟨⟨55321321828114, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55321321828114 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 5862411 (mod 8388608): B = 55324653154066 (mod 79164837199872), clock 43, endpoint 21930775076 + 31381059609 z. -/
def route1051 : Chain :=
  ⟨⟨55324653154066, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55324653154066 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 5862418 (mod 8388608): B = 55324719214354 (mod 79164837199872), clock 43, endpoint 65792403785 + 94143178827 z. -/
def route1052 : Chain :=
  ⟨⟨55324719214354, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55324719214354 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 5862574 (mod 8388608): B = 55326191415058 (mod 79164837199872), clock 43, endpoint 197382463598 + 282429536481 z. -/
def route1053 : Chain :=
  ⟨⟨55326191415058, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55326191415058 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 5862665 (mod 8388608): B = 55327050198802 (mod 79164837199872), clock 43, endpoint 197385527405 + 282429536481 z. -/
def route1054 : Chain :=
  ⟨⟨55327050198802, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55327050198802 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 5862698 (mod 8388608): B = 55327361625874 (mod 79164837199872), clock 43, endpoint 65795546153 + 94143178827 z. -/
def route1055 : Chain :=
  ⟨⟨55327361625874, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55327361625874 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 5862800 (mod 8388608): B = 55328324218642 (mod 79164837199872), clock 43, endpoint 65796690872 + 94143178827 z. -/
def route1056 : Chain :=
  ⟨⟨55328324218642, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55328324218642 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 5862896 (mod 8388608): B = 55329230188306 (mod 79164837199872), clock 43, endpoint 197393304764 + 282429536481 z. -/
def route1057 : Chain :=
  ⟨⟨55329230188306, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55329230188306 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 5862904 (mod 8388608): B = 55329305685778 (mod 79164837199872), clock 43, endpoint 65797858037 + 94143178827 z. -/
def route1058 : Chain :=
  ⟨⟨55329305685778, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55329305685778 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 5863113 (mod 8388608): B = 55331278057234 (mod 79164837199872), clock 43, endpoint 65800203590 + 94143178827 z. -/
def route1059 : Chain :=
  ⟨⟨55331278057234, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55331278057234 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 5863465 (mod 8388608): B = 55334599946002 (mod 79164837199872), clock 43, endpoint 197412461984 + 282429536481 z. -/
def route1060 : Chain :=
  ⟨⟨55334599946002, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55334599946002 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 5863602 (mod 8388608): B = 55335892840210 (mod 79164837199872), clock 43, endpoint 65805691511 + 94143178827 z. -/
def route1061 : Chain :=
  ⟨⟨55335892840210, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55335892840210 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 5864019 (mod 8388608): B = 55339828145938 (mod 79164837199872), clock 43, endpoint 65810371394 + 94143178827 z. -/
def route1062 : Chain :=
  ⟨⟨55339828145938, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55339828145938 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 5864025 (mod 8388608): B = 55339884769042 (mod 79164837199872), clock 43, endpoint 65810438732 + 94143178827 z. -/
def route1063 : Chain :=
  ⟨⟨55339884769042, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55339884769042 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 5864089 (mod 8388608): B = 55340488748818 (mod 79164837199872), clock 43, endpoint 65811156986 + 94143178827 z. -/
def route1064 : Chain :=
  ⟨⟨55340488748818, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55340488748818 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 5864575 (mod 8388608): B = 55345075220242 (mod 79164837199872), clock 43, endpoint 65816611238 + 94143178827 z. -/
def route1065 : Chain :=
  ⟨⟨55345075220242, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55345075220242 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 5864703 (mod 8388608): B = 55346283179794 (mod 79164837199872), clock 43, endpoint 21939349250 + 31381059609 z. -/
def route1066 : Chain :=
  ⟨⟨55346283179794, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55346283179794 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 5864818 (mod 8388608): B = 55347368455954 (mod 79164837199872), clock 43, endpoint 592374045278 + 847288609443 z. -/
def route1067 : Chain :=
  ⟨⟨55347368455954, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55347368455954 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 5864878 (mod 8388608): B = 55347934686994 (mod 79164837199872), clock 43, endpoint 592380105554 + 847288609443 z. -/
def route1068 : Chain :=
  ⟨⟨55347934686994, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55347934686994 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 5864915 (mod 8388608): B = 55348283862802 (mod 79164837199872), clock 43, endpoint 197461280909 + 282429536481 z. -/
def route1069 : Chain :=
  ⟨⟨55348283862802, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55348283862802 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 5865167 (mod 8388608): B = 55350662033170 (mod 79164837199872), clock 43, endpoint 65823255101 + 94143178827 z. -/
def route1070 : Chain :=
  ⟨⟨55350662033170, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55350662033170 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 5865168 (mod 8388608): B = 55350671470354 (mod 79164837199872), clock 43, endpoint 65823266324 + 94143178827 z. -/
def route1071 : Chain :=
  ⟨⟨55350671470354, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55350671470354 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 5865431 (mod 8388608): B = 55353153449746 (mod 79164837199872), clock 43, endpoint 592435961138 + 847288609443 z. -/
def route1072 : Chain :=
  ⟨⟨55353153449746, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55353153449746 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 5865600 (mod 8388608): B = 55354748333842 (mod 79164837199872), clock 43, endpoint 197484343643 + 282429536481 z. -/
def route1073 : Chain :=
  ⟨⟨55354748333842, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55354748333842 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 5866227 (mod 8388608): B = 55360665448210 (mod 79164837199872), clock 43, endpoint 197505453620 + 282429536481 z. -/
def route1074 : Chain :=
  ⟨⟨55360665448210, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55360665448210 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 5866525 (mod 8388608): B = 55363477729042 (mod 79164837199872), clock 43, endpoint 65838495584 + 94143178827 z. -/
def route1075 : Chain :=
  ⟨⟨55363477729042, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55363477729042 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 5867012 (mod 8388608): B = 55368073637650 (mod 79164837199872), clock 43, endpoint 65843961059 + 94143178827 z. -/
def route1076 : Chain :=
  ⟨⟨55368073637650, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55368073637650 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 5867319 (mod 8388608): B = 55370970853138 (mod 79164837199872), clock 43, endpoint 21949135481 + 31381059609 z. -/
def route1077 : Chain :=
  ⟨⟨55370970853138, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55370970853138 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 5867352 (mod 8388608): B = 55371282280210 (mod 79164837199872), clock 43, endpoint 197543330372 + 282429536481 z. -/
def route1078 : Chain :=
  ⟨⟨55371282280210, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55371282280210 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 5867534 (mod 8388608): B = 55372999847698 (mod 79164837199872), clock 43, endpoint 65849819330 + 94143178827 z. -/
def route1079 : Chain :=
  ⟨⟨55372999847698, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55372999847698 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 5867569 (mod 8388608): B = 55373330149138 (mod 79164837199872), clock 43, endpoint 65850212126 + 94143178827 z. -/
def route1080 : Chain :=
  ⟨⟨55373330149138, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55373330149138 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 5867616 (mod 8388608): B = 55373773696786 (mod 79164837199872), clock 43, endpoint 65850739595 + 94143178827 z. -/
def route1081 : Chain :=
  ⟨⟨55373773696786, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55373773696786 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 5868010 (mod 8388608): B = 55377491947282 (mod 79164837199872), clock 43, endpoint 21951720452 + 31381059609 z. -/
def route1082 : Chain :=
  ⟨⟨55377491947282, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55377491947282 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 5868026 (mod 8388608): B = 55377642942226 (mod 79164837199872), clock 43, endpoint 65855340920 + 94143178827 z. -/
def route1083 : Chain :=
  ⟨⟨55377642942226, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55377642942226 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 5868542 (mod 8388608): B = 55382512529170 (mod 79164837199872), clock 43, endpoint 592750186679 + 847288609443 z. -/
def route1084 : Chain :=
  ⟨⟨55382512529170, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55382512529170 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 5868637 (mod 8388608): B = 55383409061650 (mod 79164837199872), clock 43, endpoint 21954066005 + 31381059609 z. -/
def route1085 : Chain :=
  ⟨⟨55383409061650, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55383409061650 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 5869103 (mod 8388608): B = 55387806789394 (mod 79164837199872), clock 43, endpoint 7318603091 + 10460353203 z. -/
def route1086 : Chain :=
  ⟨⟨55387806789394, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55387806789394 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 5869240 (mod 8388608): B = 55389099683602 (mod 79164837199872), clock 43, endpoint 65868965327 + 94143178827 z. -/
def route1087 : Chain :=
  ⟨⟨55389099683602, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55389099683602 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 5869316 (mod 8388608): B = 55389816909586 (mod 79164837199872), clock 43, endpoint 1778485092878 + 2541865828329 z. -/
def route1088 : Chain :=
  ⟨⟨55389816909586, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55389816909586 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 5869910 (mod 8388608): B = 55395422596882 (mod 79164837199872), clock 43, endpoint 592888361069 + 847288609443 z. -/
def route1089 : Chain :=
  ⟨⟨55395422596882, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55395422596882 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 5870378 (mod 8388608): B = 55399839198994 (mod 79164837199872), clock 43, endpoint 21960578936 + 31381059609 z. -/
def route1090 : Chain :=
  ⟨⟨55399839198994, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55399839198994 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 5870960 (mod 8388608): B = 55405331640082 (mod 79164837199872), clock 43, endpoint 1778983247927 + 2541865828329 z. -/
def route1091 : Chain :=
  ⟨⟨55405331640082, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55405331640082 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 5871855 (mod 8388608): B = 55413777919762 (mod 79164837199872), clock 43, endpoint 65898312797 + 94143178827 z. -/
def route1092 : Chain :=
  ⟨⟨55413777919762, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55413777919762 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 5872122 (mod 8388608): B = 55416297647890 (mod 79164837199872), clock 43, endpoint 21967103090 + 31381059609 z. -/
def route1093 : Chain :=
  ⟨⟨55416297647890, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55416297647890 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 5872539 (mod 8388608): B = 55420232953618 (mod 79164837199872), clock 43, endpoint 197717967452 + 282429536481 z. -/
def route1094 : Chain :=
  ⟨⟨55420232953618, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55420232953618 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 5872719 (mod 8388608): B = 55421931646738 (mod 79164837199872), clock 43, endpoint 593172083198 + 847288609443 z. -/
def route1095 : Chain :=
  ⟨⟨55421931646738, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55421931646738 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 5872730 (mod 8388608): B = 55422035455762 (mod 79164837199872), clock 43, endpoint 593173194248 + 847288609443 z. -/
def route1096 : Chain :=
  ⟨⟨55422035455762, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55422035455762 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 5873085 (mod 8388608): B = 55425385656082 (mod 79164837199872), clock 43, endpoint 197736350303 + 282429536481 z. -/
def route1097 : Chain :=
  ⟨⟨55425385656082, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55425385656082 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 5873201 (mod 8388608): B = 55426480369426 (mod 79164837199872), clock 43, endpoint 21971139536 + 31381059609 z. -/
def route1098 : Chain :=
  ⟨⟨55426480369426, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55426480369426 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 5873453 (mod 8388608): B = 55428858539794 (mod 79164837199872), clock 43, endpoint 65916246737 + 94143178827 z. -/
def route1099 : Chain :=
  ⟨⟨55428858539794, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55428858539794 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 5873503 (mod 8388608): B = 55429330398994 (mod 79164837199872), clock 43, endpoint 197750423621 + 282429536481 z. -/
def route1100 : Chain :=
  ⟨⟨55429330398994, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55429330398994 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 5873921 (mod 8388608): B = 55433275141906 (mod 79164837199872), clock 43, endpoint 197764496939 + 282429536481 z. -/
def route1101 : Chain :=
  ⟨⟨55433275141906, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55433275141906 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 5874009 (mod 8388608): B = 55434105614098 (mod 79164837199872), clock 43, endpoint 65922486581 + 94143178827 z. -/
def route1102 : Chain :=
  ⟨⟨55434105614098, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55434105614098 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 5874010 (mod 8388608): B = 55434115051282 (mod 79164837199872), clock 43, endpoint 65922497804 + 94143178827 z. -/
def route1103 : Chain :=
  ⟨⟨55434115051282, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55434115051282 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 5874223 (mod 8388608): B = 55436125171474 (mod 79164837199872), clock 43, endpoint 65924888249 + 94143178827 z. -/
def route1104 : Chain :=
  ⟨⟨55436125171474, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55436125171474 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 5874393 (mod 8388608): B = 55437729492754 (mod 79164837199872), clock 43, endpoint 7325199569 + 10460353203 z. -/
def route1105 : Chain :=
  ⟨⟨55437729492754, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55437729492754 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 5874408 (mod 8388608): B = 55437871050514 (mod 79164837199872), clock 43, endpoint 197780893364 + 282429536481 z. -/
def route1106 : Chain :=
  ⟨⟨55437871050514, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55437871050514 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 5874825 (mod 8388608): B = 55441806356242 (mod 79164837199872), clock 43, endpoint 1780154397119 + 2541865828329 z. -/
def route1107 : Chain :=
  ⟨⟨55441806356242, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55441806356242 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 5875080 (mod 8388608): B = 55444212838162 (mod 79164837199872), clock 43, endpoint 197803518410 + 282429536481 z. -/
def route1108 : Chain :=
  ⟨⟨55444212838162, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55444212838162 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 5875633 (mod 8388608): B = 55449431600914 (mod 79164837199872), clock 43, endpoint 21980237438 + 31381059609 z. -/
def route1109 : Chain :=
  ⟨⟨55449431600914, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55449431600914 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 5876429 (mod 8388608): B = 55456943599378 (mod 79164837199872), clock 43, endpoint 197848936847 + 282429536481 z. -/
def route1110 : Chain :=
  ⟨⟨55456943599378, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55456943599378 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 5876478 (mod 8388608): B = 55457406021394 (mod 79164837199872), clock 43, endpoint 593551759763 + 847288609443 z. -/
def route1111 : Chain :=
  ⟨⟨55457406021394, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55457406021394 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 5876577 (mod 8388608): B = 55458340302610 (mod 79164837199872), clock 43, endpoint 197853919742 + 282429536481 z. -/
def route1112 : Chain :=
  ⟨⟨55458340302610, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55458340302610 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 5877021 (mod 8388608): B = 55462530412306 (mod 79164837199872), clock 43, endpoint 197868868436 + 282429536481 z. -/
def route1113 : Chain :=
  ⟨⟨55462530412306, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55462530412306 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 5877147 (mod 8388608): B = 55463719497490 (mod 79164837199872), clock 43, endpoint 593619331889 + 847288609443 z. -/
def route1114 : Chain :=
  ⟨⟨55463719497490, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55463719497490 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 5877193 (mod 8388608): B = 55464153607954 (mod 79164837199872), clock 43, endpoint 1780871934323 + 2541865828329 z. -/
def route1115 : Chain :=
  ⟨⟨55464153607954, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55464153607954 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 5877931 (mod 8388608): B = 55471118249746 (mod 79164837199872), clock 43, endpoint 21988834058 + 31381059609 z. -/
def route1116 : Chain :=
  ⟨⟨55471118249746, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55471118249746 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 5877976 (mod 8388608): B = 55471542923026 (mod 79164837199872), clock 43, endpoint 593703064766 + 847288609443 z. -/
def route1117 : Chain :=
  ⟨⟨55471542923026, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55471542923026 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 5878049 (mod 8388608): B = 55472231837458 (mod 79164837199872), clock 43, endpoint 65967826457 + 94143178827 z. -/
def route1118 : Chain :=
  ⟨⟨55472231837458, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55472231837458 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 5878100 (mod 8388608): B = 55472713133842 (mod 79164837199872), clock 43, endpoint 1781146768025 + 2541865828329 z. -/
def route1119 : Chain :=
  ⟨⟨55472713133842, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55472713133842 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 5878233 (mod 8388608): B = 55473968279314 (mod 79164837199872), clock 43, endpoint 65969891444 + 94143178827 z. -/
def route1120 : Chain :=
  ⟨⟨55473968279314, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55473968279314 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 5878271 (mod 8388608): B = 55474326892306 (mod 79164837199872), clock 43, endpoint 197910953714 + 282429536481 z. -/
def route1121 : Chain :=
  ⟨⟨55474326892306, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55474326892306 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 5878534 (mod 8388608): B = 55476808871698 (mod 79164837199872), clock 43, endpoint 65973269486 + 94143178827 z. -/
def route1122 : Chain :=
  ⟨⟨55476808871698, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55476808871698 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 5878818 (mod 8388608): B = 55479489031954 (mod 79164837199872), clock 43, endpoint 593788110698 + 847288609443 z. -/
def route1123 : Chain :=
  ⟨⟨55479489031954, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55479489031954 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 5878985 (mod 8388608): B = 55481065041682 (mod 79164837199872), clock 43, endpoint 593804978480 + 847288609443 z. -/
def route1124 : Chain :=
  ⟨⟨55481065041682, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55481065041682 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 5879010 (mod 8388608): B = 55481300971282 (mod 79164837199872), clock 43, endpoint 21992870504 + 31381059609 z. -/
def route1125 : Chain :=
  ⟨⟨55481300971282, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55481300971282 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 5879265 (mod 8388608): B = 55483707453202 (mod 79164837199872), clock 43, endpoint 593833259792 + 847288609443 z. -/
def route1126 : Chain :=
  ⟨⟨55483707453202, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55483707453202 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 5879505 (mod 8388608): B = 55485972377362 (mod 79164837199872), clock 43, endpoint 197952500303 + 282429536481 z. -/
def route1127 : Chain :=
  ⟨⟨55485972377362, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55485972377362 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 5879536 (mod 8388608): B = 55486264930066 (mod 79164837199872), clock 43, endpoint 197953544018 + 282429536481 z. -/
def route1128 : Chain :=
  ⟨⟨55486264930066, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55486264930066 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 5879647 (mod 8388608): B = 55487312457490 (mod 79164837199872), clock 43, endpoint 593871843575 + 847288609443 z. -/
def route1129 : Chain :=
  ⟨⟨55487312457490, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55487312457490 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 5879808 (mod 8388608): B = 55488831844114 (mod 79164837199872), clock 43, endpoint 593888105324 + 847288609443 z. -/
def route1130 : Chain :=
  ⟨⟨55488831844114, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55488831844114 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 5880605 (mod 8388608): B = 55496353279762 (mod 79164837199872), clock 43, endpoint 197989535351 + 282429536481 z. -/
def route1131 : Chain :=
  ⟨⟨55496353279762, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55496353279762 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 5880687 (mod 8388608): B = 55497127128850 (mod 79164837199872), clock 43, endpoint 21999144017 + 31381059609 z. -/
def route1132 : Chain :=
  ⟨⟨55497127128850, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55497127128850 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 5880961 (mod 8388608): B = 55499712917266 (mod 79164837199872), clock 43, endpoint 22000169027 + 31381059609 z. -/
def route1133 : Chain :=
  ⟨⟨55499712917266, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55499712917266 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 5881002 (mod 8388608): B = 55500099841810 (mod 79164837199872), clock 43, endpoint 22000322405 + 31381059609 z. -/
def route1134 : Chain :=
  ⟨⟨55500099841810, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55500099841810 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 5881148 (mod 8388608): B = 55501477670674 (mod 79164837199872), clock 43, endpoint 1782070354757 + 2541865828329 z. -/
def route1135 : Chain :=
  ⟨⟨55501477670674, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55501477670674 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 5881168 (mod 8388608): B = 55501666414354 (mod 79164837199872), clock 43, endpoint 22000943396 + 31381059609 z. -/
def route1136 : Chain :=
  ⟨⟨55501666414354, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55501666414354 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 5881207 (mod 8388608): B = 55502034464530 (mod 79164837199872), clock 43, endpoint 198009803621 + 282429536481 z. -/
def route1137 : Chain :=
  ⟨⟨55502034464530, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55502034464530 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 5881289 (mod 8388608): B = 55502808313618 (mod 79164837199872), clock 43, endpoint 66004188140 + 94143178827 z. -/
def route1138 : Chain :=
  ⟨⟨55502808313618, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55502808313618 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 5881716 (mod 8388608): B = 55506837991186 (mod 79164837199872), clock 43, endpoint 594080822240 + 847288609443 z. -/
def route1139 : Chain :=
  ⟨⟨55506837991186, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55506837991186 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 5881865 (mod 8388608): B = 55508244131602 (mod 79164837199872), clock 43, endpoint 22003550813 + 31381059609 z. -/
def route1140 : Chain :=
  ⟨⟨55508244131602, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55508244131602 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 5882066 (mod 8388608): B = 55510141005586 (mod 79164837199872), clock 43, endpoint 198038724626 + 282429536481 z. -/
def route1141 : Chain :=
  ⟨⟨55510141005586, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55510141005586 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 5882468 (mod 8388608): B = 55513934753554 (mod 79164837199872), clock 43, endpoint 66017419751 + 94143178827 z. -/
def route1142 : Chain :=
  ⟨⟨55513934753554, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55513934753554 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 5882575 (mod 8388608): B = 55514944532242 (mod 79164837199872), clock 43, endpoint 66018620585 + 94143178827 z. -/
def route1143 : Chain :=
  ⟨⟨55514944532242, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55514944532242 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 5882893 (mod 8388608): B = 55517945556754 (mod 79164837199872), clock 43, endpoint 66022189418 + 94143178827 z. -/
def route1144 : Chain :=
  ⟨⟨55517945556754, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55517945556754 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 5883025 (mod 8388608): B = 55519191265042 (mod 79164837199872), clock 43, endpoint 66023670818 + 94143178827 z. -/
def route1145 : Chain :=
  ⟨⟨55519191265042, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55519191265042 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 5883049 (mod 8388608): B = 55519417757458 (mod 79164837199872), clock 43, endpoint 22007980055 + 31381059609 z. -/
def route1146 : Chain :=
  ⟨⟨55519417757458, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55519417757458 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 5883342 (mod 8388608): B = 55522182852370 (mod 79164837199872), clock 43, endpoint 66027228428 + 94143178827 z. -/
def route1147 : Chain :=
  ⟨⟨55522182852370, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55522182852370 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 5883582 (mod 8388608): B = 55524447776530 (mod 79164837199872), clock 43, endpoint 66029921885 + 94143178827 z. -/
def route1148 : Chain :=
  ⟨⟨55524447776530, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55524447776530 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 5883721 (mod 8388608): B = 55525759545106 (mod 79164837199872), clock 43, endpoint 66031481846 + 94143178827 z. -/
def route1149 : Chain :=
  ⟨⟨55525759545106, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55525759545106 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 5883865 (mod 8388608): B = 55527118499602 (mod 79164837199872), clock 43, endpoint 7337010881 + 10460353203 z. -/
def route1150 : Chain :=
  ⟨⟨55527118499602, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55527118499602 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 5883953 (mod 8388608): B = 55527948971794 (mod 79164837199872), clock 43, endpoint 22011361841 + 31381059609 z. -/
def route1151 : Chain :=
  ⟨⟨55527948971794, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55527948971794 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 5884432 (mod 8388608): B = 55532469382930 (mod 79164837199872), clock 43, endpoint 1783065452798 + 2541865828329 z. -/
def route1152 : Chain :=
  ⟨⟨55532469382930, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55532469382930 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 5884679 (mod 8388608): B = 55534800367378 (mod 79164837199872), clock 43, endpoint 198126699698 + 282429536481 z. -/
def route1153 : Chain :=
  ⟨⟨55534800367378, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55534800367378 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 5884688 (mod 8388608): B = 55534885302034 (mod 79164837199872), clock 43, endpoint 198127002710 + 282429536481 z. -/
def route1154 : Chain :=
  ⟨⟨55534885302034, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55534885302034 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 5884990 (mod 8388608): B = 55537735331602 (mod 79164837199872), clock 43, endpoint 198137170514 + 282429536481 z. -/
def route1155 : Chain :=
  ⟨⟨55537735331602, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55537735331602 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 5885392 (mod 8388608): B = 55541529079570 (mod 79164837199872), clock 43, endpoint 66050235047 + 94143178827 z. -/
def route1156 : Chain :=
  ⟨⟨55541529079570, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55541529079570 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 5885624 (mod 8388608): B = 55543718506258 (mod 79164837199872), clock 43, endpoint 22017612908 + 31381059609 z. -/
def route1157 : Chain :=
  ⟨⟨55543718506258, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55543718506258 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 5885801 (mod 8388608): B = 55545388887826 (mod 79164837199872), clock 43, endpoint 2446475006 + 3486784401 z. -/
def route1158 : Chain :=
  ⟨⟨55545388887826, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55545388887826 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 5886158 (mod 8388608): B = 55548757962514 (mod 79164837199872), clock 43, endpoint 66058831667 + 94143178827 z. -/
def route1159 : Chain :=
  ⟨⟨55548757962514, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55548757962514 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 5886964 (mod 8388608): B = 55556364332818 (mod 79164837199872), clock 43, endpoint 1783832684294 + 2541865828329 z. -/
def route1160 : Chain :=
  ⟨⟨55556364332818, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55556364332818 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 5887184 (mod 8388608): B = 55558440513298 (mod 79164837199872), clock 43, endpoint 198211038599 + 282429536481 z. -/
def route1161 : Chain :=
  ⟨⟨55558440513298, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55558440513298 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 5887220 (mod 8388608): B = 55558780251922 (mod 79164837199872), clock 43, endpoint 594636751961 + 847288609443 z. -/
def route1162 : Chain :=
  ⟨⟨55558780251922, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55558780251922 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 5887235 (mod 8388608): B = 55558921809682 (mod 79164837199872), clock 43, endpoint 594638267033 + 847288609443 z. -/
def route1163 : Chain :=
  ⟨⟨55558921809682, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55558921809682 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 5887415 (mod 8388608): B = 55560620502802 (mod 79164837199872), clock 43, endpoint 198218815958 + 282429536481 z. -/
def route1164 : Chain :=
  ⟨⟨55560620502802, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55560620502802 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 5887937 (mod 8388608): B = 55565546712850 (mod 79164837199872), clock 43, endpoint 198236390771 + 282429536481 z. -/
def route1165 : Chain :=
  ⟨⟨55565546712850, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55565546712850 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 5887995 (mod 8388608): B = 55566094069522 (mod 79164837199872), clock 43, endpoint 198238343528 + 282429536481 z. -/
def route1166 : Chain :=
  ⟨⟨55566094069522, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55566094069522 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 5888188 (mod 8388608): B = 55567915446034 (mod 79164837199872), clock 43, endpoint 1784203573454 + 2541865828329 z. -/
def route1167 : Chain :=
  ⟨⟨55567915446034, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55567915446034 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 5888708 (mod 8388608): B = 55572822781714 (mod 79164837199872), clock 43, endpoint 594787046915 + 847288609443 z. -/
def route1168 : Chain :=
  ⟨⟨55572822781714, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55572822781714 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 5888734 (mod 8388608): B = 55573068148498 (mod 79164837199872), clock 43, endpoint 66087741449 + 94143178827 z. -/
def route1169 : Chain :=
  ⟨⟨55573068148498, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55573068148498 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 5889370 (mod 8388608): B = 55579070197522 (mod 79164837199872), clock 43, endpoint 594853912010 + 847288609443 z. -/
def route1170 : Chain :=
  ⟨⟨55579070197522, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55579070197522 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 5889776 (mod 8388608): B = 55582901694226 (mod 79164837199872), clock 43, endpoint 594894919907 + 847288609443 z. -/
def route1171 : Chain :=
  ⟨⟨55582901694226, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55582901694226 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 5889809 (mod 8388608): B = 55583213121298 (mod 79164837199872), clock 43, endpoint 198299417687 + 282429536481 z. -/
def route1172 : Chain :=
  ⟨⟨55583213121298, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55583213121298 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 5889921 (mod 8388608): B = 55584270085906 (mod 79164837199872), clock 43, endpoint 66101062844 + 94143178827 z. -/
def route1173 : Chain :=
  ⟨⟨55584270085906, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55584270085906 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 5890161 (mod 8388608): B = 55586535010066 (mod 79164837199872), clock 43, endpoint 66103756301 + 94143178827 z. -/
def route1174 : Chain :=
  ⟨⟨55586535010066, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55586535010066 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 5890246 (mod 8388608): B = 55587337170706 (mod 79164837199872), clock 43, endpoint 1784827176311 + 2541865828329 z. -/
def route1175 : Chain :=
  ⟨⟨55587337170706, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55587337170706 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 5890258 (mod 8388608): B = 55587450416914 (mod 79164837199872), clock 43, endpoint 198314534720 + 282429536481 z. -/
def route1176 : Chain :=
  ⟨⟨55587450416914, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55587450416914 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 5890359 (mod 8388608): B = 55588403572498 (mod 79164837199872), clock 43, endpoint 7345108712 + 10460353203 z. -/
def route1177 : Chain :=
  ⟨⟨55588403572498, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55588403572498 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 5890415 (mod 8388608): B = 55588932054802 (mod 79164837199872), clock 43, endpoint 7345178543 + 10460353203 z. -/
def route1178 : Chain :=
  ⟨⟨55588932054802, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55588932054802 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 5890704 (mod 8388608): B = 55591659400978 (mod 79164837199872), clock 43, endpoint 594988652243 + 847288609443 z. -/
def route1179 : Chain :=
  ⟨⟨55591659400978, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55591659400978 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 5891305 (mod 8388608): B = 55597331148562 (mod 79164837199872), clock 43, endpoint 22038865040 + 31381059609 z. -/
def route1180 : Chain :=
  ⟨⟨55597331148562, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55597331148562 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 5891497 (mod 8388608): B = 55599143087890 (mod 79164837199872), clock 43, endpoint 66118749884 + 94143178827 z. -/
def route1181 : Chain :=
  ⟨⟨55599143087890, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55599143087890 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 5891935 (mod 8388608): B = 55603276574482 (mod 79164837199872), clock 43, endpoint 595112988998 + 847288609443 z. -/
def route1182 : Chain :=
  ⟨⟨55603276574482, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55603276574482 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 5892027 (mod 8388608): B = 55604144795410 (mod 79164837199872), clock 43, endpoint 595122281426 + 847288609443 z. -/
def route1183 : Chain :=
  ⟨⟨55604144795410, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55604144795410 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 5892062 (mod 8388608): B = 55604475096850 (mod 79164837199872), clock 43, endpoint 1785377449766 + 2541865828329 z. -/
def route1184 : Chain :=
  ⟨⟨55604475096850, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55604475096850 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 5892248 (mod 8388608): B = 55606230413074 (mod 79164837199872), clock 43, endpoint 595144603460 + 847288609443 z. -/
def route1185 : Chain :=
  ⟨⟨55606230413074, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55606230413074 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 5892924 (mod 8388608): B = 55612609949458 (mod 79164837199872), clock 43, endpoint 595212882617 + 847288609443 z. -/
def route1186 : Chain :=
  ⟨⟨55612609949458, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55612609949458 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 5893121 (mod 8388608): B = 55614469074706 (mod 79164837199872), clock 43, endpoint 66136975616 + 94143178827 z. -/
def route1187 : Chain :=
  ⟨⟨55614469074706, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55614469074706 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 5893345 (mod 8388608): B = 55616583003922 (mod 79164837199872), clock 43, endpoint 198418468529 + 282429536481 z. -/
def route1188 : Chain :=
  ⟨⟨55616583003922, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55616583003922 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 5893902 (mod 8388608): B = 55621839515410 (mod 79164837199872), clock 43, endpoint 198437221730 + 282429536481 z. -/
def route1189 : Chain :=
  ⟨⟨55621839515410, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55621839515410 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 5894595 (mod 8388608): B = 55628379483922 (mod 79164837199872), clock 43, endpoint 595381661426 + 847288609443 z. -/
def route1190 : Chain :=
  ⟨⟨55628379483922, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55628379483922 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 5895108 (mod 8388608): B = 55633220759314 (mod 79164837199872), clock 43, endpoint 198477825608 + 282429536481 z. -/
def route1191 : Chain :=
  ⟨⟨55633220759314, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55633220759314 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 5895539 (mod 8388608): B = 55637288185618 (mod 79164837199872), clock 43, endpoint 198492336614 + 282429536481 z. -/
def route1192 : Chain :=
  ⟨⟨55637288185618, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55637288185618 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 5895615 (mod 8388608): B = 55638005411602 (mod 79164837199872), clock 43, endpoint 22054988378 + 31381059609 z. -/
def route1193 : Chain :=
  ⟨⟨55638005411602, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55638005411602 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 5895713 (mod 8388608): B = 55638930255634 (mod 79164837199872), clock 43, endpoint 595494584651 + 847288609443 z. -/
def route1194 : Chain :=
  ⟨⟨55638930255634, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55638930255634 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 5896324 (mod 8388608): B = 55644696375058 (mod 79164837199872), clock 43, endpoint 595556298506 + 847288609443 z. -/
def route1195 : Chain :=
  ⟨⟨55644696375058, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55644696375058 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 5896393 (mod 8388608): B = 55645347540754 (mod 79164837199872), clock 43, endpoint 66173696426 + 94143178827 z. -/
def route1196 : Chain :=
  ⟨⟨55645347540754, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55645347540754 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 5896495 (mod 8388608): B = 55646310133522 (mod 79164837199872), clock 43, endpoint 2450920043 + 3486784401 z. -/
def route1197 : Chain :=
  ⟨⟨55646310133522, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55646310133522 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 5897706 (mod 8388608): B = 55657738563346 (mod 79164837199872), clock 43, endpoint 22062810629 + 31381059609 z. -/
def route1198 : Chain :=
  ⟨⟨55657738563346, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55657738563346 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 5898334 (mod 8388608): B = 55663665114898 (mod 79164837199872), clock 43, endpoint 198586439300 + 282429536481 z. -/
def route1199 : Chain :=
  ⟨⟨55663665114898, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55663665114898 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 5898340 (mod 8388608): B = 55663721738002 (mod 79164837199872), clock 43, endpoint 595759923929 + 847288609443 z. -/
def route1200 : Chain :=
  ⟨⟨55663721738002, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55663721738002 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 5898935 (mod 8388608): B = 55669336862482 (mod 79164837199872), clock 43, endpoint 66202224635 + 94143178827 z. -/
def route1201 : Chain :=
  ⟨⟨55669336862482, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55669336862482 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 5898970 (mod 8388608): B = 55669667163922 (mod 79164837199872), clock 43, endpoint 66202617431 + 94143178827 z. -/
def route1202 : Chain :=
  ⟨⟨55669667163922, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55669667163922 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 5899088 (mod 8388608): B = 55670780751634 (mod 79164837199872), clock 43, endpoint 1787506426271 + 2541865828329 z. -/
def route1203 : Chain :=
  ⟨⟨55670780751634, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55670780751634 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 5899332 (mod 8388608): B = 55673083424530 (mod 79164837199872), clock 43, endpoint 198620040188 + 282429536481 z. -/
def route1204 : Chain :=
  ⟨⟨55673083424530, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55673083424530 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 5899419 (mod 8388608): B = 55673904459538 (mod 79164837199872), clock 43, endpoint 595868907971 + 847288609443 z. -/
def route1205 : Chain :=
  ⟨⟨55673904459538, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55673904459538 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 5899562 (mod 8388608): B = 55675253976850 (mod 79164837199872), clock 43, endpoint 66209261294 + 94143178827 z. -/
def route1206 : Chain :=
  ⟨⟨55675253976850, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55675253976850 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 5899613 (mod 8388608): B = 55675735273234 (mod 79164837199872), clock 43, endpoint 198629500961 + 282429536481 z. -/
def route1207 : Chain :=
  ⟨⟨55675735273234, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55675735273234 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 5899759 (mod 8388608): B = 55677113102098 (mod 79164837199872), clock 43, endpoint 22070490725 + 31381059609 z. -/
def route1208 : Chain :=
  ⟨⟨55677113102098, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55677113102098 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 5900361 (mod 8388608): B = 55682794286866 (mod 79164837199872), clock 43, endpoint 66218228264 + 94143178827 z. -/
def route1209 : Chain :=
  ⟨⟨55682794286866, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55682794286866 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 5900736 (mod 8388608): B = 55686333230866 (mod 79164837199872), clock 43, endpoint 198667310375 + 282429536481 z. -/
def route1210 : Chain :=
  ⟨⟨55686333230866, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55686333230866 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 5900957 (mod 8388608): B = 55688418848530 (mod 79164837199872), clock 43, endpoint 7358324114 + 10460353203 z. -/
def route1211 : Chain :=
  ⟨⟨55688418848530, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55688418848530 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 5901026 (mod 8388608): B = 55689070014226 (mod 79164837199872), clock 43, endpoint 66225691388 + 94143178827 z. -/
def route1212 : Chain :=
  ⟨⟨55689070014226, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55689070014226 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 5901055 (mod 8388608): B = 55689343692562 (mod 79164837199872), clock 43, endpoint 5364307364546 + 7625597484987 z. -/
def route1213 : Chain :=
  ⟨⟨55689343692562, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55689343692562 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 5901084 (mod 8388608): B = 55689617370898 (mod 79164837199872), clock 43, endpoint 198679026917 + 282429536481 z. -/
def route1214 : Chain :=
  ⟨⟨55689617370898, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55689617370898 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 5901325 (mod 8388608): B = 55691891732242 (mod 79164837199872), clock 43, endpoint 22076348996 + 31381059609 z. -/
def route1215 : Chain :=
  ⟨⟨55691891732242, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55691891732242 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 5901510 (mod 8388608): B = 55693637611282 (mod 79164837199872), clock 43, endpoint 66231123194 + 94143178827 z. -/
def route1216 : Chain :=
  ⟨⟨55693637611282, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55693637611282 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 5901917 (mod 8388608): B = 55697478545170 (mod 79164837199872), clock 43, endpoint 22078563617 + 31381059609 z. -/
def route1217 : Chain :=
  ⟨⟨55697478545170, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55697478545170 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 5901952 (mod 8388608): B = 55697808846610 (mod 79164837199872), clock 43, endpoint 596124752807 + 847288609443 z. -/
def route1218 : Chain :=
  ⟨⟨55697808846610, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55697808846610 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 5902225 (mod 8388608): B = 55700385197842 (mod 79164837199872), clock 43, endpoint 198717442361 + 282429536481 z. -/
def route1219 : Chain :=
  ⟨⟨55700385197842, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55700385197842 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 5902315 (mod 8388608): B = 55701234544402 (mod 79164837199872), clock 43, endpoint 66240157502 + 94143178827 z. -/
def route1220 : Chain :=
  ⟨⟨55701234544402, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55701234544402 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 5902353 (mod 8388608): B = 55701593157394 (mod 79164837199872), clock 43, endpoint 66240583967 + 94143178827 z. -/
def route1221 : Chain :=
  ⟨⟨55701593157394, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55701593157394 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 5902687 (mod 8388608): B = 55704745176850 (mod 79164837199872), clock 43, endpoint 22081444121 + 31381059609 z. -/
def route1222 : Chain :=
  ⟨⟨55704745176850, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55704745176850 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 5902891 (mod 8388608): B = 55706670362386 (mod 79164837199872), clock 43, endpoint 22082207267 + 31381059609 z. -/
def route1223 : Chain :=
  ⟨⟨55706670362386, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55706670362386 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 5902902 (mod 8388608): B = 55706774171410 (mod 79164837199872), clock 43, endpoint 66246745250 + 94143178827 z. -/
def route1224 : Chain :=
  ⟨⟨55706774171410, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55706774171410 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 5903120 (mod 8388608): B = 55708831477522 (mod 79164837199872), clock 43, endpoint 596242726265 + 847288609443 z. -/
def route1225 : Chain :=
  ⟨⟨55708831477522, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55708831477522 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 5903646 (mod 8388608): B = 55713795436306 (mod 79164837199872), clock 43, endpoint 596295854723 + 847288609443 z. -/
def route1226 : Chain :=
  ⟨⟨55713795436306, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55713795436306 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 5903666 (mod 8388608): B = 55713984179986 (mod 79164837199872), clock 43, endpoint 596297874818 + 847288609443 z. -/
def route1227 : Chain :=
  ⟨⟨55713984179986, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55713984179986 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 5903824 (mod 8388608): B = 55715475255058 (mod 79164837199872), clock 43, endpoint 198771277853 + 282429536481 z. -/
def route1228 : Chain :=
  ⟨⟨55715475255058, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55715475255058 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 5904032 (mod 8388608): B = 55717438189330 (mod 79164837199872), clock 43, endpoint 198778280843 + 282429536481 z. -/
def route1229 : Chain :=
  ⟨⟨55717438189330, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55717438189330 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 5904051 (mod 8388608): B = 55717617495826 (mod 79164837199872), clock 43, endpoint 66259640180 + 94143178827 z. -/
def route1230 : Chain :=
  ⟨⟨55717617495826, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55717617495826 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 5904190 (mod 8388608): B = 55718929264402 (mod 79164837199872), clock 43, endpoint 66261200141 + 94143178827 z. -/
def route1231 : Chain :=
  ⟨⟨55718929264402, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55718929264402 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 5904260 (mod 8388608): B = 55719589867282 (mod 79164837199872), clock 43, endpoint 66261985733 + 94143178827 z. -/
def route1232 : Chain :=
  ⟨⟨55719589867282, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55719589867282 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 5904379 (mod 8388608): B = 55720712892178 (mod 79164837199872), clock 43, endpoint 1789109673446 + 2541865828329 z. -/
def route1233 : Chain :=
  ⟨⟨55720712892178, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55720712892178 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 5904380 (mod 8388608): B = 55720722329362 (mod 79164837199872), clock 43, endpoint 198789997385 + 282429536481 z. -/
def route1234 : Chain :=
  ⟨⟨55720722329362, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55720722329362 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 5904608 (mod 8388608): B = 55722874007314 (mod 79164837199872), clock 43, endpoint 66265891247 + 94143178827 z. -/
def route1235 : Chain :=
  ⟨⟨55722874007314, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55722874007314 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 5904639 (mod 8388608): B = 55723166560018 (mod 79164837199872), clock 43, endpoint 198798717455 + 282429536481 z. -/
def route1236 : Chain :=
  ⟨⟨55723166560018, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55723166560018 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 5904796 (mod 8388608): B = 55724648197906 (mod 79164837199872), clock 43, endpoint 596412010097 + 847288609443 z. -/
def route1237 : Chain :=
  ⟨⟨55724648197906, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55724648197906 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 5905024 (mod 8388608): B = 55726799875858 (mod 79164837199872), clock 43, endpoint 596435039165 + 847288609443 z. -/
def route1238 : Chain :=
  ⟨⟨55726799875858, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55726799875858 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 5905226 (mod 8388608): B = 55728706187026 (mod 79164837199872), clock 43, endpoint 7363647434 + 10460353203 z. -/
def route1239 : Chain :=
  ⟨⟨55728706187026, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55728706187026 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 5905231 (mod 8388608): B = 55728753372946 (mod 79164837199872), clock 43, endpoint 198818649044 + 282429536481 z. -/
def route1240 : Chain :=
  ⟨⟨55728753372946, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55728753372946 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 5905437 (mod 8388608): B = 55730697432850 (mod 79164837199872), clock 43, endpoint 22091731634 + 31381059609 z. -/
def route1241 : Chain :=
  ⟨⟨55730697432850, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55730697432850 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 5905746 (mod 8388608): B = 55733613522706 (mod 79164837199872), clock 43, endpoint 22092887576 + 31381059609 z. -/
def route1242 : Chain :=
  ⟨⟨55733613522706, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55733613522706 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 5905851 (mod 8388608): B = 55734604427026 (mod 79164837199872), clock 43, endpoint 596518570028 + 847288609443 z. -/
def route1243 : Chain :=
  ⟨⟨55734604427026, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55734604427026 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 5905896 (mod 8388608): B = 55735029100306 (mod 79164837199872), clock 43, endpoint 66280346138 + 94143178827 z. -/
def route1244 : Chain :=
  ⟨⟨55735029100306, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55735029100306 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 5906285 (mod 8388608): B = 55738700164882 (mod 79164837199872), clock 43, endpoint 7364967977 + 10460353203 z. -/
def route1245 : Chain :=
  ⟨⟨55738700164882, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55738700164882 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 5906338 (mod 8388608): B = 55739200335634 (mod 79164837199872), clock 43, endpoint 22095102197 + 31381059609 z. -/
def route1246 : Chain :=
  ⟨⟨55739200335634, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55739200335634 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 5906650 (mod 8388608): B = 55742144737042 (mod 79164837199872), clock 43, endpoint 22096269362 + 31381059609 z. -/
def route1247 : Chain :=
  ⟨⟨55742144737042, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55742144737042 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 5906804 (mod 8388608): B = 55743598063378 (mod 79164837199872), clock 43, endpoint 1789844482442 + 2541865828329 z. -/
def route1248 : Chain :=
  ⟨⟨55743598063378, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55743598063378 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 5907463 (mod 8388608): B = 55749817167634 (mod 79164837199872), clock 43, endpoint 66297932174 + 94143178827 z. -/
def route1249 : Chain :=
  ⟨⟨55749817167634, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55749817167634 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 5907985 (mod 8388608): B = 55754743377682 (mod 79164837199872), clock 43, endpoint 66303790445 + 94143178827 z. -/
def route1250 : Chain :=
  ⟨⟨55754743377682, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55754743377682 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 5908770 (mod 8388608): B = 55762151567122 (mod 79164837199872), clock 43, endpoint 198937800893 + 282429536481 z. -/
def route1251 : Chain :=
  ⟨⟨55762151567122, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55762151567122 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 5909505 (mod 8388608): B = 55769087897362 (mod 79164837199872), clock 43, endpoint 22106949671 + 31381059609 z. -/
def route1252 : Chain :=
  ⟨⟨55769087897362, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55769087897362 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 5910173 (mod 8388608): B = 55775391936274 (mod 79164837199872), clock 43, endpoint 22109448602 + 31381059609 z. -/
def route1253 : Chain :=
  ⟨⟨55775391936274, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55775391936274 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 5910352 (mod 8388608): B = 55777081192210 (mod 79164837199872), clock 43, endpoint 66330354674 + 94143178827 z. -/
def route1254 : Chain :=
  ⟨⟨55777081192210, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55777081192210 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 5910759 (mod 8388608): B = 55780922126098 (mod 79164837199872), clock 43, endpoint 22111640777 + 31381059609 z. -/
def route1255 : Chain :=
  ⟨⟨55780922126098, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55780922126098 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 5911236 (mod 8388608): B = 55785423662866 (mod 79164837199872), clock 43, endpoint 597062480192 + 847288609443 z. -/
def route1256 : Chain :=
  ⟨⟨55785423662866, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55785423662866 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 5911382 (mod 8388608): B = 55786801491730 (mod 79164837199872), clock 43, endpoint 597077226875 + 847288609443 z. -/
def route1257 : Chain :=
  ⟨⟨55786801491730, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55786801491730 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 5911436 (mod 8388608): B = 55787311099666 (mod 79164837199872), clock 43, endpoint 597082681127 + 847288609443 z. -/
def route1258 : Chain :=
  ⟨⟨55787311099666, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55787311099666 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 5911552 (mod 8388608): B = 55788405813010 (mod 79164837199872), clock 43, endpoint 597094397669 + 847288609443 z. -/
def route1259 : Chain :=
  ⟨⟨55788405813010, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55788405813010 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 5911953 (mod 8388608): B = 55792190123794 (mod 79164837199872), clock 43, endpoint 66348322283 + 94143178827 z. -/
def route1260 : Chain :=
  ⟨⟨55792190123794, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55792190123794 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 5912745 (mod 8388608): B = 55799664373522 (mod 79164837199872), clock 43, endpoint 22119070232 + 31381059609 z. -/
def route1261 : Chain :=
  ⟨⟨55799664373522, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55799664373522 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 5912790 (mod 8388608): B = 55800089046802 (mod 79164837199872), clock 43, endpoint 66357715718 + 94143178827 z. -/
def route1262 : Chain :=
  ⟨⟨55800089046802, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55800089046802 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 5912928 (mod 8388608): B = 55801391378194 (mod 79164837199872), clock 43, endpoint 66359264456 + 94143178827 z. -/
def route1263 : Chain :=
  ⟨⟨55801391378194, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55801391378194 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 5914279 (mod 8388608): B = 55814141013778 (mod 79164837199872), clock 43, endpoint 22124808794 + 31381059609 z. -/
def route1264 : Chain :=
  ⟨⟨55814141013778, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55814141013778 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 5914345 (mod 8388608): B = 55814763867922 (mod 79164837199872), clock 43, endpoint 7375018565 + 10460353203 z. -/
def route1265 : Chain :=
  ⟨⟨55814763867922, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55814763867922 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 5914650 (mod 8388608): B = 55817642209042 (mod 79164837199872), clock 43, endpoint 199135770050 + 282429536481 z. -/
def route1266 : Chain :=
  ⟨⟨55817642209042, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55817642209042 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 5914894 (mod 8388608): B = 55819944881938 (mod 79164837199872), clock 43, endpoint 199143985097 + 282429536481 z. -/
def route1267 : Chain :=
  ⟨⟨55819944881938, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55819944881938 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 5914910 (mod 8388608): B = 55820095876882 (mod 79164837199872), clock 43, endpoint 597433571363 + 847288609443 z. -/
def route1268 : Chain :=
  ⟨⟨55820095876882, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55820095876882 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 5915015 (mod 8388608): B = 55821086781202 (mod 79164837199872), clock 43, endpoint 597444176855 + 847288609443 z. -/
def route1269 : Chain :=
  ⟨⟨55821086781202, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55821086781202 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 5915034 (mod 8388608): B = 55821266087698 (mod 79164837199872), clock 43, endpoint 199148698649 + 282429536481 z. -/
def route1270 : Chain :=
  ⟨⟨55821266087698, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55821266087698 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 5915520 (mod 8388608): B = 55825852559122 (mod 79164837199872), clock 43, endpoint 199165061405 + 282429536481 z. -/
def route1271 : Chain :=
  ⟨⟨55825852559122, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55825852559122 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 5916049 (mod 8388608): B = 55830844829458 (mod 79164837199872), clock 43, endpoint 22131430211 + 31381059609 z. -/
def route1272 : Chain :=
  ⟨⟨55830844829458, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55830844829458 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 5916078 (mod 8388608): B = 55831118507794 (mod 79164837199872), clock 43, endpoint 199183848275 + 282429536481 z. -/
def route1273 : Chain :=
  ⟨⟨55831118507794, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55831118507794 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 5916599 (mod 8388608): B = 55836035280658 (mod 79164837199872), clock 43, endpoint 199201389419 + 282429536481 z. -/
def route1274 : Chain :=
  ⟨⟨55836035280658, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55836035280658 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 5916686 (mod 8388608): B = 55836856315666 (mod 79164837199872), clock 43, endpoint 597612955664 + 847288609443 z. -/
def route1275 : Chain :=
  ⟨⟨55836856315666, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55836856315666 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 5916980 (mod 8388608): B = 55839630847762 (mod 79164837199872), clock 43, endpoint 597642651035 + 847288609443 z. -/
def route1276 : Chain :=
  ⟨⟨55839630847762, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55839630847762 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 5916982 (mod 8388608): B = 55839649722130 (mod 79164837199872), clock 43, endpoint 1792928559143 + 2541865828329 z. -/
def route1277 : Chain :=
  ⟨⟨55839649722130, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55839649722130 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 5917120 (mod 8388608): B = 55840952053522 (mod 79164837199872), clock 43, endpoint 1792970375069 + 2541865828329 z. -/
def route1278 : Chain :=
  ⟨⟨55840952053522, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55840952053522 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 5917233 (mod 8388608): B = 55842018455314 (mod 79164837199872), clock 43, endpoint 22135859453 + 31381059609 z. -/
def route1279 : Chain :=
  ⟨⟨55842018455314, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55842018455314 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 5917419 (mod 8388608): B = 55843773771538 (mod 79164837199872), clock 43, endpoint 66409665788 + 94143178827 z. -/
def route1280 : Chain :=
  ⟨⟨55843773771538, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55843773771538 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 5917470 (mod 8388608): B = 55844255067922 (mod 79164837199872), clock 43, endpoint 597692143325 + 847288609443 z. -/
def route1281 : Chain :=
  ⟨⟨55844255067922, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55844255067922 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 5917803 (mod 8388608): B = 55847397650194 (mod 79164837199872), clock 43, endpoint 66413975321 + 94143178827 z. -/
def route1282 : Chain :=
  ⟨⟨55847397650194, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55847397650194 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 5918083 (mod 8388608): B = 55850040061714 (mod 79164837199872), clock 43, endpoint 1793262177569 + 2541865828329 z. -/
def route1283 : Chain :=
  ⟨⟨55850040061714, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55850040061714 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 5918305 (mod 8388608): B = 55852135116562 (mod 79164837199872), clock 43, endpoint 199258827410 + 282429536481 z. -/
def route1284 : Chain :=
  ⟨⟨55852135116562, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55852135116562 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 5919022 (mod 8388608): B = 55858901577490 (mod 79164837199872), clock 43, endpoint 66427655843 + 94143178827 z. -/
def route1285 : Chain :=
  ⟨⟨55858901577490, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55858901577490 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 5919082 (mod 8388608): B = 55859467808530 (mod 79164837199872), clock 43, endpoint 22142776403 + 31381059609 z. -/
def route1286 : Chain :=
  ⟨⟨55859467808530, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55859467808530 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 5919124 (mod 8388608): B = 55859864170258 (mod 79164837199872), clock 43, endpoint 66428800562 + 94143178827 z. -/
def route1287 : Chain :=
  ⟨⟨55859864170258, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55859864170258 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 5919455 (mod 8388608): B = 55862987878162 (mod 79164837199872), clock 43, endpoint 199297545869 + 282429536481 z. -/
def route1288 : Chain :=
  ⟨⟨55862987878162, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55862987878162 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 5919647 (mod 8388608): B = 55864799817490 (mod 79164837199872), clock 43, endpoint 66434670056 + 94143178827 z. -/
def route1289 : Chain :=
  ⟨⟨55864799817490, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55864799817490 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 5920064 (mod 8388608): B = 55868735123218 (mod 79164837199872), clock 43, endpoint 66439349939 + 94143178827 z. -/
def route1290 : Chain :=
  ⟨⟨55868735123218, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55868735123218 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 5920122 (mod 8388608): B = 55869282479890 (mod 79164837199872), clock 43, endpoint 7382222318 + 10460353203 z. -/
def route1291 : Chain :=
  ⟨⟨55869282479890, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55869282479890 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 5920254 (mod 8388608): B = 55870528188178 (mod 79164837199872), clock 43, endpoint 199324446779 + 282429536481 z. -/
def route1292 : Chain :=
  ⟨⟨55870528188178, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55870528188178 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 5920498 (mod 8388608): B = 55872830861074 (mod 79164837199872), clock 43, endpoint 199332661826 + 282429536481 z. -/
def route1293 : Chain :=
  ⟨⟨55872830861074, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55872830861074 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 5921078 (mod 8388608): B = 55878304427794 (mod 79164837199872), clock 43, endpoint 66450729800 + 94143178827 z. -/
def route1294 : Chain :=
  ⟨⟨55878304427794, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55878304427794 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 5921199 (mod 8388608): B = 55879446327058 (mod 79164837199872), clock 43, endpoint 7383565307 + 10460353203 z. -/
def route1295 : Chain :=
  ⟨⟨55879446327058, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55879446327058 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 5921248 (mod 8388608): B = 55879908749074 (mod 79164837199872), clock 43, endpoint 66452637665 + 94143178827 z. -/
def route1296 : Chain :=
  ⟨⟨55879908749074, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55879908749074 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 5921924 (mod 8388608): B = 55886288285458 (mod 79164837199872), clock 43, endpoint 1794426054419 + 2541865828329 z. -/
def route1297 : Chain :=
  ⟨⟨55886288285458, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55886288285458 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 5922065 (mod 8388608): B = 55887618928402 (mod 79164837199872), clock 43, endpoint 199385419934 + 282429536481 z. -/
def route1298 : Chain :=
  ⟨⟨55887618928402, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55887618928402 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 5922176 (mod 8388608): B = 55888666455826 (mod 79164837199872), clock 43, endpoint 22154350790 + 31381059609 z. -/
def route1299 : Chain :=
  ⟨⟨55888666455826, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55888666455826 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 5922399 (mod 8388608): B = 55890770947858 (mod 79164837199872), clock 43, endpoint 66465555041 + 94143178827 z. -/
def route1300 : Chain :=
  ⟨⟨55890770947858, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55890770947858 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 5922432 (mod 8388608): B = 55891082374930 (mod 79164837199872), clock 43, endpoint 66465925391 + 94143178827 z. -/
def route1301 : Chain :=
  ⟨⟨55891082374930, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55891082374930 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 5922797 (mod 8388608): B = 55894526947090 (mod 79164837199872), clock 43, endpoint 199410065075 + 282429536481 z. -/
def route1302 : Chain :=
  ⟨⟨55894526947090, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55894526947090 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 5922835 (mod 8388608): B = 55894885560082 (mod 79164837199872), clock 43, endpoint 598234033397 + 847288609443 z. -/
def route1303 : Chain :=
  ⟨⟨55894885560082, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55894885560082 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 5923072 (mod 8388608): B = 55897122172690 (mod 79164837199872), clock 43, endpoint 598257971504 + 847288609443 z. -/
def route1304 : Chain :=
  ⟨⟨55897122172690, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55897122172690 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 5923082 (mod 8388608): B = 55897216544530 (mod 79164837199872), clock 43, endpoint 7385913353 + 10460353203 z. -/
def route1305 : Chain :=
  ⟨⟨55897216544530, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55897216544530 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 5923313 (mod 8388608): B = 55899396534034 (mod 79164837199872), clock 43, endpoint 66475812626 + 94143178827 z. -/
def route1306 : Chain :=
  ⟨⟨55899396534034, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55899396534034 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 5923511 (mod 8388608): B = 55901265096466 (mod 79164837199872), clock 43, endpoint 66478034729 + 94143178827 z. -/
def route1307 : Chain :=
  ⟨⟨55901265096466, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55901265096466 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 5923736 (mod 8388608): B = 55903388462866 (mod 79164837199872), clock 43, endpoint 199441679537 + 282429536481 z. -/
def route1308 : Chain :=
  ⟨⟨55903388462866, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55903388462866 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 5923772 (mod 8388608): B = 55903728201490 (mod 79164837199872), clock 43, endpoint 598328674775 + 847288609443 z. -/
def route1309 : Chain :=
  ⟨⟨55903728201490, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55903728201490 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 5924100 (mod 8388608): B = 55906823597842 (mod 79164837199872), clock 43, endpoint 598361804309 + 847288609443 z. -/
def route1310 : Chain :=
  ⟨⟨55906823597842, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55906823597842 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 5924417 (mod 8388608): B = 55909815185170 (mod 79164837199872), clock 43, endpoint 66488202533 + 94143178827 z. -/
def route1311 : Chain :=
  ⟨⟨55909815185170, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55909815185170 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 5924850 (mod 8388608): B = 55913901485842 (mod 79164837199872), clock 43, endpoint 199479185939 + 282429536481 z. -/
def route1312 : Chain :=
  ⟨⟨55913901485842, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55913901485842 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 5925518 (mod 8388608): B = 55920205524754 (mod 79164837199872), clock 43, endpoint 22166852924 + 31381059609 z. -/
def route1313 : Chain :=
  ⟨⟨55920205524754, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55920205524754 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 5925684 (mod 8388608): B = 55921772097298 (mod 79164837199872), clock 43, endpoint 199507265237 + 282429536481 z. -/
def route1314 : Chain :=
  ⟨⟨55921772097298, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55921772097298 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 5925706 (mod 8388608): B = 55921979715346 (mod 79164837199872), clock 43, endpoint 66502668647 + 94143178827 z. -/
def route1315 : Chain :=
  ⟨⟨55921979715346, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55921979715346 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 5925956 (mod 8388608): B = 55924339011346 (mod 79164837199872), clock 43, endpoint 5386943420831 + 7625597484987 z. -/
def route1316 : Chain :=
  ⟨⟨55924339011346, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55924339011346 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 5925980 (mod 8388608): B = 55924565503762 (mod 79164837199872), clock 43, endpoint 598551693095 + 847288609443 z. -/
def route1317 : Chain :=
  ⟨⟨55924565503762, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55924565503762 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 5925998 (mod 8388608): B = 55924735373074 (mod 79164837199872), clock 43, endpoint 199517837060 + 282429536481 z. -/
def route1318 : Chain :=
  ⟨⟨55924735373074, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55924735373074 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 5926335 (mod 8388608): B = 55927915704082 (mod 79164837199872), clock 43, endpoint 199529183252 + 282429536481 z. -/
def route1319 : Chain :=
  ⟨⟨55927915704082, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55927915704082 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 5926783 (mod 8388608): B = 55932143562514 (mod 79164837199872), clock 43, endpoint 66514755539 + 94143178827 z. -/
def route1320 : Chain :=
  ⟨⟨55932143562514, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55932143562514 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 5926785 (mod 8388608): B = 55932162436882 (mod 79164837199872), clock 43, endpoint 66514777985 + 94143178827 z. -/
def route1321 : Chain :=
  ⟨⟨55932162436882, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55932162436882 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 5926878 (mod 8388608): B = 55933040094994 (mod 79164837199872), clock 43, endpoint 598642395290 + 847288609443 z. -/
def route1322 : Chain :=
  ⟨⟨55933040094994, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55933040094994 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 5926925 (mod 8388608): B = 55933483642642 (mod 79164837199872), clock 43, endpoint 66516349169 + 94143178827 z. -/
def route1323 : Chain :=
  ⟨⟨55933483642642, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55933483642642 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 5927065 (mod 8388608): B = 55934804848402 (mod 79164837199872), clock 43, endpoint 66517920353 + 94143178827 z. -/
def route1324 : Chain :=
  ⟨⟨55934804848402, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55934804848402 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 5927112 (mod 8388608): B = 55935248396050 (mod 79164837199872), clock 43, endpoint 199555343462 + 282429536481 z. -/
def route1325 : Chain :=
  ⟨⟨55935248396050, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55935248396050 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 5927135 (mod 8388608): B = 55935465451282 (mod 79164837199872), clock 43, endpoint 199556117831 + 282429536481 z. -/
def route1326 : Chain :=
  ⟨⟨55935465451282, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55935465451282 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 5927147 (mod 8388608): B = 55935578697490 (mod 79164837199872), clock 43, endpoint 199556521850 + 282429536481 z. -/
def route1327 : Chain :=
  ⟨⟨55935578697490, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55935578697490 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 5927827 (mod 8388608): B = 55941995982610 (mod 79164837199872), clock 43, endpoint 66526472081 + 94143178827 z. -/
def route1328 : Chain :=
  ⟨⟨55941995982610, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55941995982610 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 5928281 (mod 8388608): B = 55946280464146 (mod 79164837199872), clock 43, endpoint 66531567206 + 94143178827 z. -/
def route1329 : Chain :=
  ⟨⟨55946280464146, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55946280464146 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 5928548 (mod 8388608): B = 55948800192274 (mod 79164837199872), clock 43, endpoint 598811073095 + 847288609443 z. -/
def route1330 : Chain :=
  ⟨⟨55948800192274, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55948800192274 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 5928653 (mod 8388608): B = 55949791096594 (mod 79164837199872), clock 43, endpoint 22178580689 + 31381059609 z. -/
def route1331 : Chain :=
  ⟨⟨55949791096594, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55949791096594 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 5930454 (mod 8388608): B = 55966787464978 (mod 79164837199872), clock 43, endpoint 199667862668 + 282429536481 z. -/
def route1332 : Chain :=
  ⟨⟨55966787464978, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55966787464978 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 5930560 (mod 8388608): B = 55967787806482 (mod 79164837199872), clock 43, endpoint 199671431501 + 282429536481 z. -/
def route1333 : Chain :=
  ⟨⟨55967787806482, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55967787806482 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 5931239 (mod 8388608): B = 55974195654418 (mod 79164837199872), clock 43, endpoint 66564764075 + 94143178827 z. -/
def route1334 : Chain :=
  ⟨⟨55974195654418, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55974195654418 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 5931428 (mod 8388608): B = 55975979282194 (mod 79164837199872), clock 43, endpoint 199700655518 + 282429536481 z. -/
def route1335 : Chain :=
  ⟨⟨55975979282194, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55975979282194 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 5931499 (mod 8388608): B = 55976649322258 (mod 79164837199872), clock 43, endpoint 199703045963 + 282429536481 z. -/
def route1336 : Chain :=
  ⟨⟨55976649322258, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55976649322258 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 5931858 (mod 8388608): B = 55980037271314 (mod 79164837199872), clock 43, endpoint 22190570318 + 31381059609 z. -/
def route1337 : Chain :=
  ⟨⟨55980037271314, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55980037271314 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 5932404 (mod 8388608): B = 55985189973778 (mod 79164837199872), clock 43, endpoint 599200547114 + 847288609443 z. -/
def route1338 : Chain :=
  ⟨⟨55985189973778, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55985189973778 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 5935138 (mod 8388608): B = 56010991234834 (mod 79164837199872), clock 43, endpoint 66608521544 + 94143178827 z. -/
def route1339 : Chain :=
  ⟨⟨56010991234834, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56010991234834 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 5936000 (mod 8388608): B = 56019126087442 (mod 79164837199872), clock 43, endpoint 199854586640 + 282429536481 z. -/
def route1340 : Chain :=
  ⟨⟨56019126087442, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56019126087442 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 5936114 (mod 8388608): B = 56020201926418 (mod 79164837199872), clock 43, endpoint 66619474940 + 94143178827 z. -/
def route1341 : Chain :=
  ⟨⟨56020201926418, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56020201926418 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 5936321 (mod 8388608): B = 56022155423506 (mod 79164837199872), clock 43, endpoint 66621798047 + 94143178827 z. -/
def route1342 : Chain :=
  ⟨⟨56022155423506, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56022155423506 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 5936348 (mod 8388608): B = 56022410227474 (mod 79164837199872), clock 43, endpoint 199866303182 + 282429536481 z. -/
def route1343 : Chain :=
  ⟨⟨56022410227474, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56022410227474 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 5936356 (mod 8388608): B = 56022485724946 (mod 79164837199872), clock 43, endpoint 66622190843 + 94143178827 z. -/
def route1344 : Chain :=
  ⟨⟨56022485724946, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56022485724946 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 5936707 (mod 8388608): B = 56025798176530 (mod 79164837199872), clock 43, endpoint 1798905510668 + 2541865828329 z. -/
def route1345 : Chain :=
  ⟨⟨56025798176530, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56025798176530 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 5936903 (mod 8388608): B = 56027647864594 (mod 79164837199872), clock 43, endpoint 22209443228 + 31381059609 z. -/
def route1346 : Chain :=
  ⟨⟨56027647864594, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56027647864594 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 5937042 (mod 8388608): B = 56028959633170 (mod 79164837199872), clock 43, endpoint 7403321072 + 10460353203 z. -/
def route1347 : Chain :=
  ⟨⟨56028959633170, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56028959633170 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 5937225 (mod 8388608): B = 56030686637842 (mod 79164837199872), clock 43, endpoint 599687490647 + 847288609443 z. -/
def route1348 : Chain :=
  ⟨⟨56030686637842, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56030686637842 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 5937366 (mod 8388608): B = 56032017280786 (mod 79164837199872), clock 43, endpoint 66633525812 + 94143178827 z. -/
def route1349 : Chain :=
  ⟨⟨56032017280786, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56032017280786 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 5937390 (mod 8388608): B = 56032243773202 (mod 79164837199872), clock 43, endpoint 599704156415 + 847288609443 z. -/
def route1350 : Chain :=
  ⟨⟨56032243773202, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56032243773202 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 5937520 (mod 8388608): B = 56033470607122 (mod 79164837199872), clock 43, endpoint 199905762341 + 282429536481 z. -/
def route1351 : Chain :=
  ⟨⟨56033470607122, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56033470607122 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 5937591 (mod 8388608): B = 56034140647186 (mod 79164837199872), clock 43, endpoint 199908152786 + 282429536481 z. -/
def route1352 : Chain :=
  ⟨⟨56034140647186, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56034140647186 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 5937732 (mod 8388608): B = 56035471290130 (mod 79164837199872), clock 43, endpoint 1799216100038 + 2541865828329 z. -/
def route1353 : Chain :=
  ⟨⟨56035471290130, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56035471290130 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 5937948 (mod 8388608): B = 56037509721874 (mod 79164837199872), clock 43, endpoint 599760517022 + 847288609443 z. -/
def route1354 : Chain :=
  ⟨⟨56037509721874, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56037509721874 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 5938063 (mod 8388608): B = 56038594998034 (mod 79164837199872), clock 43, endpoint 7404594230 + 10460353203 z. -/
def route1355 : Chain :=
  ⟨⟨56038594998034, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56038594998034 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 5938147 (mod 8388608): B = 56039387721490 (mod 79164837199872), clock 43, endpoint 199926872318 + 282429536481 z. -/
def route1356 : Chain :=
  ⟨⟨56039387721490, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56039387721490 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 5938159 (mod 8388608): B = 56039500967698 (mod 79164837199872), clock 43, endpoint 7404713939 + 10460353203 z. -/
def route1357 : Chain :=
  ⟨⟨56039500967698, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56039500967698 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 5938170 (mod 8388608): B = 56039604776722 (mod 79164837199872), clock 43, endpoint 66642548897 + 94143178827 z. -/
def route1358 : Chain :=
  ⟨⟨56039604776722, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56039604776722 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 5938704 (mod 8388608): B = 56044644232978 (mod 79164837199872), clock 43, endpoint 199945625519 + 282429536481 z. -/
def route1359 : Chain :=
  ⟨⟨56044644232978, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56044644232978 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 5938750 (mod 8388608): B = 56045078343442 (mod 79164837199872), clock 43, endpoint 199947174257 + 282429536481 z. -/
def route1360 : Chain :=
  ⟨⟨56045078343442, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56045078343442 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 5938774 (mod 8388608): B = 56045304835858 (mod 79164837199872), clock 43, endpoint 199947982295 + 282429536481 z. -/
def route1361 : Chain :=
  ⟨⟨56045304835858, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56045304835858 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 5938969 (mod 8388608): B = 56047145086738 (mod 79164837199872), clock 43, endpoint 66651515867 + 94143178827 z. -/
def route1362 : Chain :=
  ⟨⟨56047145086738, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56047145086738 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 5939888 (mod 8388608): B = 56055817858834 (mod 79164837199872), clock 43, endpoint 199985488697 + 282429536481 z. -/
def route1363 : Chain :=
  ⟨⟨56055817858834, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56055817858834 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 5939945 (mod 8388608): B = 56056355778322 (mod 79164837199872), clock 43, endpoint 22220823089 + 31381059609 z. -/
def route1364 : Chain :=
  ⟨⟨56056355778322, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56056355778322 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 5939976 (mod 8388608): B = 56056648331026 (mod 79164837199872), clock 43, endpoint 66662817167 + 94143178827 z. -/
def route1365 : Chain :=
  ⟨⟨56056648331026, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56056648331026 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 5940046 (mod 8388608): B = 56057308933906 (mod 79164837199872), clock 43, endpoint 66663602759 + 94143178827 z. -/
def route1366 : Chain :=
  ⟨⟨56057308933906, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56057308933906 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 5940151 (mod 8388608): B = 56058299838226 (mod 79164837199872), clock 43, endpoint 66664781147 + 94143178827 z. -/
def route1367 : Chain :=
  ⟨⟨56058299838226, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56058299838226 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 5940417 (mod 8388608): B = 56060810129170 (mod 79164837199872), clock 43, endpoint 22222588799 + 31381059609 z. -/
def route1368 : Chain :=
  ⟨⟨56060810129170, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56060810129170 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 5940986 (mod 8388608): B = 56066179886866 (mod 79164837199872), clock 43, endpoint 66674152136 + 94143178827 z. -/
def route1369 : Chain :=
  ⟨⟨56066179886866, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56066179886866 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 5941601 (mod 8388608): B = 56071983755026 (mod 79164837199872), clock 43, endpoint 22227018041 + 31381059609 z. -/
def route1370 : Chain :=
  ⟨⟨56071983755026, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56071983755026 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 5941662 (mod 8388608): B = 56072559423250 (mod 79164837199872), clock 43, endpoint 1800406945136 + 2541865828329 z. -/
def route1371 : Chain :=
  ⟨⟨56072559423250, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56072559423250 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 5941779 (mod 8388608): B = 56073663573778 (mod 79164837199872), clock 43, endpoint 200049155309 + 282429536481 z. -/
def route1372 : Chain :=
  ⟨⟨56073663573778, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56073663573778 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 5942081 (mod 8388608): B = 56076513603346 (mod 79164837199872), clock 43, endpoint 200059323113 + 282429536481 z. -/
def route1373 : Chain :=
  ⟨⟨56076513603346, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56076513603346 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 5942379 (mod 8388608): B = 56079325884178 (mod 79164837199872), clock 43, endpoint 66689785415 + 94143178827 z. -/
def route1374 : Chain :=
  ⟨⟨56079325884178, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56079325884178 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 5942488 (mod 8388608): B = 56080354537234 (mod 79164837199872), clock 43, endpoint 600219078239 + 847288609443 z. -/
def route1375 : Chain :=
  ⟨⟨56080354537234, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56080354537234 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 5942510 (mod 8388608): B = 56080562155282 (mod 79164837199872), clock 43, endpoint 200073766781 + 282429536481 z. -/
def route1376 : Chain :=
  ⟨⟨56080562155282, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56080562155282 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 5942680 (mod 8388608): B = 56082166476562 (mod 79164837199872), clock 43, endpoint 22231054487 + 31381059609 z. -/
def route1377 : Chain :=
  ⟨⟨56082166476562, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56082166476562 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 5943356 (mod 8388608): B = 56088546012946 (mod 79164837199872), clock 43, endpoint 1800920250884 + 2541865828329 z. -/
def route1378 : Chain :=
  ⟨⟨56088546012946, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56088546012946 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 5943538 (mod 8388608): B = 56090263580434 (mod 79164837199872), clock 43, endpoint 1800975399437 + 2541865828329 z. -/
def route1379 : Chain :=
  ⟨⟨56090263580434, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56090263580434 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 5943824 (mod 8388608): B = 56092962615058 (mod 79164837199872), clock 43, endpoint 1801062061445 + 2541865828329 z. -/
def route1380 : Chain :=
  ⟨⟨56092962615058, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56092962615058 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 5944015 (mod 8388608): B = 56094765117202 (mod 79164837199872), clock 43, endpoint 66708145820 + 94143178827 z. -/
def route1381 : Chain :=
  ⟨⟨56094765117202, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56094765117202 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 5944275 (mod 8388608): B = 56097218785042 (mod 79164837199872), clock 43, endpoint 200133191198 + 282429536481 z. -/
def route1382 : Chain :=
  ⟨⟨56097218785042, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56097218785042 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 5945074 (mod 8388608): B = 56104759095058 (mod 79164837199872), clock 43, endpoint 1801440828974 + 2541865828329 z. -/
def route1383 : Chain :=
  ⟨⟨56104759095058, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56104759095058 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 5945535 (mod 8388608): B = 56109109636882 (mod 79164837199872), clock 43, endpoint 22241734796 + 31381059609 z. -/
def route1384 : Chain :=
  ⟨⟨56109109636882, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56109109636882 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 5945764 (mod 8388608): B = 56111270752018 (mod 79164837199872), clock 43, endpoint 600549969548 + 847288609443 z. -/
def route1385 : Chain :=
  ⟨⟨56111270752018, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56111270752018 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 5945825 (mod 8388608): B = 56111846420242 (mod 79164837199872), clock 43, endpoint 66728458982 + 94143178827 z. -/
def route1386 : Chain :=
  ⟨⟨56111846420242, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56111846420242 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 5946240 (mod 8388608): B = 56115762851602 (mod 79164837199872), clock 43, endpoint 600598047773 + 847288609443 z. -/
def route1387 : Chain :=
  ⟨⟨56115762851602, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56115762851602 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 5946381 (mod 8388608): B = 56117093494546 (mod 79164837199872), clock 43, endpoint 22244899610 + 31381059609 z. -/
def route1388 : Chain :=
  ⟨⟨56117093494546, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56117093494546 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 5946719 (mod 8388608): B = 56120283262738 (mod 79164837199872), clock 43, endpoint 22246164038 + 31381059609 z. -/
def route1389 : Chain :=
  ⟨⟨56120283262738, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56120283262738 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 5946883 (mod 8388608): B = 56121830960914 (mod 79164837199872), clock 43, endpoint 600662993777 + 847288609443 z. -/
def route1390 : Chain :=
  ⟨⟨56121830960914, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56121830960914 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 5947391 (mod 8388608): B = 56126625050386 (mod 79164837199872), clock 43, endpoint 66746033795 + 94143178827 z. -/
def route1391 : Chain :=
  ⟨⟨56126625050386, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56126625050386 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 5947426 (mod 8388608): B = 56126955351826 (mod 79164837199872), clock 43, endpoint 66746426591 + 94143178827 z. -/
def route1392 : Chain :=
  ⟨⟨56126955351826, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56126955351826 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 5947617 (mod 8388608): B = 56128757853970 (mod 79164837199872), clock 43, endpoint 200245710404 + 282429536481 z. -/
def route1393 : Chain :=
  ⟨⟨56128757853970, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56128757853970 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 5947836 (mod 8388608): B = 56130824597266 (mod 79164837199872), clock 43, endpoint 200253083744 + 282429536481 z. -/
def route1394 : Chain :=
  ⟨⟨56130824597266, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56130824597266 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 5948349 (mod 8388608): B = 56135665872658 (mod 79164837199872), clock 43, endpoint 200270355545 + 282429536481 z. -/
def route1395 : Chain :=
  ⟨⟨56135665872658, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56135665872658 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 5948532 (mod 8388608): B = 56137392877330 (mod 79164837199872), clock 43, endpoint 200276516828 + 282429536481 z. -/
def route1396 : Chain :=
  ⟨⟨56137392877330, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56137392877330 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 5948778 (mod 8388608): B = 56139714424594 (mod 79164837199872), clock 43, endpoint 22253866580 + 31381059609 z. -/
def route1397 : Chain :=
  ⟨⟨56139714424594, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56139714424594 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 5948868 (mod 8388608): B = 56140563771154 (mod 79164837199872), clock 43, endpoint 1802590464161 + 2541865828329 z. -/
def route1398 : Chain :=
  ⟨⟨56140563771154, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56140563771154 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 5949055 (mod 8388608): B = 56142328524562 (mod 79164837199872), clock 43, endpoint 22254902813 + 31381059609 z. -/
def route1399 : Chain :=
  ⟨⟨56142328524562, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56142328524562 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 5949217 (mod 8388608): B = 56143857348370 (mod 79164837199872), clock 43, endpoint 200299579562 + 282429536481 z. -/
def route1400 : Chain :=
  ⟨⟨56143857348370, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56143857348370 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 5949584 (mod 8388608): B = 56147320794898 (mod 79164837199872), clock 43, endpoint 66770645267 + 94143178827 z. -/
def route1401 : Chain :=
  ⟨⟨56147320794898, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56147320794898 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 5949647 (mod 8388608): B = 56147915337490 (mod 79164837199872), clock 43, endpoint 22257117434 + 31381059609 z. -/
def route1402 : Chain :=
  ⟨⟨56147915337490, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56147915337490 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 5949679 (mod 8388608): B = 56148217327378 (mod 79164837199872), clock 43, endpoint 22257237143 + 31381059609 z. -/
def route1403 : Chain :=
  ⟨⟨56148217327378, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56148217327378 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 5949969 (mod 8388608): B = 56150954110738 (mod 79164837199872), clock 43, endpoint 66774966023 + 94143178827 z. -/
def route1404 : Chain :=
  ⟨⟨56150954110738, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56150954110738 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 5950203 (mod 8388608): B = 56153162411794 (mod 79164837199872), clock 43, endpoint 200332776431 + 282429536481 z. -/
def route1405 : Chain :=
  ⟨⟨56153162411794, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56153162411794 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 5950354 (mod 8388608): B = 56154587426578 (mod 79164837199872), clock 43, endpoint 66779286779 + 94143178827 z. -/
def route1406 : Chain :=
  ⟨⟨56154587426578, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56154587426578 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 5950524 (mod 8388608): B = 56156191747858 (mod 79164837199872), clock 43, endpoint 66781194644 + 94143178827 z. -/
def route1407 : Chain :=
  ⟨⟨56156191747858, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56156191747858 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 5950745 (mod 8388608): B = 56158277365522 (mod 79164837199872), clock 43, endpoint 66783674873 + 94143178827 z. -/
def route1408 : Chain :=
  ⟨⟨56158277365522, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56158277365522 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 5951152 (mod 8388608): B = 56162118299410 (mod 79164837199872), clock 43, endpoint 601094182727 + 847288609443 z. -/
def route1409 : Chain :=
  ⟨⟨56162118299410, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56162118299410 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 5951446 (mod 8388608): B = 56164892831506 (mod 79164837199872), clock 43, endpoint 200374626035 + 282429536481 z. -/
def route1410 : Chain :=
  ⟨⟨56164892831506, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56164892831506 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 5951688 (mod 8388608): B = 56167176630034 (mod 79164837199872), clock 43, endpoint 1803444963698 + 2541865828329 z. -/
def route1411 : Chain :=
  ⟨⟨56167176630034, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56167176630034 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 5952030 (mod 8388608): B = 56170404146962 (mod 79164837199872), clock 43, endpoint 601182864830 + 847288609443 z. -/
def route1412 : Chain :=
  ⟨⟨56170404146962, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56170404146962 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 5952253 (mod 8388608): B = 56172508638994 (mod 79164837199872), clock 43, endpoint 7422288752 + 10460353203 z. -/
def route1413 : Chain :=
  ⟨⟨56172508638994, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56172508638994 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 5952301 (mod 8388608): B = 56172961623826 (mod 79164837199872), clock 43, endpoint 22267045820 + 31381059609 z. -/
def route1414 : Chain :=
  ⟨⟨56172961623826, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56172961623826 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 5952324 (mod 8388608): B = 56173178679058 (mod 79164837199872), clock 43, endpoint 601212560204 + 847288609443 z. -/
def route1415 : Chain :=
  ⟨⟨56173178679058, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56173178679058 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 5952657 (mod 8388608): B = 56176321261330 (mod 79164837199872), clock 43, endpoint 601246194761 + 847288609443 z. -/
def route1416 : Chain :=
  ⟨⟨56176321261330, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56176321261330 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 5953117 (mod 8388608): B = 56180662365970 (mod 79164837199872), clock 43, endpoint 200430885638 + 282429536481 z. -/
def route1417 : Chain :=
  ⟨⟨56180662365970, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56180662365970 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 5953257 (mod 8388608): B = 56181983571730 (mod 79164837199872), clock 43, endpoint 1803920392712 + 2541865828329 z. -/
def route1418 : Chain :=
  ⟨⟨56181983571730, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56181983571730 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 5953688 (mod 8388608): B = 56186050998034 (mod 79164837199872), clock 43, endpoint 200450110193 + 282429536481 z. -/
def route1419 : Chain :=
  ⟨⟨56186050998034, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56186050998034 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 5954003 (mod 8388608): B = 56189023710994 (mod 79164837199872), clock 43, endpoint 601382147051 + 847288609443 z. -/
def route1420 : Chain :=
  ⟨⟨56189023710994, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56189023710994 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 5954126 (mod 8388608): B = 56190184484626 (mod 79164837199872), clock 43, endpoint 1804183711886 + 2541865828329 z. -/
def route1421 : Chain :=
  ⟨⟨56190184484626, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56190184484626 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 5954493 (mod 8388608): B = 56193647931154 (mod 79164837199872), clock 43, endpoint 66825737705 + 94143178827 z. -/
def route1422 : Chain :=
  ⟨⟨56193647931154, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56193647931154 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 5954621 (mod 8388608): B = 56194855890706 (mod 79164837199872), clock 43, endpoint 7425241580 + 10460353203 z. -/
def route1423 : Chain :=
  ⟨⟨56194855890706, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56194855890706 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 5955167 (mod 8388608): B = 56200008593170 (mod 79164837199872), clock 43, endpoint 66833301833 + 94143178827 z. -/
def route1424 : Chain :=
  ⟨⟨56200008593170, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56200008593170 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 5955259 (mod 8388608): B = 56200876814098 (mod 79164837199872), clock 43, endpoint 66834334325 + 94143178827 z. -/
def route1425 : Chain :=
  ⟨⟨56200876814098, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56200876814098 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 5955634 (mod 8388608): B = 56204415758098 (mod 79164837199872), clock 43, endpoint 200515628558 + 282429536481 z. -/
def route1426 : Chain :=
  ⟨⟨56204415758098, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56204415758098 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 5955918 (mod 8388608): B = 56207095918354 (mod 79164837199872), clock 43, endpoint 601575571001 + 847288609443 z. -/
def route1427 : Chain :=
  ⟨⟨56207095918354, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56207095918354 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 5956048 (mod 8388608): B = 56208322752274 (mod 79164837199872), clock 43, endpoint 22281063023 + 31381059609 z. -/
def route1428 : Chain :=
  ⟨⟨56208322752274, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56208322752274 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 5956674 (mod 8388608): B = 56214230429458 (mod 79164837199872), clock 43, endpoint 7427801612 + 10460353203 z. -/
def route1429 : Chain :=
  ⟨⟨56214230429458, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56214230429458 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 5956791 (mod 8388608): B = 56215334579986 (mod 79164837199872), clock 43, endpoint 66851527565 + 94143178827 z. -/
def route1430 : Chain :=
  ⟨⟨56215334579986, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56215334579986 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 5957353 (mod 8388608): B = 56220638277394 (mod 79164837199872), clock 43, endpoint 66857834747 + 94143178827 z. -/
def route1431 : Chain :=
  ⟨⟨56220638277394, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56220638277394 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 5958222 (mod 8388608): B = 56228839190290 (mod 79164837199872), clock 43, endpoint 66867587309 + 94143178827 z. -/
def route1432 : Chain :=
  ⟨⟨56228839190290, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56228839190290 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 5958375 (mod 8388608): B = 56230283079442 (mod 79164837199872), clock 43, endpoint 200607913163 + 282429536481 z. -/
def route1433 : Chain :=
  ⟨⟨56230283079442, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56230283079442 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 5958705 (mod 8388608): B = 56233397350162 (mod 79164837199872), clock 43, endpoint 66873007892 + 94143178827 z. -/
def route1434 : Chain :=
  ⟨⟨56233397350162, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56233397350162 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 5958894 (mod 8388608): B = 56235180977938 (mod 79164837199872), clock 43, endpoint 1805628482723 + 2541865828329 z. -/
def route1435 : Chain :=
  ⟨⟨56235180977938, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56235180977938 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 5959113 (mod 8388608): B = 56237247721234 (mod 79164837199872), clock 43, endpoint 22292528924 + 31381059609 z. -/
def route1436 : Chain :=
  ⟨⟨56237247721234, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56237247721234 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 5959693 (mod 8388608): B = 56242721287954 (mod 79164837199872), clock 43, endpoint 66884095961 + 94143178827 z. -/
def route1437 : Chain :=
  ⟨⟨56242721287954, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56242721287954 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 5959826 (mod 8388608): B = 56243976433426 (mod 79164837199872), clock 43, endpoint 66885588587 + 94143178827 z. -/
def route1438 : Chain :=
  ⟨⟨56243976433426, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56243976433426 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 5961367 (mod 8388608): B = 56258519133970 (mod 79164837199872), clock 43, endpoint 200708648489 + 282429536481 z. -/
def route1439 : Chain :=
  ⟨⟨56258519133970, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56258519133970 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 5961616 (mod 8388608): B = 56260868992786 (mod 79164837199872), clock 43, endpoint 602151095627 + 847288609443 z. -/
def route1440 : Chain :=
  ⟨⟨56260868992786, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56260868992786 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 5962147 (mod 8388608): B = 56265880137490 (mod 79164837199872), clock 43, endpoint 200734909703 + 282429536481 z. -/
def route1441 : Chain :=
  ⟨⟨56265880137490, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56265880137490 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 5962387 (mod 8388608): B = 56268145061650 (mod 79164837199872), clock 43, endpoint 200742990077 + 282429536481 z. -/
def route1442 : Chain :=
  ⟨⟨56268145061650, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56268145061650 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 5962550 (mod 8388608): B = 56269683322642 (mod 79164837199872), clock 43, endpoint 200748477998 + 282429536481 z. -/
def route1443 : Chain :=
  ⟨⟨56269683322642, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56269683322642 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 5962868 (mod 8388608): B = 56272684347154 (mod 79164837199872), clock 43, endpoint 602277553478 + 847288609443 z. -/
def route1444 : Chain :=
  ⟨⟨56272684347154, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56272684347154 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 5962903 (mod 8388608): B = 56273014648594 (mod 79164837199872), clock 43, endpoint 602281088642 + 847288609443 z. -/
def route1445 : Chain :=
  ⟨⟨56273014648594, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56273014648594 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 5963118 (mod 8388608): B = 56275043643154 (mod 79164837199872), clock 43, endpoint 200767601549 + 282429536481 z. -/
def route1446 : Chain :=
  ⟨⟨56275043643154, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56275043643154 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 5963646 (mod 8388608): B = 56280026476306 (mod 79164837199872), clock 43, endpoint 602356135115 + 847288609443 z. -/
def route1447 : Chain :=
  ⟨⟨56280026476306, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56280026476306 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 5963664 (mod 8388608): B = 56280196345618 (mod 79164837199872), clock 43, endpoint 200785984400 + 282429536481 z. -/
def route1448 : Chain :=
  ⟨⟨56280196345618, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56280196345618 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 5963929 (mod 8388608): B = 56282697199378 (mod 79164837199872), clock 43, endpoint 66931635494 + 94143178827 z. -/
def route1449 : Chain :=
  ⟨⟨56282697199378, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56282697199378 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 5964031 (mod 8388608): B = 56283659792146 (mod 79164837199872), clock 43, endpoint 66932780213 + 94143178827 z. -/
def route1450 : Chain :=
  ⟨⟨56283659792146, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56283659792146 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 5964632 (mod 8388608): B = 56289331539730 (mod 79164837199872), clock 43, endpoint 602455725722 + 847288609443 z. -/
def route1451 : Chain :=
  ⟨⟨56289331539730, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56289331539730 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 5964647 (mod 8388608): B = 56289473097490 (mod 79164837199872), clock 43, endpoint 7437743714 + 10460353203 z. -/
def route1452 : Chain :=
  ⟨⟨56289473097490, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56289473097490 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 5964696 (mod 8388608): B = 56289935519506 (mod 79164837199872), clock 43, endpoint 66940243337 + 94143178827 z. -/
def route1453 : Chain :=
  ⟨⟨56289935519506, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56289935519506 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 5964936 (mod 8388608): B = 56292200443666 (mod 79164837199872), clock 43, endpoint 66942936794 + 94143178827 z. -/
def route1454 : Chain :=
  ⟨⟨56292200443666, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56292200443666 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 5964998 (mod 8388608): B = 56292785549074 (mod 79164837199872), clock 43, endpoint 200830897811 + 282429536481 z. -/
def route1455 : Chain :=
  ⟨⟨56292785549074, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56292785549074 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 5965110 (mod 8388608): B = 56293842513682 (mod 79164837199872), clock 43, endpoint 66944889551 + 94143178827 z. -/
def route1456 : Chain :=
  ⟨⟨56293842513682, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56293842513682 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 5965630 (mod 8388608): B = 56298749849362 (mod 79164837199872), clock 43, endpoint 602556528386 + 847288609443 z. -/
def route1457 : Chain :=
  ⟨⟨56298749849362, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56298749849362 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 5965899 (mod 8388608): B = 56301288451858 (mod 79164837199872), clock 43, endpoint 22317914765 + 31381059609 z. -/
def route1458 : Chain :=
  ⟨⟨56301288451858, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56301288451858 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 5965984 (mod 8388608): B = 56302090612498 (mod 79164837199872), clock 43, endpoint 200864094680 + 282429536481 z. -/
def route1459 : Chain :=
  ⟨⟨56302090612498, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56302090612498 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 5966971 (mod 8388608): B = 56311405113106 (mod 79164837199872), clock 43, endpoint 200897325218 + 282429536481 z. -/
def route1460 : Chain :=
  ⟨⟨56311405113106, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56311405113106 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 5967153 (mod 8388608): B = 56313122680594 (mod 79164837199872), clock 43, endpoint 22322605871 + 31381059609 z. -/
def route1461 : Chain :=
  ⟨⟨56313122680594, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56313122680594 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 5967234 (mod 8388608): B = 56313887092498 (mod 79164837199872), clock 43, endpoint 66968726654 + 94143178827 z. -/
def route1462 : Chain :=
  ⟨⟨56313887092498, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56313887092498 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 5968595 (mod 8388608): B = 56326731099922 (mod 79164837199872), clock 43, endpoint 200952002414 + 282429536481 z. -/
def route1463 : Chain :=
  ⟨⟨56326731099922, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56326731099922 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 5968675 (mod 8388608): B = 56327486074642 (mod 79164837199872), clock 43, endpoint 602864087615 + 847288609443 z. -/
def route1464 : Chain :=
  ⟨⟨56327486074642, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56327486074642 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 5968754 (mod 8388608): B = 56328231612178 (mod 79164837199872), clock 43, endpoint 22328595074 + 31381059609 z. -/
def route1465 : Chain :=
  ⟨⟨56328231612178, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56328231612178 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 5969427 (mod 8388608): B = 56334582837010 (mod 79164837199872), clock 43, endpoint 66993338126 + 94143178827 z. -/
def route1466 : Chain :=
  ⟨⟨56334582837010, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56334582837010 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 5969811 (mod 8388608): B = 56338206715666 (mod 79164837199872), clock 43, endpoint 66997647659 + 94143178827 z. -/
def route1467 : Chain :=
  ⟨⟨56338206715666, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56338206715666 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 5969984 (mod 8388608): B = 56339839348498 (mod 79164837199872), clock 43, endpoint 66999589193 + 94143178827 z. -/
def route1468 : Chain :=
  ⟨⟨56339839348498, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56339839348498 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 5970031 (mod 8388608): B = 56340282896146 (mod 79164837199872), clock 43, endpoint 7444457408 + 10460353203 z. -/
def route1469 : Chain :=
  ⟨⟨56340282896146, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56340282896146 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 5970051 (mod 8388608): B = 56340471639826 (mod 79164837199872), clock 43, endpoint 603003070046 + 847288609443 z. -/
def route1470 : Chain :=
  ⟨⟨56340471639826, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56340471639826 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 5970835 (mod 8388608): B = 56347870392082 (mod 79164837199872), clock 43, endpoint 201027419237 + 282429536481 z. -/
def route1471 : Chain :=
  ⟨⟨56347870392082, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56347870392082 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 5970893 (mod 8388608): B = 56348417748754 (mod 79164837199872), clock 43, endpoint 67009790666 + 94143178827 z. -/
def route1472 : Chain :=
  ⟨⟨56348417748754, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56348417748754 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 5971438 (mod 8388608): B = 56353561014034 (mod 79164837199872), clock 43, endpoint 201047721176 + 282429536481 z. -/
def route1473 : Chain :=
  ⟨⟨56353561014034, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56353561014034 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 5971655 (mod 8388608): B = 56355608882962 (mod 79164837199872), clock 43, endpoint 67018342394 + 94143178827 z. -/
def route1474 : Chain :=
  ⟨⟨56355608882962, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56355608882962 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 5971740 (mod 8388608): B = 56356411043602 (mod 79164837199872), clock 43, endpoint 201057888980 + 282429536481 z. -/
def route1475 : Chain :=
  ⟨⟨56356411043602, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56356411043602 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 5971761 (mod 8388608): B = 56356609224466 (mod 79164837199872), clock 43, endpoint 22339844003 + 31381059609 z. -/
def route1476 : Chain :=
  ⟨⟨56356609224466, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56356609224466 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 5972440 (mod 8388608): B = 56363017072402 (mod 79164837199872), clock 43, endpoint 201081456740 + 282429536481 z. -/
def route1477 : Chain :=
  ⟨⟨56363017072402, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56363017072402 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 5972472 (mod 8388608): B = 56363319062290 (mod 79164837199872), clock 43, endpoint 201082534121 + 282429536481 z. -/
def route1478 : Chain :=
  ⟨⟨56363319062290, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56363319062290 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 5972784 (mod 8388608): B = 56366263463698 (mod 79164837199872), clock 43, endpoint 1809837347456 + 2541865828329 z. -/
def route1479 : Chain :=
  ⟨⟨56366263463698, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56366263463698 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 5972958 (mod 8388608): B = 56367905533714 (mod 79164837199872), clock 43, endpoint 201098896877 + 282429536481 z. -/
def route1480 : Chain :=
  ⟨⟨56367905533714, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56367905533714 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 5973063 (mod 8388608): B = 56368896438034 (mod 79164837199872), clock 43, endpoint 201102432041 + 282429536481 z. -/
def route1481 : Chain :=
  ⟨⟨56368896438034, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56368896438034 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 5973089 (mod 8388608): B = 56369141804818 (mod 79164837199872), clock 43, endpoint 67034435807 + 94143178827 z. -/
def route1482 : Chain :=
  ⟨⟨56369141804818, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56369141804818 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 5973175 (mod 8388608): B = 56369953402642 (mod 79164837199872), clock 43, endpoint 22345133654 + 31381059609 z. -/
def route1483 : Chain :=
  ⟨⟨56369953402642, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56369953402642 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 5973223 (mod 8388608): B = 56370406387474 (mod 79164837199872), clock 43, endpoint 67035939653 + 94143178827 z. -/
def route1484 : Chain :=
  ⟨⟨56370406387474, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56370406387474 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 5973590 (mod 8388608): B = 56373869834002 (mod 79164837199872), clock 43, endpoint 603360525584 + 847288609443 z. -/
def route1485 : Chain :=
  ⟨⟨56373869834002, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56373869834002 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 5973848 (mod 8388608): B = 56376304627474 (mod 79164837199872), clock 43, endpoint 67042953866 + 94143178827 z. -/
def route1486 : Chain :=
  ⟨⟨56376304627474, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56376304627474 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 5974143 (mod 8388608): B = 56379088596754 (mod 79164837199872), clock 43, endpoint 201138793724 + 282429536481 z. -/
def route1487 : Chain :=
  ⟨⟨56379088596754, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56379088596754 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 5974228 (mod 8388608): B = 56379890757394 (mod 79164837199872), clock 43, endpoint 603424966565 + 847288609443 z. -/
def route1488 : Chain :=
  ⟨⟨56379890757394, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56379890757394 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 5974711 (mod 8388608): B = 56384448917266 (mod 79164837199872), clock 43, endpoint 201157917275 + 282429536481 z. -/
def route1489 : Chain :=
  ⟨⟨56384448917266, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56384448917266 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 5975314 (mod 8388608): B = 56390139539218 (mod 79164837199872), clock 43, endpoint 67059406406 + 94143178827 z. -/
def route1490 : Chain :=
  ⟨⟨56390139539218, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56390139539218 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 5975581 (mod 8388608): B = 56392659267346 (mod 79164837199872), clock 43, endpoint 22354134293 + 31381059609 z. -/
def route1491 : Chain :=
  ⟨⟨56392659267346, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56392659267346 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 5975638 (mod 8388608): B = 56393197186834 (mod 79164837199872), clock 43, endpoint 1810702149464 + 2541865828329 z. -/
def route1492 : Chain :=
  ⟨⟨56393197186834, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56393197186834 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 5975906 (mod 8388608): B = 56395726352146 (mod 79164837199872), clock 43, endpoint 67066050269 + 94143178827 z. -/
def route1493 : Chain :=
  ⟨⟨56395726352146, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56395726352146 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 5976020 (mod 8388608): B = 56396802191122 (mod 79164837199872), clock 43, endpoint 603605966939 + 847288609443 z. -/
def route1494 : Chain :=
  ⟨⟨56396802191122, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56396802191122 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 5976111 (mod 8388608): B = 56397660974866 (mod 79164837199872), clock 43, endpoint 2484012998 + 3486784401 z. -/
def route1495 : Chain :=
  ⟨⟨56397660974866, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56397660974866 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 5976178 (mod 8388608): B = 56398293266194 (mod 79164837199872), clock 43, endpoint 603621925679 + 847288609443 z. -/
def route1496 : Chain :=
  ⟨⟨56398293266194, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56398293266194 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 5976415 (mod 8388608): B = 56400529878802 (mod 79164837199872), clock 43, endpoint 22357254215 + 31381059609 z. -/
def route1497 : Chain :=
  ⟨⟨56400529878802, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56400529878802 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 5976546 (mod 8388608): B = 56401766149906 (mod 79164837199872), clock 43, endpoint 201219698468 + 282429536481 z. -/
def route1498 : Chain :=
  ⟨⟨56401766149906, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56401766149906 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 5976598 (mod 8388608): B = 56402256883474 (mod 79164837199872), clock 43, endpoint 67073816405 + 94143178827 z. -/
def route1499 : Chain :=
  ⟨⟨56402256883474, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56402256883474 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 5976752 (mod 8388608): B = 56403710209810 (mod 79164837199872), clock 43, endpoint 1811039707082 + 2541865828329 z. -/
def route1500 : Chain :=
  ⟨⟨56403710209810, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56403710209810 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 5976764 (mod 8388608): B = 56403823456018 (mod 79164837199872), clock 43, endpoint 201227038139 + 282429536481 z. -/
def route1501 : Chain :=
  ⟨⟨56403823456018, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56403823456018 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 5976969 (mod 8388608): B = 56405758078738 (mod 79164837199872), clock 43, endpoint 22359326681 + 31381059609 z. -/
def route1502 : Chain :=
  ⟨⟨56405758078738, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56405758078738 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 5977074 (mod 8388608): B = 56406748983058 (mod 79164837199872), clock 43, endpoint 22359719477 + 31381059609 z. -/
def route1503 : Chain :=
  ⟨⟨56406748983058, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56406748983058 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 5977319 (mod 8388608): B = 56409061093138 (mod 79164837199872), clock 43, endpoint 22360636001 + 31381059609 z. -/
def route1504 : Chain :=
  ⟨⟨56409061093138, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56409061093138 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 5977415 (mod 8388608): B = 56409967062802 (mod 79164837199872), clock 43, endpoint 201248956154 + 282429536481 z. -/
def route1505 : Chain :=
  ⟨⟨56409967062802, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56409967062802 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 5977625 (mod 8388608): B = 56411948871442 (mod 79164837199872), clock 43, endpoint 201256026482 + 282429536481 z. -/
def route1506 : Chain :=
  ⟨⟨56411948871442, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56411948871442 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 5977679 (mod 8388608): B = 56412458479378 (mod 79164837199872), clock 43, endpoint 67085948189 + 94143178827 z. -/
def route1507 : Chain :=
  ⟨⟨56412458479378, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56412458479378 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 5977814 (mod 8388608): B = 56413732499218 (mod 79164837199872), clock 43, endpoint 603787169324 + 847288609443 z. -/
def route1508 : Chain :=
  ⟨⟨56413732499218, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56413732499218 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 5977832 (mod 8388608): B = 56413902368530 (mod 79164837199872), clock 43, endpoint 201262995803 + 282429536481 z. -/
def route1509 : Chain :=
  ⟨⟨56413902368530, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56413902368530 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 5978042 (mod 8388608): B = 56415884177170 (mod 79164837199872), clock 43, endpoint 201270066131 + 282429536481 z. -/
def route1510 : Chain :=
  ⟨⟨56415884177170, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56415884177170 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 5978258 (mod 8388608): B = 56417922608914 (mod 79164837199872), clock 43, endpoint 22364148719 + 31381059609 z. -/
def route1511 : Chain :=
  ⟨⟨56417922608914, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56417922608914 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 5978435 (mod 8388608): B = 56419592990482 (mod 79164837199872), clock 43, endpoint 201283297742 + 282429536481 z. -/
def route1512 : Chain :=
  ⟨⟨56419592990482, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56419592990482 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 5978551 (mod 8388608): B = 56420687703826 (mod 79164837199872), clock 43, endpoint 67095734420 + 94143178827 z. -/
def route1513 : Chain :=
  ⟨⟨56420687703826, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56420687703826 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 5978607 (mod 8388608): B = 56421216186130 (mod 79164837199872), clock 43, endpoint 7455151433 + 10460353203 z. -/
def route1514 : Chain :=
  ⟨⟨56421216186130, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56421216186130 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 5978916 (mod 8388608): B = 56424132275986 (mod 79164837199872), clock 43, endpoint 603898476473 + 847288609443 z. -/
def route1515 : Chain :=
  ⟨⟨56424132275986, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56424132275986 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 5978992 (mod 8388608): B = 56424849501970 (mod 79164837199872), clock 43, endpoint 201302050943 + 282429536481 z. -/
def route1516 : Chain :=
  ⟨⟨56424849501970, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56424849501970 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 5979035 (mod 8388608): B = 56425255300882 (mod 79164837199872), clock 43, endpoint 67101166226 + 94143178827 z. -/
def route1517 : Chain :=
  ⟨⟨56425255300882, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56425255300882 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 5979166 (mod 8388608): B = 56426491571986 (mod 79164837199872), clock 43, endpoint 201307909214 + 282429536481 z. -/
def route1518 : Chain :=
  ⟨⟨56426491571986, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56426491571986 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 5979276 (mod 8388608): B = 56427529662226 (mod 79164837199872), clock 43, endpoint 603934838156 + 847288609443 z. -/
def route1519 : Chain :=
  ⟨⟨56427529662226, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56427529662226 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 5979694 (mod 8388608): B = 56431474405138 (mod 79164837199872), clock 43, endpoint 603977058110 + 847288609443 z. -/
def route1520 : Chain :=
  ⟨⟨56431474405138, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56431474405138 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 5979817 (mod 8388608): B = 56432635178770 (mod 79164837199872), clock 43, endpoint 201329827229 + 282429536481 z. -/
def route1521 : Chain :=
  ⟨⟨56432635178770, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56432635178770 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 5979908 (mod 8388608): B = 56433493962514 (mod 79164837199872), clock 43, endpoint 1811996019326 + 2541865828329 z. -/
def route1522 : Chain :=
  ⟨⟨56433493962514, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56433493962514 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 5980286 (mod 8388608): B = 56437061218066 (mod 79164837199872), clock 43, endpoint 604036852877 + 847288609443 z. -/
def route1523 : Chain :=
  ⟨⟨56437061218066, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56437061218066 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 5980324 (mod 8388608): B = 56437419831058 (mod 79164837199872), clock 43, endpoint 67115632340 + 94143178827 z. -/
def route1524 : Chain :=
  ⟨⟨56437419831058, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56437419831058 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 5980881 (mod 8388608): B = 56442676342546 (mod 79164837199872), clock 43, endpoint 67121883407 + 94143178827 z. -/
def route1525 : Chain :=
  ⟨⟨56442676342546, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56442676342546 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 5980947 (mod 8388608): B = 56443299196690 (mod 79164837199872), clock 43, endpoint 604103616965 + 847288609443 z. -/
def route1526 : Chain :=
  ⟨⟨56443299196690, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56443299196690 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 5980967 (mod 8388608): B = 56443487940370 (mod 79164837199872), clock 43, endpoint 201368545688 + 282429536481 z. -/
def route1527 : Chain :=
  ⟨⟨56443487940370, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56443487940370 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 5981089 (mod 8388608): B = 56444639276818 (mod 79164837199872), clock 43, endpoint 67124217737 + 94143178827 z. -/
def route1528 : Chain :=
  ⟨⟨56444639276818, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56444639276818 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 5981185 (mod 8388608): B = 56445545246482 (mod 79164837199872), clock 43, endpoint 7458366125 + 10460353203 z. -/
def route1529 : Chain :=
  ⟨⟨56445545246482, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56445545246482 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 5981382 (mod 8388608): B = 56447404371730 (mod 79164837199872), clock 43, endpoint 1812442661993 + 2541865828329 z. -/
def route1530 : Chain :=
  ⟨⟨56447404371730, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56447404371730 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 5981473 (mod 8388608): B = 56448263155474 (mod 79164837199872), clock 43, endpoint 67128527270 + 94143178827 z. -/
def route1531 : Chain :=
  ⟨⟨56448263155474, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56448263155474 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 5981611 (mod 8388608): B = 56449565486866 (mod 79164837199872), clock 43, endpoint 67130076008 + 94143178827 z. -/
def route1532 : Chain :=
  ⟨⟨56449565486866, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56449565486866 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 5981889 (mod 8388608): B = 56452189024018 (mod 79164837199872), clock 43, endpoint 67133195930 + 94143178827 z. -/
def route1533 : Chain :=
  ⟨⟨56452189024018, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56452189024018 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 5981995 (mod 8388608): B = 56453189365522 (mod 79164837199872), clock 43, endpoint 67134385541 + 94143178827 z. -/
def route1534 : Chain :=
  ⟨⟨56453189365522, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56453189365522 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 5982205 (mod 8388608): B = 56455171174162 (mod 79164837199872), clock 43, endpoint 67136742317 + 94143178827 z. -/
def route1535 : Chain :=
  ⟨⟨56455171174162, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56455171174162 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 5982685 (mod 8388608): B = 56459701022482 (mod 79164837199872), clock 43, endpoint 22380709745 + 31381059609 z. -/
def route1536 : Chain :=
  ⟨⟨56459701022482, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56459701022482 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 5982889 (mod 8388608): B = 56461626208018 (mod 79164837199872), clock 43, endpoint 22381472891 + 31381059609 z. -/
def route1537 : Chain :=
  ⟨⟨56461626208018, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56461626208018 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 5983540 (mod 8388608): B = 56467769814802 (mod 79164837199872), clock 43, endpoint 1813096566245 + 2541865828329 z. -/
def route1538 : Chain :=
  ⟨⟨56467769814802, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56467769814802 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 5984064 (mod 8388608): B = 56472714899218 (mod 79164837199872), clock 43, endpoint 201472816178 + 282429536481 z. -/
def route1539 : Chain :=
  ⟨⟨56472714899218, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56472714899218 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 5984146 (mod 8388608): B = 56473488748306 (mod 79164837199872), clock 43, endpoint 22386175220 + 31381059609 z. -/
def route1540 : Chain :=
  ⟨⟨56473488748306, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56473488748306 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 5984461 (mod 8388608): B = 56476461461266 (mod 79164837199872), clock 43, endpoint 22387353608 + 31381059609 z. -/
def route1541 : Chain :=
  ⟨⟨56476461461266, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56476461461266 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 5985819 (mod 8388608): B = 56489277157138 (mod 79164837199872), clock 43, endpoint 201531903911 + 282429536481 z. -/
def route1542 : Chain :=
  ⟨⟨56489277157138, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56489277157138 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 5986006 (mod 8388608): B = 56491041910546 (mod 79164837199872), clock 43, endpoint 604614599606 + 847288609443 z. -/
def route1543 : Chain :=
  ⟨⟨56491041910546, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56491041910546 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 5986032 (mod 8388608): B = 56491287277330 (mod 79164837199872), clock 43, endpoint 67179691748 + 94143178827 z. -/
def route1544 : Chain :=
  ⟨⟨56491287277330, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56491287277330 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 5986332 (mod 8388608): B = 56494118432530 (mod 79164837199872), clock 43, endpoint 604647527129 + 847288609443 z. -/
def route1545 : Chain :=
  ⟨⟨56494118432530, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56494118432530 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 5986466 (mod 8388608): B = 56495383015186 (mod 79164837199872), clock 43, endpoint 201553687253 + 282429536481 z. -/
def route1546 : Chain :=
  ⟨⟨56495383015186, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56495383015186 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 5986543 (mod 8388608): B = 56496109678354 (mod 79164837199872), clock 43, endpoint 22395142190 + 31381059609 z. -/
def route1547 : Chain :=
  ⟨⟨56496109678354, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56496109678354 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 5986801 (mod 8388608): B = 56498544471826 (mod 79164837199872), clock 43, endpoint 67188322037 + 94143178827 z. -/
def route1548 : Chain :=
  ⟨⟨56498544471826, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56498544471826 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 5987076 (mod 8388608): B = 56501139697426 (mod 79164837199872), clock 43, endpoint 67191408290 + 94143178827 z. -/
def route1549 : Chain :=
  ⟨⟨56501139697426, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56501139697426 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 5987393 (mod 8388608): B = 56504131284754 (mod 79164837199872), clock 43, endpoint 67194965900 + 94143178827 z. -/
def route1550 : Chain :=
  ⟨⟨56504131284754, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56504131284754 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 5987406 (mod 8388608): B = 56504253968146 (mod 79164837199872), clock 43, endpoint 201585335384 + 282429536481 z. -/
def route1551 : Chain :=
  ⟨⟨56504253968146, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56504253968146 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 5987414 (mod 8388608): B = 56504329465618 (mod 79164837199872), clock 43, endpoint 604756814186 + 847288609443 z. -/
def route1552 : Chain :=
  ⟨⟨56504329465618, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56504329465618 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 5987649 (mod 8388608): B = 56506547203858 (mod 79164837199872), clock 43, endpoint 201593516762 + 282429536481 z. -/
def route1553 : Chain :=
  ⟨⟨56506547203858, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56506547203858 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 5987703 (mod 8388608): B = 56507056811794 (mod 79164837199872), clock 43, endpoint 67198444949 + 94143178827 z. -/
def route1554 : Chain :=
  ⟨⟨56507056811794, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56507056811794 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 5988310 (mod 8388608): B = 56512785182482 (mod 79164837199872), clock 43, endpoint 1814541943124 + 2541865828329 z. -/
def route1555 : Chain :=
  ⟨⟨56512785182482, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56512785182482 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 5988505 (mod 8388608): B = 56514625433362 (mod 79164837199872), clock 43, endpoint 67207445588 + 94143178827 z. -/
def route1556 : Chain :=
  ⟨⟨56514625433362, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56514625433362 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 5988590 (mod 8388608): B = 56515427594002 (mod 79164837199872), clock 43, endpoint 201625198562 + 282429536481 z. -/
def route1557 : Chain :=
  ⟨⟨56515427594002, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56515427594002 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 5988594 (mod 8388608): B = 56515465342738 (mod 79164837199872), clock 43, endpoint 604875999701 + 847288609443 z. -/
def route1558 : Chain :=
  ⟨⟨56515465342738, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56515465342738 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 5988636 (mod 8388608): B = 56515861704466 (mod 79164837199872), clock 43, endpoint 604880241896 + 847288609443 z. -/
def route1559 : Chain :=
  ⟨⟨56515861704466, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56515861704466 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 5988856 (mod 8388608): B = 56517937884946 (mod 79164837199872), clock 43, endpoint 201634154309 + 282429536481 z. -/
def route1560 : Chain :=
  ⟨⟨56517937884946, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56517937884946 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 5989703 (mod 8388608): B = 56525931179794 (mod 79164837199872), clock 43, endpoint 201662671295 + 282429536481 z. -/
def route1561 : Chain :=
  ⟨⟨56525931179794, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56525931179794 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 5989795 (mod 8388608): B = 56526799400722 (mod 79164837199872), clock 43, endpoint 201665768771 + 282429536481 z. -/
def route1562 : Chain :=
  ⟨⟨56526799400722, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56526799400722 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 5989993 (mod 8388608): B = 56528667963154 (mod 79164837199872), clock 43, endpoint 2489783150 + 3486784401 z. -/
def route1563 : Chain :=
  ⟨⟨56528667963154, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56528667963154 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 5990365 (mod 8388608): B = 56532178595602 (mod 79164837199872), clock 43, endpoint 201684959660 + 282429536481 z. -/
def route1564 : Chain :=
  ⟨⟨56532178595602, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56532178595602 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 5990523 (mod 8388608): B = 56533669670674 (mod 79164837199872), clock 43, endpoint 67230093080 + 94143178827 z. -/
def route1565 : Chain :=
  ⟨⟨56533669670674, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56533669670674 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 5990735 (mod 8388608): B = 56535670353682 (mod 79164837199872), clock 43, endpoint 67232472302 + 94143178827 z. -/
def route1566 : Chain :=
  ⟨⟨56535670353682, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56535670353682 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 5990929 (mod 8388608): B = 56537501167378 (mod 79164837199872), clock 43, endpoint 22411549838 + 31381059609 z. -/
def route1567 : Chain :=
  ⟨⟨56537501167378, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56537501167378 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 5991363 (mod 8388608): B = 56541596905234 (mod 79164837199872), clock 43, endpoint 605155681640 + 847288609443 z. -/
def route1568 : Chain :=
  ⟨⟨56541596905234, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56541596905234 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 5991521 (mod 8388608): B = 56543087980306 (mod 79164837199872), clock 43, endpoint 22413764459 + 31381059609 z. -/
def route1569 : Chain :=
  ⟨⟨56543087980306, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56543087980306 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 5991582 (mod 8388608): B = 56543663648530 (mod 79164837199872), clock 43, endpoint 201725933888 + 282429536481 z. -/
def route1570 : Chain :=
  ⟨⟨56543663648530, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56543663648530 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 5991919 (mod 8388608): B = 56546843979538 (mod 79164837199872), clock 43, endpoint 67245760028 + 94143178827 z. -/
def route1571 : Chain :=
  ⟨⟨56546843979538, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56546843979538 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 5991951 (mod 8388608): B = 56547145969426 (mod 79164837199872), clock 43, endpoint 67246119155 + 94143178827 z. -/
def route1572 : Chain :=
  ⟨⟨56547145969426, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56547145969426 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 5992043 (mod 8388608): B = 56548014190354 (mod 79164837199872), clock 43, endpoint 22415717216 + 31381059609 z. -/
def route1573 : Chain :=
  ⟨⟨56548014190354, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56548014190354 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 5992771 (mod 8388608): B = 56554884460306 (mod 79164837199872), clock 43, endpoint 605297896220 + 847288609443 z. -/
def route1574 : Chain :=
  ⟨⟨56554884460306, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56554884460306 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 5993328 (mod 8388608): B = 56560140971794 (mod 79164837199872), clock 43, endpoint 605354155823 + 847288609443 z. -/
def route1575 : Chain :=
  ⟨⟨56560140971794, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56560140971794 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 5994124 (mod 8388608): B = 56567652970258 (mod 79164837199872), clock 43, endpoint 201811518515 + 282429536481 z. -/
def route1576 : Chain :=
  ⟨⟨56567652970258, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56567652970258 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 5994194 (mod 8388608): B = 56568313573138 (mod 79164837199872), clock 43, endpoint 201813875291 + 282429536481 z. -/
def route1577 : Chain :=
  ⟨⟨56568313573138, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56568313573138 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 5994426 (mod 8388608): B = 56570502999826 (mod 79164837199872), clock 43, endpoint 201821686319 + 282429536481 z. -/
def route1578 : Chain :=
  ⟨⟨56570502999826, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56570502999826 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 5994835 (mod 8388608): B = 56574362808082 (mod 79164837199872), clock 43, endpoint 201835456622 + 282429536481 z. -/
def route1579 : Chain :=
  ⟨⟨56574362808082, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56574362808082 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 5994955 (mod 8388608): B = 56575495270162 (mod 79164837199872), clock 43, endpoint 67279832273 + 94143178827 z. -/
def route1580 : Chain :=
  ⟨⟨56575495270162, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56575495270162 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 5995427 (mod 8388608): B = 56579949621010 (mod 79164837199872), clock 43, endpoint 201855388211 + 282429536481 z. -/
def route1581 : Chain :=
  ⟨⟨56579949621010, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56579949621010 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 5995977 (mod 8388608): B = 56585140072210 (mod 79164837199872), clock 43, endpoint 22430433971 + 31381059609 z. -/
def route1582 : Chain :=
  ⟨⟨56585140072210, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56585140072210 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 5996407 (mod 8388608): B = 56589198061330 (mod 79164837199872), clock 43, endpoint 67296127691 + 94143178827 z. -/
def route1583 : Chain :=
  ⟨⟨56589198061330, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56589198061330 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 5996970 (mod 8388608): B = 56594511195922 (mod 79164837199872), clock 43, endpoint 67302446096 + 94143178827 z. -/
def route1584 : Chain :=
  ⟨⟨56594511195922, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56594511195922 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 5997648 (mod 8388608): B = 56600909606674 (mod 79164837199872), clock 43, endpoint 22436685038 + 31381059609 z. -/
def route1585 : Chain :=
  ⟨⟨56600909606674, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56600909606674 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 5997799 (mod 8388608): B = 56602334621458 (mod 79164837199872), clock 43, endpoint 67311749747 + 94143178827 z. -/
def route1586 : Chain :=
  ⟨⟨56602334621458, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56602334621458 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 5998422 (mod 8388608): B = 56608213987090 (mod 79164837199872), clock 43, endpoint 5452818062654 + 7625597484987 z. -/
def route1587 : Chain :=
  ⟨⟨56608213987090, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56608213987090 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 5998808 (mod 8388608): B = 56611856740114 (mod 79164837199872), clock 43, endpoint 67323073493 + 94143178827 z. -/
def route1588 : Chain :=
  ⟨⟨56611856740114, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56611856740114 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 5998902 (mod 8388608): B = 56612743835410 (mod 79164837199872), clock 43, endpoint 22441376144 + 31381059609 z. -/
def route1589 : Chain :=
  ⟨⟨56612743835410, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56612743835410 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 5999102 (mod 8388608): B = 56614631272210 (mod 79164837199872), clock 43, endpoint 201979118936 + 282429536481 z. -/
def route1590 : Chain :=
  ⟨⟨56614631272210, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56614631272210 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 5999223 (mod 8388608): B = 56615773171474 (mod 79164837199872), clock 43, endpoint 605949578372 + 847288609443 z. -/
def route1591 : Chain :=
  ⟨⟨56615773171474, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56615773171474 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 5999389 (mod 8388608): B = 56617339744018 (mod 79164837199872), clock 43, endpoint 22443197969 + 31381059609 z. -/
def route1592 : Chain :=
  ⟨⟨56617339744018, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56617339744018 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 5999982 (mod 8388608): B = 56622935994130 (mod 79164837199872), clock 43, endpoint 606026240918 + 847288609443 z. -/
def route1593 : Chain :=
  ⟨⟨56622935994130, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56622935994130 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 6000070 (mod 8388608): B = 56623766466322 (mod 79164837199872), clock 43, endpoint 606035129330 + 847288609443 z. -/
def route1594 : Chain :=
  ⟨⟨56623766466322, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56623766466322 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 6000339 (mod 8388608): B = 56626305068818 (mod 79164837199872), clock 43, endpoint 67340255510 + 94143178827 z. -/
def route1595 : Chain :=
  ⟨⟨56626305068818, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56626305068818 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 6000425 (mod 8388608): B = 56627116666642 (mod 79164837199872), clock 43, endpoint 202023661997 + 282429536481 z. -/
def route1596 : Chain :=
  ⟨⟨56627116666642, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56627116666642 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 6000573 (mod 8388608): B = 56628513369874 (mod 79164837199872), clock 43, endpoint 22447627211 + 31381059609 z. -/
def route1597 : Chain :=
  ⟨⟨56628513369874, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56628513369874 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 6000895 (mod 8388608): B = 56631552143122 (mod 79164837199872), clock 43, endpoint 606118458188 + 847288609443 z. -/
def route1598 : Chain :=
  ⟨⟨56631552143122, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56631552143122 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 6000946 (mod 8388608): B = 56632033439506 (mod 79164837199872), clock 43, endpoint 1818370828271 + 2541865828329 z. -/
def route1599 : Chain :=
  ⟨⟨56632033439506, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56632033439506 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 6001060 (mod 8388608): B = 56633109278482 (mod 79164837199872), clock 43, endpoint 606135123956 + 847288609443 z. -/
def route1600 : Chain :=
  ⟨⟨56633109278482, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56633109278482 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 6001091 (mod 8388608): B = 56633401831186 (mod 79164837199872), clock 43, endpoint 606138255101 + 847288609443 z. -/
def route1601 : Chain :=
  ⟨⟨56633401831186, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56633401831186 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 6001444 (mod 8388608): B = 56636733157138 (mod 79164837199872), clock 43, endpoint 606173909750 + 847288609443 z. -/
def route1602 : Chain :=
  ⟨⟨56636733157138, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56636733157138 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 6001487 (mod 8388608): B = 56637138956050 (mod 79164837199872), clock 43, endpoint 606178252955 + 847288609443 z. -/
def route1603 : Chain :=
  ⟨⟨56637138956050, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56637138956050 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 6001662 (mod 8388608): B = 56638790463250 (mod 79164837199872), clock 43, endpoint 67355103197 + 94143178827 z. -/
def route1604 : Chain :=
  ⟨⟨56638790463250, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56638790463250 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 6001724 (mod 8388608): B = 56639375568658 (mod 79164837199872), clock 43, endpoint 202067397020 + 282429536481 z. -/
def route1605 : Chain :=
  ⟨⟨56639375568658, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56639375568658 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 6001725 (mod 8388608): B = 56639385005842 (mod 79164837199872), clock 43, endpoint 22451936744 + 31381059609 z. -/
def route1606 : Chain :=
  ⟨⟨56639385005842, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56639385005842 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 6003488 (mod 8388608): B = 56656022761234 (mod 79164837199872), clock 43, endpoint 202126787768 + 282429536481 z. -/
def route1607 : Chain :=
  ⟨⟨56656022761234, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56656022761234 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 6003696 (mod 8388608): B = 56657985695506 (mod 79164837199872), clock 43, endpoint 1819204116824 + 2541865828329 z. -/
def route1608 : Chain :=
  ⟨⟨56657985695506, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56657985695506 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 6003769 (mod 8388608): B = 56658674609938 (mod 79164837199872), clock 43, endpoint 202136248541 + 282429536481 z. -/
def route1609 : Chain :=
  ⟨⟨56658674609938, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56658674609938 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 6004095 (mod 8388608): B = 56661751131922 (mod 79164837199872), clock 43, endpoint 202147224380 + 282429536481 z. -/
def route1610 : Chain :=
  ⟨⟨56661751131922, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56661751131922 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 6004224 (mod 8388608): B = 56662968528658 (mod 79164837199872), clock 43, endpoint 606454702742 + 847288609443 z. -/
def route1611 : Chain :=
  ⟨⟨56662968528658, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56662968528658 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 6004932 (mod 8388608): B = 56669650054930 (mod 79164837199872), clock 43, endpoint 606526214051 + 847288609443 z. -/
def route1612 : Chain :=
  ⟨⟨56669650054930, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56669650054930 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 6005224 (mod 8388608): B = 56672405712658 (mod 79164837199872), clock 43, endpoint 1819667122244 + 2541865828329 z. -/
def route1613 : Chain :=
  ⟨⟨56672405712658, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56672405712658 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 6005376 (mod 8388608): B = 56673840164626 (mod 79164837199872), clock 43, endpoint 22465594820 + 31381059609 z. -/
def route1614 : Chain :=
  ⟨⟨56673840164626, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56673840164626 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 6005586 (mod 8388608): B = 56675821973266 (mod 79164837199872), clock 43, endpoint 22466380412 + 31381059609 z. -/
def route1615 : Chain :=
  ⟨⟨56675821973266, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56675821973266 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 6005666 (mod 8388608): B = 56676576947986 (mod 79164837199872), clock 43, endpoint 67400039054 + 94143178827 z. -/
def route1616 : Chain :=
  ⟨⟨56676576947986, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56676576947986 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 6005981 (mod 8388608): B = 56679549660946 (mod 79164837199872), clock 43, endpoint 67403574218 + 94143178827 z. -/
def route1617 : Chain :=
  ⟨⟨56679549660946, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56679549660946 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 6006014 (mod 8388608): B = 56679861088018 (mod 79164837199872), clock 43, endpoint 1819906503320 + 2541865828329 z. -/
def route1618 : Chain :=
  ⟨⟨56679861088018, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56679861088018 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 6006046 (mod 8388608): B = 56680163077906 (mod 79164837199872), clock 43, endpoint 606638733257 + 847288609443 z. -/
def route1619 : Chain :=
  ⟨⟨56680163077906, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56680163077906 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 6006049 (mod 8388608): B = 56680191389458 (mod 79164837199872), clock 43, endpoint 67404337364 + 94143178827 z. -/
def route1620 : Chain :=
  ⟨⟨56680191389458, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56680191389458 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 6006104 (mod 8388608): B = 56680710434578 (mod 79164837199872), clock 43, endpoint 606644591528 + 847288609443 z. -/
def route1621 : Chain :=
  ⟨⟨56680710434578, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56680710434578 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 6006222 (mod 8388608): B = 56681824022290 (mod 79164837199872), clock 43, endpoint 22468759634 + 31381059609 z. -/
def route1622 : Chain :=
  ⟨⟨56681824022290, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56681824022290 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 6006800 (mod 8388608): B = 56687278714642 (mod 79164837199872), clock 43, endpoint 606714890780 + 847288609443 z. -/
def route1623 : Chain :=
  ⟨⟨56687278714642, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56687278714642 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 6006872 (mod 8388608): B = 56687958191890 (mod 79164837199872), clock 43, endpoint 22471191227 + 31381059609 z. -/
def route1624 : Chain :=
  ⟨⟨56687958191890, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56687958191890 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 6007081 (mod 8388608): B = 56689930563346 (mod 79164837199872), clock 43, endpoint 7490657693 + 10460353203 z. -/
def route1625 : Chain :=
  ⟨⟨56689930563346, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56689930563346 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 6007152 (mod 8388608): B = 56690600603410 (mod 79164837199872), clock 43, endpoint 606750444425 + 847288609443 z. -/
def route1626 : Chain :=
  ⟨⟨56690600603410, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56690600603410 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 6007945 (mod 8388608): B = 56698084290322 (mod 79164837199872), clock 43, endpoint 202276847045 + 282429536481 z. -/
def route1627 : Chain :=
  ⟨⟨56698084290322, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56698084290322 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 6008242 (mod 8388608): B = 56700887133970 (mod 79164837199872), clock 43, endpoint 67428948836 + 94143178827 z. -/
def route1628 : Chain :=
  ⟨⟨56700887133970, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56700887133970 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 6008356 (mod 8388608): B = 56701962972946 (mod 79164837199872), clock 43, endpoint 606872054051 + 847288609443 z. -/
def route1629 : Chain :=
  ⟨⟨56701962972946, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56701962972946 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 6008457 (mod 8388608): B = 56702916128530 (mod 79164837199872), clock 43, endpoint 67431361727 + 94143178827 z. -/
def route1630 : Chain :=
  ⟨⟨56702916128530, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56702916128530 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 6008518 (mod 8388608): B = 56703491796754 (mod 79164837199872), clock 43, endpoint 606888416810 + 847288609443 z. -/
def route1631 : Chain :=
  ⟨⟨56703491796754, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56703491796754 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 6008659 (mod 8388608): B = 56704822439698 (mod 79164837199872), clock 43, endpoint 67433628719 + 94143178827 z. -/
def route1632 : Chain :=
  ⟨⟨56704822439698, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56704822439698 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 6008866 (mod 8388608): B = 56706775936786 (mod 79164837199872), clock 43, endpoint 606923566436 + 847288609443 z. -/
def route1633 : Chain :=
  ⟨⟨56706775936786, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56706775936786 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 6009075 (mod 8388608): B = 56708748308242 (mod 79164837199872), clock 43, endpoint 606944676413 + 847288609443 z. -/
def route1634 : Chain :=
  ⟨⟨56708748308242, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56708748308242 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 6009218 (mod 8388608): B = 56710097825554 (mod 79164837199872), clock 43, endpoint 67439902232 + 94143178827 z. -/
def route1635 : Chain :=
  ⟨⟨56710097825554, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56710097825554 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 6009568 (mod 8388608): B = 56713400839954 (mod 79164837199872), clock 43, endpoint 202331490572 + 282429536481 z. -/
def route1636 : Chain :=
  ⟨⟨56713400839954, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56713400839954 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 6009692 (mod 8388608): B = 56714571050770 (mod 79164837199872), clock 43, endpoint 22481740604 + 31381059609 z. -/
def route1637 : Chain :=
  ⟨⟨56714571050770, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56714571050770 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 6009810 (mod 8388608): B = 56715684638482 (mod 79164837199872), clock 43, endpoint 67446546095 + 94143178827 z. -/
def route1638 : Chain :=
  ⟨⟨56715684638482, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56715684638482 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 6010606 (mod 8388608): B = 56723196636946 (mod 79164837199872), clock 43, endpoint 5463893831096 + 7625597484987 z. -/
def route1639 : Chain :=
  ⟨⟨56723196636946, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56723196636946 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 6010694 (mod 8388608): B = 56724027109138 (mod 79164837199872), clock 43, endpoint 202369400993 + 282429536481 z. -/
def route1640 : Chain :=
  ⟨⟨56724027109138, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56724027109138 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 6010959 (mod 8388608): B = 56726527962898 (mod 79164837199872), clock 43, endpoint 67459441025 + 94143178827 z. -/
def route1641 : Chain :=
  ⟨⟨56726527962898, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56726527962898 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 6010992 (mod 8388608): B = 56726839389970 (mod 79164837199872), clock 43, endpoint 67459811375 + 94143178827 z. -/
def route1642 : Chain :=
  ⟨⟨56726839389970, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56726839389970 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 6011068 (mod 8388608): B = 56727556615954 (mod 79164837199872), clock 43, endpoint 1821437936174 + 2541865828329 z. -/
def route1643 : Chain :=
  ⟨⟨56727556615954, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56727556615954 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 6011096 (mod 8388608): B = 56727820857106 (mod 79164837199872), clock 43, endpoint 67460978540 + 94143178827 z. -/
def route1644 : Chain :=
  ⟨⟨56727820857106, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56727820857106 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 6011966 (mod 8388608): B = 56736031207186 (mod 79164837199872), clock 43, endpoint 67470742325 + 94143178827 z. -/
def route1645 : Chain :=
  ⟨⟨56736031207186, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56736031207186 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 6011983 (mod 8388608): B = 56736191639314 (mod 79164837199872), clock 43, endpoint 202412799335 + 282429536481 z. -/
def route1646 : Chain :=
  ⟨⟨56736191639314, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56736191639314 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 6012296 (mod 8388608): B = 56739145477906 (mod 79164837199872), clock 43, endpoint 202423337489 + 282429536481 z. -/
def route1647 : Chain :=
  ⟨⟨56739145477906, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56739145477906 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 6012382 (mod 8388608): B = 56739957075730 (mod 79164837199872), clock 43, endpoint 607278698867 + 847288609443 z. -/
def route1648 : Chain :=
  ⟨⟨56739957075730, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56739957075730 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 6012458 (mod 8388608): B = 56740674301714 (mod 79164837199872), clock 43, endpoint 67476263915 + 94143178827 z. -/
def route1649 : Chain :=
  ⟨⟨56740674301714, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56740674301714 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 6012759 (mod 8388608): B = 56743514894098 (mod 79164837199872), clock 43, endpoint 202438925876 + 282429536481 z. -/
def route1650 : Chain :=
  ⟨⟨56743514894098, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56743514894098 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 6012878 (mod 8388608): B = 56744637918994 (mod 79164837199872), clock 43, endpoint 67480977467 + 94143178827 z. -/
def route1651 : Chain :=
  ⟨⟨56744637918994, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56744637918994 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 6012887 (mod 8388608): B = 56744722853650 (mod 79164837199872), clock 43, endpoint 202443235409 + 282429536481 z. -/
def route1652 : Chain :=
  ⟨⟨56744722853650, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56744722853650 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 6012944 (mod 8388608): B = 56745260773138 (mod 79164837199872), clock 43, endpoint 1822006390475 + 2541865828329 z. -/
def route1653 : Chain :=
  ⟨⟨56745260773138, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56745260773138 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 6013639 (mod 8388608): B = 56751819616018 (mod 79164837199872), clock 43, endpoint 67489517972 + 94143178827 z. -/
def route1654 : Chain :=
  ⟨⟨56751819616018, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56751819616018 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 6013642 (mod 8388608): B = 56751847927570 (mod 79164837199872), clock 43, endpoint 67489551641 + 94143178827 z. -/
def route1655 : Chain :=
  ⟨⟨56751847927570, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56751847927570 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 6014185 (mod 8388608): B = 56756972318482 (mod 79164837199872), clock 43, endpoint 7499516177 + 10460353203 z. -/
def route1656 : Chain :=
  ⟨⟨56756972318482, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56756972318482 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 6014663 (mod 8388608): B = 56761483292434 (mod 79164837199872), clock 43, endpoint 202503030176 + 282429536481 z. -/
def route1657 : Chain :=
  ⟨⟨56761483292434, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56761483292434 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 6015023 (mod 8388608): B = 56764880678674 (mod 79164837199872), clock 43, endpoint 7500561140 + 10460353203 z. -/
def route1658 : Chain :=
  ⟨⟨56764880678674, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56764880678674 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 6015116 (mod 8388608): B = 56765758336786 (mod 79164837199872), clock 43, endpoint 202518281882 + 282429536481 z. -/
def route1659 : Chain :=
  ⟨⟨56765758336786, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56765758336786 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 6015402 (mod 8388608): B = 56768457371410 (mod 79164837199872), clock 43, endpoint 22503101222 + 31381059609 z. -/
def route1660 : Chain :=
  ⟨⟨56768457371410, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56768457371410 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 6015742 (mod 8388608): B = 56771666013970 (mod 79164837199872), clock 43, endpoint 202539358190 + 282429536481 z. -/
def route1661 : Chain :=
  ⟨⟨56771666013970, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56771666013970 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 6015961 (mod 8388608): B = 56773732757266 (mod 79164837199872), clock 43, endpoint 7501730798 + 10460353203 z. -/
def route1662 : Chain :=
  ⟨⟨56773732757266, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56773732757266 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 6016239 (mod 8388608): B = 56776356294418 (mod 79164837199872), clock 43, endpoint 22506232367 + 31381059609 z. -/
def route1663 : Chain :=
  ⟨⟨56776356294418, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56776356294418 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 6016310 (mod 8388608): B = 56777026334482 (mod 79164837199872), clock 43, endpoint 202558481741 + 282429536481 z. -/
def route1664 : Chain :=
  ⟨⟨56777026334482, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56777026334482 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 6016327 (mod 8388608): B = 56777186766610 (mod 79164837199872), clock 43, endpoint 607677162302 + 847288609443 z. -/
def route1665 : Chain :=
  ⟨⟨56777186766610, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56777186766610 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 6016710 (mod 8388608): B = 56780801208082 (mod 79164837199872), clock 43, endpoint 607715847092 + 847288609443 z. -/
def route1666 : Chain :=
  ⟨⟨56780801208082, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56780801208082 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 6016756 (mod 8388608): B = 56781235318546 (mod 79164837199872), clock 43, endpoint 607720493306 + 847288609443 z. -/
def route1667 : Chain :=
  ⟨⟨56781235318546, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56781235318546 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 6017019 (mod 8388608): B = 56783717297938 (mod 79164837199872), clock 43, endpoint 607747057535 + 847288609443 z. -/
def route1668 : Chain :=
  ⟨⟨56783717297938, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56783717297938 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 6017073 (mod 8388608): B = 56784226905874 (mod 79164837199872), clock 43, endpoint 22509352289 + 31381059609 z. -/
def route1669 : Chain :=
  ⟨⟨56784226905874, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56784226905874 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 6017532 (mod 8388608): B = 56788558573330 (mod 79164837199872), clock 43, endpoint 202599624311 + 282429536481 z. -/
def route1670 : Chain :=
  ⟨⟨56788558573330, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56788558573330 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 6017536 (mod 8388608): B = 56788596322066 (mod 79164837199872), clock 43, endpoint 67533252995 + 94143178827 z. -/
def route1671 : Chain :=
  ⟨⟨56788596322066, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56788596322066 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 6017738 (mod 8388608): B = 56790502633234 (mod 79164837199872), clock 43, endpoint 22511839997 + 31381059609 z. -/
def route1672 : Chain :=
  ⟨⟨56790502633234, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56790502633234 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 6017834 (mod 8388608): B = 56791408602898 (mod 79164837199872), clock 43, endpoint 202609792118 + 282429536481 z. -/
def route1673 : Chain :=
  ⟨⟨56791408602898, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56791408602898 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 6017970 (mod 8388608): B = 56792692059922 (mod 79164837199872), clock 43, endpoint 202614370994 + 282429536481 z. -/
def route1674 : Chain :=
  ⟨⟨56792692059922, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56792692059922 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 6018329 (mod 8388608): B = 56796080008978 (mod 79164837199872), clock 43, endpoint 7504683626 + 10460353203 z. -/
def route1675 : Chain :=
  ⟨⟨56796080008978, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56796080008978 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 6018334 (mod 8388608): B = 56796127194898 (mod 79164837199872), clock 43, endpoint 5470918908122 + 7625597484987 z. -/
def route1676 : Chain :=
  ⟨⟨56796127194898, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56796127194898 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 6018441 (mod 8388608): B = 56797136973586 (mod 79164837199872), clock 43, endpoint 67543409576 + 94143178827 z. -/
def route1677 : Chain :=
  ⟨⟨56797136973586, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56797136973586 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 6018919 (mod 8388608): B = 56801647947538 (mod 79164837199872), clock 43, endpoint 22516258016 + 31381059609 z. -/
def route1678 : Chain :=
  ⟨⟨56801647947538, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56801647947538 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 6019303 (mod 8388608): B = 56805271826194 (mod 79164837199872), clock 43, endpoint 7505898176 + 10460353203 z. -/
def route1679 : Chain :=
  ⟨⟨56805271826194, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56805271826194 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 6019823 (mod 8388608): B = 56810179161874 (mod 79164837199872), clock 43, endpoint 22519639802 + 31381059609 z. -/
def route1680 : Chain :=
  ⟨⟨56810179161874, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56810179161874 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 6020143 (mod 8388608): B = 56813199060754 (mod 79164837199872), clock 43, endpoint 7506945632 + 10460353203 z. -/
def route1681 : Chain :=
  ⟨⟨56813199060754, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56813199060754 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 6020601 (mod 8388608): B = 56817521291026 (mod 79164837199872), clock 43, endpoint 7507516745 + 10460353203 z. -/
def route1682 : Chain :=
  ⟨⟨56817521291026, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56817521291026 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 6021462 (mod 8388608): B = 56825646706450 (mod 79164837199872), clock 43, endpoint 202731940433 + 282429536481 z. -/
def route1683 : Chain :=
  ⟨⟨56825646706450, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56825646706450 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 6021663 (mod 8388608): B = 56827543580434 (mod 79164837199872), clock 43, endpoint 202738707749 + 282429536481 z. -/
def route1684 : Chain :=
  ⟨⟨56827543580434, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56827543580434 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 6022045 (mod 8388608): B = 56831148584722 (mod 79164837199872), clock 43, endpoint 202751569010 + 282429536481 z. -/
def route1685 : Chain :=
  ⟨⟨56831148584722, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56831148584722 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 6022217 (mod 8388608): B = 56832771780370 (mod 79164837199872), clock 43, endpoint 1824816239489 + 2541865828329 z. -/
def route1686 : Chain :=
  ⟨⟨56832771780370, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56832771780370 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 6022446 (mod 8388608): B = 56834932895506 (mod 79164837199872), clock 43, endpoint 67588356656 + 94143178827 z. -/
def route1687 : Chain :=
  ⟨⟨56834932895506, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56834932895506 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 6022994 (mod 8388608): B = 56840104472338 (mod 79164837199872), clock 43, endpoint 202783520153 + 282429536481 z. -/
def route1688 : Chain :=
  ⟨⟨56840104472338, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56840104472338 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 6023000 (mod 8388608): B = 56840161095442 (mod 79164837199872), clock 43, endpoint 608351166488 + 847288609443 z. -/
def route1689 : Chain :=
  ⟨⟨56840161095442, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56840161095442 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 6023458 (mod 8388608): B = 56844483325714 (mod 79164837199872), clock 43, endpoint 67599714071 + 94143178827 z. -/
def route1690 : Chain :=
  ⟨⟨56844483325714, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56844483325714 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 6024127 (mod 8388608): B = 56850796801810 (mod 79164837199872), clock 43, endpoint 67607222084 + 94143178827 z. -/
def route1691 : Chain :=
  ⟨⟨56850796801810, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56850796801810 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 6024584 (mod 8388608): B = 56855109594898 (mod 79164837199872), clock 43, endpoint 202837052630 + 282429536481 z. -/
def route1692 : Chain :=
  ⟨⟨56855109594898, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56855109594898 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 6024595 (mod 8388608): B = 56855213403922 (mod 79164837199872), clock 43, endpoint 202837422980 + 282429536481 z. -/
def route1693 : Chain :=
  ⟨⟨56855213403922, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56855213403922 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 6024914 (mod 8388608): B = 56858223865618 (mod 79164837199872), clock 43, endpoint 608544489431 + 847288609443 z. -/
def route1694 : Chain :=
  ⟨⟨56858223865618, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56858223865618 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 6024941 (mod 8388608): B = 56858478669586 (mod 79164837199872), clock 43, endpoint 22538785799 + 31381059609 z. -/
def route1695 : Chain :=
  ⟨⟨56858478669586, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56858478669586 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 6025334 (mod 8388608): B = 56862187482898 (mod 79164837199872), clock 43, endpoint 67620767933 + 94143178827 z. -/
def route1696 : Chain :=
  ⟨⟨56862187482898, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56862187482898 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 6025628 (mod 8388608): B = 56864962014994 (mod 79164837199872), clock 43, endpoint 202872202256 + 282429536481 z. -/
def route1697 : Chain :=
  ⟨⟨56864962014994, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56864962014994 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 6025711 (mod 8388608): B = 56865745301266 (mod 79164837199872), clock 43, endpoint 22541666303 + 31381059609 z. -/
def route1698 : Chain :=
  ⟨⟨56865745301266, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56865745301266 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 6025790 (mod 8388608): B = 56866490838802 (mod 79164837199872), clock 43, endpoint 202877656508 + 282429536481 z. -/
def route1699 : Chain :=
  ⟨⟨56866490838802, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56866490838802 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 6026313 (mod 8388608): B = 56871426486034 (mod 79164837199872), clock 43, endpoint 67631754998 + 94143178827 z. -/
def route1700 : Chain :=
  ⟨⟨56871426486034, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56871426486034 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 6026953 (mod 8388608): B = 56877466283794 (mod 79164837199872), clock 43, endpoint 202916812655 + 282429536481 z. -/
def route1701 : Chain :=
  ⟨⟨56877466283794, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56877466283794 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 6027113 (mod 8388608): B = 56878976233234 (mod 79164837199872), clock 43, endpoint 7515637022 + 10460353203 z. -/
def route1702 : Chain :=
  ⟨⟨56878976233234, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56878976233234 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 6027311 (mod 8388608): B = 56880844795666 (mod 79164837199872), clock 43, endpoint 2505294641 + 3486784401 z. -/
def route1703 : Chain :=
  ⟨⟨56880844795666, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56880844795666 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 6027316 (mod 8388608): B = 56880891981586 (mod 79164837199872), clock 43, endpoint 608787102656 + 847288609443 z. -/
def route1704 : Chain :=
  ⟨⟨56880891981586, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56880891981586 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 6027599 (mod 8388608): B = 56883562704658 (mod 79164837199872), clock 43, endpoint 67646187443 + 94143178827 z. -/
def route1705 : Chain :=
  ⟨⟨56883562704658, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56883562704658 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 6027725 (mod 8388608): B = 56884751789842 (mod 79164837199872), clock 43, endpoint 7516400168 + 10460353203 z. -/
def route1706 : Chain :=
  ⟨⟨56884751789842, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56884751789842 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 6027798 (mod 8388608): B = 56885440704274 (mod 79164837199872), clock 43, endpoint 202945262303 + 282429536481 z. -/
def route1707 : Chain :=
  ⟨⟨56885440704274, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56885440704274 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 6027937 (mod 8388608): B = 56886752472850 (mod 79164837199872), clock 43, endpoint 202949942186 + 282429536481 z. -/
def route1708 : Chain :=
  ⟨⟨56886752472850, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56886752472850 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 6028049 (mod 8388608): B = 56887809437458 (mod 79164837199872), clock 43, endpoint 67651237676 + 94143178827 z. -/
def route1709 : Chain :=
  ⟨⟨56887809437458, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56887809437458 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 6028317 (mod 8388608): B = 56890338602770 (mod 79164837199872), clock 43, endpoint 7517138375 + 10460353203 z. -/
def route1710 : Chain :=
  ⟨⟨56890338602770, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56890338602770 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 6028335 (mod 8388608): B = 56890508472082 (mod 79164837199872), clock 43, endpoint 7517160821 + 10460353203 z. -/
def route1711 : Chain :=
  ⟨⟨56890508472082, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56890508472082 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 6028414 (mod 8388608): B = 56891254009618 (mod 79164837199872), clock 43, endpoint 202966001930 + 282429536481 z. -/
def route1712 : Chain :=
  ⟨⟨56891254009618, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56891254009618 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 6028783 (mod 8388608): B = 56894736330514 (mod 79164837199872), clock 43, endpoint 67659475169 + 94143178827 z. -/
def route1713 : Chain :=
  ⟨⟨56894736330514, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56894736330514 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 6028850 (mod 8388608): B = 56895368621842 (mod 79164837199872), clock 43, endpoint 67660227092 + 94143178827 z. -/
def route1714 : Chain :=
  ⟨⟨56895368621842, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56895368621842 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 6029257 (mod 8388608): B = 56899209555730 (mod 79164837199872), clock 43, endpoint 22554931583 + 31381059609 z. -/
def route1715 : Chain :=
  ⟨⟨56899209555730, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56899209555730 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 6029590 (mod 8388608): B = 56902352138002 (mod 79164837199872), clock 43, endpoint 609016787282 + 847288609443 z. -/
def route1716 : Chain :=
  ⟨⟨56902352138002, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56902352138002 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 6029755 (mod 8388608): B = 56903909273362 (mod 79164837199872), clock 43, endpoint 67670383673 + 94143178827 z. -/
def route1717 : Chain :=
  ⟨⟨56903909273362, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56903909273362 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 6029910 (mod 8388608): B = 56905372036882 (mod 79164837199872), clock 43, endpoint 203016369593 + 282429536481 z. -/
def route1718 : Chain :=
  ⟨⟨56905372036882, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56905372036882 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 6030050 (mod 8388608): B = 56906693242642 (mod 79164837199872), clock 43, endpoint 203021083145 + 282429536481 z. -/
def route1719 : Chain :=
  ⟨⟨56906693242642, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56906693242642 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 6030642 (mod 8388608): B = 56912280055570 (mod 79164837199872), clock 43, endpoint 203041014734 + 282429536481 z. -/
def route1720 : Chain :=
  ⟨⟨56912280055570, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56912280055570 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 6030652 (mod 8388608): B = 56912374427410 (mod 79164837199872), clock 43, endpoint 203041351415 + 282429536481 z. -/
def route1721 : Chain :=
  ⟨⟨56912374427410, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56912374427410 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 6031024 (mod 8388608): B = 56915885059858 (mod 79164837199872), clock 43, endpoint 203053875995 + 282429536481 z. -/
def route1722 : Chain :=
  ⟨⟨56915885059858, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56915885059858 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 6031592 (mod 8388608): B = 56921245380370 (mod 79164837199872), clock 43, endpoint 203072999546 + 282429536481 z. -/
def route1723 : Chain :=
  ⟨⟨56921245380370, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56921245380370 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 6032323 (mod 8388608): B = 56928143961874 (mod 79164837199872), clock 43, endpoint 203097611018 + 282429536481 z. -/
def route1724 : Chain :=
  ⟨⟨56928143961874, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56928143961874 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 6032558 (mod 8388608): B = 56930361700114 (mod 79164837199872), clock 43, endpoint 203105523053 + 282429536481 z. -/
def route1725 : Chain :=
  ⟨⟨56930361700114, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56930361700114 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 6033426 (mod 8388608): B = 56938553175826 (mod 79164837199872), clock 43, endpoint 203134747070 + 282429536481 z. -/
def route1726 : Chain :=
  ⟨⟨56938553175826, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56938553175826 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 6033678 (mod 8388608): B = 56940931346194 (mod 79164837199872), clock 43, endpoint 22571470163 + 31381059609 z. -/
def route1727 : Chain :=
  ⟨⟨56940931346194, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56940931346194 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 6033774 (mod 8388608): B = 56941837315858 (mod 79164837199872), clock 43, endpoint 203146463612 + 282429536481 z. -/
def route1728 : Chain :=
  ⟨⟨56941837315858, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56941837315858 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 6033990 (mod 8388608): B = 56943875747602 (mod 79164837199872), clock 43, endpoint 22572637328 + 31381059609 z. -/
def route1729 : Chain :=
  ⟨⟨56943875747602, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56943875747602 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 6034052 (mod 8388608): B = 56944460853010 (mod 79164837199872), clock 43, endpoint 203155823378 + 282429536481 z. -/
def route1730 : Chain :=
  ⟨⟨56944460853010, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56944460853010 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 6034331 (mod 8388608): B = 56947093827346 (mod 79164837199872), clock 43, endpoint 203165216813 + 282429536481 z. -/
def route1731 : Chain :=
  ⟨⟨56947093827346, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56947093827346 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 6034551 (mod 8388608): B = 56949170007826 (mod 79164837199872), clock 43, endpoint 203172623822 + 282429536481 z. -/
def route1732 : Chain :=
  ⟨⟨56949170007826, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56949170007826 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 6034706 (mod 8388608): B = 56950632771346 (mod 79164837199872), clock 43, endpoint 67725947468 + 94143178827 z. -/
def route1733 : Chain :=
  ⟨⟨56950632771346, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56950632771346 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 6034803 (mod 8388608): B = 56951548178194 (mod 79164837199872), clock 43, endpoint 67727036072 + 94143178827 z. -/
def route1734 : Chain :=
  ⟨⟨56951548178194, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56951548178194 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 6034827 (mod 8388608): B = 56951774670610 (mod 79164837199872), clock 43, endpoint 22575768473 + 31381059609 z. -/
def route1735 : Chain :=
  ⟨⟨56951774670610, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56951774670610 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 6035177 (mod 8388608): B = 56955077685010 (mod 79164837199872), clock 43, endpoint 22577077793 + 31381059609 z. -/
def route1736 : Chain :=
  ⟨⟨56955077685010, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56955077685010 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 6035184 (mod 8388608): B = 56955143745298 (mod 79164837199872), clock 43, endpoint 609581807426 + 847288609443 z. -/
def route1737 : Chain :=
  ⟨⟨56955143745298, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56955143745298 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 6035439 (mod 8388608): B = 56957550227218 (mod 79164837199872), clock 43, endpoint 7526019305 + 10460353203 z. -/
def route1738 : Chain :=
  ⟨⟨56957550227218, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56957550227218 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 6035454 (mod 8388608): B = 56957691784978 (mod 79164837199872), clock 43, endpoint 22578114026 + 31381059609 z. -/
def route1739 : Chain :=
  ⟨⟨56957691784978, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56957691784978 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 6035467 (mod 8388608): B = 56957814468370 (mod 79164837199872), clock 43, endpoint 67734487973 + 94143178827 z. -/
def route1740 : Chain :=
  ⟨⟨56957814468370, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56957814468370 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 6035535 (mod 8388608): B = 56958456196882 (mod 79164837199872), clock 43, endpoint 67735251119 + 94143178827 z. -/
def route1741 : Chain :=
  ⟨⟨56958456196882, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56958456196882 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 6035737 (mod 8388608): B = 56960362508050 (mod 79164837199872), clock 43, endpoint 22579172705 + 31381059609 z. -/
def route1742 : Chain :=
  ⟨⟨56960362508050, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56960362508050 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 6035766 (mod 8388608): B = 56960636186386 (mod 79164837199872), clock 43, endpoint 22579281191 + 31381059609 z. -/
def route1743 : Chain :=
  ⟨⟨56960636186386, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56960636186386 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 6036046 (mod 8388608): B = 56963278597906 (mod 79164837199872), clock 43, endpoint 22580328647 + 31381059609 z. -/
def route1744 : Chain :=
  ⟨⟨56963278597906, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56963278597906 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 6036218 (mod 8388608): B = 56964901793554 (mod 79164837199872), clock 43, endpoint 22580972084 + 31381059609 z. -/
def route1745 : Chain :=
  ⟨⟨56964901793554, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56964901793554 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 6036222 (mod 8388608): B = 56964939542290 (mod 79164837199872), clock 43, endpoint 203228883425 + 282429536481 z. -/
def route1746 : Chain :=
  ⟨⟨56964939542290, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56964939542290 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 6036329 (mod 8388608): B = 56965949320978 (mod 79164837199872), clock 43, endpoint 22581387326 + 31381059609 z. -/
def route1747 : Chain :=
  ⟨⟨56965949320978, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56965949320978 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 6036855 (mod 8388608): B = 56970913279762 (mod 79164837199872), clock 43, endpoint 609750586235 + 847288609443 z. -/
def route1748 : Chain :=
  ⟨⟨56970913279762, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56970913279762 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 6036893 (mod 8388608): B = 56971271892754 (mod 79164837199872), clock 43, endpoint 67750491602 + 94143178827 z. -/
def route1749 : Chain :=
  ⟨⟨56971271892754, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56971271892754 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 6037159 (mod 8388608): B = 56973782183698 (mod 79164837199872), clock 43, endpoint 7528164095 + 10460353203 z. -/
def route1750 : Chain :=
  ⟨⟨56973782183698, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56973782183698 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 6037518 (mod 8388608): B = 56977170132754 (mod 79164837199872), clock 43, endpoint 67757505815 + 94143178827 z. -/
def route1751 : Chain :=
  ⟨⟨56977170132754, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56977170132754 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 6038144 (mod 8388608): B = 56983077809938 (mod 79164837199872), clock 43, endpoint 609880781261 + 847288609443 z. -/
def route1752 : Chain :=
  ⟨⟨56983077809938, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56983077809938 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 6038214 (mod 8388608): B = 56983738412818 (mod 79164837199872), clock 43, endpoint 67765316843 + 94143178827 z. -/
def route1753 : Chain :=
  ⟨⟨56983738412818, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56983738412818 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 6038276 (mod 8388608): B = 56984323518226 (mod 79164837199872), clock 43, endpoint 203298037958 + 282429536481 z. -/
def route1754 : Chain :=
  ⟨⟨56984323518226, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56984323518226 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 6038545 (mod 8388608): B = 56986862120722 (mod 79164837199872), clock 43, endpoint 203307094712 + 282429536481 z. -/
def route1755 : Chain :=
  ⟨⟨56986862120722, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56986862120722 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 6038804 (mod 8388608): B = 56989306351378 (mod 79164837199872), clock 43, endpoint 1829842333019 + 2541865828329 z. -/
def route1756 : Chain :=
  ⟨⟨56989306351378, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56989306351378 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 6039086 (mod 8388608): B = 56991967637266 (mod 79164837199872), clock 43, endpoint 67775103074 + 94143178827 z. -/
def route1757 : Chain :=
  ⟨⟨56991967637266, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56991967637266 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 6039134 (mod 8388608): B = 56992420622098 (mod 79164837199872), clock 43, endpoint 1829942327648 + 2541865828329 z. -/
def route1758 : Chain :=
  ⟨⟨56992420622098, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56992420622098 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 6039216 (mod 8388608): B = 56993194471186 (mod 79164837199872), clock 43, endpoint 203329686089 + 282429536481 z. -/
def route1759 : Chain :=
  ⟨⟨56993194471186, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56993194471186 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 6039224 (mod 8388608): B = 56993269968658 (mod 79164837199872), clock 43, endpoint 67776651812 + 94143178827 z. -/
def route1760 : Chain :=
  ⟨⟨56993269968658, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56993269968658 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 6039344 (mod 8388608): B = 56994402430738 (mod 79164837199872), clock 43, endpoint 203333995622 + 282429536481 z. -/
def route1761 : Chain :=
  ⟨⟨56994402430738, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56994402430738 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 6039955 (mod 8388608): B = 57000168550162 (mod 79164837199872), clock 43, endpoint 67784855636 + 94143178827 z. -/
def route1762 : Chain :=
  ⟨⟨57000168550162, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57000168550162 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 6040214 (mod 8388608): B = 57002612780818 (mod 79164837199872), clock 43, endpoint 203363286977 + 282429536481 z. -/
def route1763 : Chain :=
  ⟨⟨57002612780818, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57002612780818 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 6040269 (mod 8388608): B = 57003131825938 (mod 79164837199872), clock 43, endpoint 67788379577 + 94143178827 z. -/
def route1764 : Chain :=
  ⟨⟨57003131825938, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57003131825938 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 6040338 (mod 8388608): B = 57003782991634 (mod 79164837199872), clock 43, endpoint 67789153946 + 94143178827 z. -/
def route1765 : Chain :=
  ⟨⟨57003782991634, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57003782991634 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 6040563 (mod 8388608): B = 57005906358034 (mod 79164837199872), clock 43, endpoint 203375037188 + 282429536481 z. -/
def route1766 : Chain :=
  ⟨⟨57005906358034, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57005906358034 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 6040941 (mod 8388608): B = 57009473613586 (mod 79164837199872), clock 43, endpoint 67795921262 + 94143178827 z. -/
def route1767 : Chain :=
  ⟨⟨57009473613586, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57009473613586 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 6040989 (mod 8388608): B = 57009926598418 (mod 79164837199872), clock 43, endpoint 22598819984 + 31381059609 z. -/
def route1768 : Chain :=
  ⟨⟨57009926598418, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57009926598418 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 6041312 (mod 8388608): B = 57012974808850 (mod 79164837199872), clock 43, endpoint 67800084896 + 94143178827 z. -/
def route1769 : Chain :=
  ⟨⟨57012974808850, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57012974808850 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 6041341 (mod 8388608): B = 57013248487186 (mod 79164837199872), clock 43, endpoint 7533378929 + 10460353203 z. -/
def route1770 : Chain :=
  ⟨⟨57013248487186, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57013248487186 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 6041417 (mod 8388608): B = 57013965713170 (mod 79164837199872), clock 43, endpoint 67801263284 + 94143178827 z. -/
def route1771 : Chain :=
  ⟨⟨57013965713170, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57013965713170 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 6041966 (mod 8388608): B = 57019146727186 (mod 79164837199872), clock 43, endpoint 203422273706 + 282429536481 z. -/
def route1772 : Chain :=
  ⟨⟨57019146727186, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57019146727186 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 6042238 (mod 8388608): B = 57021713641234 (mod 79164837199872), clock 43, endpoint 610294294388 + 847288609443 z. -/
def route1773 : Chain :=
  ⟨⟨57021713641234, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57021713641234 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 6042327 (mod 8388608): B = 57022553550610 (mod 79164837199872), clock 43, endpoint 610303283804 + 847288609443 z. -/
def route1774 : Chain :=
  ⟨⟨57022553550610, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57022553550610 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 6042450 (mod 8388608): B = 57023714324242 (mod 79164837199872), clock 43, endpoint 22604285459 + 31381059609 z. -/
def route1775 : Chain :=
  ⟨⟨57023714324242, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57023714324242 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 6042465 (mod 8388608): B = 57023855882002 (mod 79164837199872), clock 43, endpoint 203439074150 + 282429536481 z. -/
def route1776 : Chain :=
  ⟨⟨57023855882002, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57023855882002 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 6042523 (mod 8388608): B = 57024403238674 (mod 79164837199872), clock 43, endpoint 203441026907 + 282429536481 z. -/
def route1777 : Chain :=
  ⟨⟨57024403238674, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57024403238674 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 6042593 (mod 8388608): B = 57025063841554 (mod 79164837199872), clock 43, endpoint 203443383683 + 282429536481 z. -/
def route1778 : Chain :=
  ⟨⟨57025063841554, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57025063841554 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 6043230 (mod 8388608): B = 57031075327762 (mod 79164837199872), clock 43, endpoint 1831183473071 + 2541865828329 z. -/
def route1779 : Chain :=
  ⟨⟨57031075327762, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57031075327762 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 6043487 (mod 8388608): B = 57033500684050 (mod 79164837199872), clock 43, endpoint 203473483076 + 282429536481 z. -/
def route1780 : Chain :=
  ⟨⟨57033500684050, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57033500684050 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 6043634 (mod 8388608): B = 57034887950098 (mod 79164837199872), clock 43, endpoint 22608714701 + 31381059609 z. -/
def route1781 : Chain :=
  ⟨⟨57034887950098, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57034887950098 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 6043956 (mod 8388608): B = 57037926723346 (mod 79164837199872), clock 43, endpoint 610467820418 + 847288609443 z. -/
def route1782 : Chain :=
  ⟨⟨57037926723346, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57037926723346 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 6044263 (mod 8388608): B = 57040823938834 (mod 79164837199872), clock 43, endpoint 7537022579 + 10460353203 z. -/
def route1783 : Chain :=
  ⟨⟨57040823938834, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57040823938834 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 6044322 (mod 8388608): B = 57041380732690 (mod 79164837199872), clock 43, endpoint 1831514364389 + 2541865828329 z. -/
def route1784 : Chain :=
  ⟨⟨57041380732690, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57041380732690 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 6044496 (mod 8388608): B = 57043022802706 (mod 79164837199872), clock 43, endpoint 203507454314 + 282429536481 z. -/
def route1785 : Chain :=
  ⟨⟨57043022802706, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57043022802706 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 6044534 (mod 8388608): B = 57043381415698 (mod 79164837199872), clock 43, endpoint 203508733706 + 282429536481 z. -/
def route1786 : Chain :=
  ⟨⟨57043381415698, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57043381415698 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 6044689 (mod 8388608): B = 57044844179218 (mod 79164837199872), clock 43, endpoint 67837984094 + 94143178827 z. -/
def route1787 : Chain :=
  ⟨⟨57044844179218, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57044844179218 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 6044988 (mod 8388608): B = 57047665897234 (mod 79164837199872), clock 43, endpoint 610572057239 + 847288609443 z. -/
def route1788 : Chain :=
  ⟨⟨57047665897234, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57047665897234 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 6045281 (mod 8388608): B = 57050430992146 (mod 79164837199872), clock 43, endpoint 67844627957 + 94143178827 z. -/
def route1789 : Chain :=
  ⟨⟨57050430992146, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57050430992146 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 6045942 (mod 8388608): B = 57056668970770 (mod 79164837199872), clock 43, endpoint 67852046189 + 94143178827 z. -/
def route1790 : Chain :=
  ⟨⟨57056668970770, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57056668970770 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 6046340 (mod 8388608): B = 57060424970002 (mod 79164837199872), clock 43, endpoint 1832125846673 + 2541865828329 z. -/
def route1791 : Chain :=
  ⟨⟨57060424970002, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57060424970002 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 6046559 (mod 8388608): B = 57062491713298 (mod 79164837199872), clock 43, endpoint 22619656874 + 31381059609 z. -/
def route1792 : Chain :=
  ⟨⟨57062491713298, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57062491713298 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 6046941 (mod 8388608): B = 57066096717586 (mod 79164837199872), clock 43, endpoint 22621085903 + 31381059609 z. -/
def route1793 : Chain :=
  ⟨⟨57066096717586, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57066096717586 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 6047022 (mod 8388608): B = 57066861129490 (mod 79164837199872), clock 43, endpoint 67864166750 + 94143178827 z. -/
def route1794 : Chain :=
  ⟨⟨57066861129490, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57066861129490 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 6047131 (mod 8388608): B = 57067889782546 (mod 79164837199872), clock 43, endpoint 610788510254 + 847288609443 z. -/
def route1795 : Chain :=
  ⟨⟨57067889782546, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57067889782546 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 6047339 (mod 8388608): B = 57069852716818 (mod 79164837199872), clock 43, endpoint 67867724360 + 94143178827 z. -/
def route1796 : Chain :=
  ⟨⟨57069852716818, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57069852716818 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 6047533 (mod 8388608): B = 57071683530514 (mod 79164837199872), clock 43, endpoint 22623300524 + 31381059609 z. -/
def route1797 : Chain :=
  ⟨⟨57071683530514, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57071683530514 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 6048303 (mod 8388608): B = 57078950162194 (mod 79164837199872), clock 43, endpoint 22626181028 + 31381059609 z. -/
def route1798 : Chain :=
  ⟨⟨57078950162194, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57078950162194 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 6048335 (mod 8388608): B = 57079252152082 (mod 79164837199872), clock 43, endpoint 22626300737 + 31381059609 z. -/
def route1799 : Chain :=
  ⟨⟨57079252152082, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57079252152082 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 6048999 (mod 8388608): B = 57085518442258 (mod 79164837199872), clock 43, endpoint 203659062329 + 282429536481 z. -/
def route1800 : Chain :=
  ⟨⟨57085518442258, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57085518442258 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 6049676 (mod 8388608): B = 57091907415826 (mod 79164837199872), clock 43, endpoint 611045567147 + 847288609443 z. -/
def route1801 : Chain :=
  ⟨⟨57091907415826, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57091907415826 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 6050178 (mod 8388608): B = 57096644882194 (mod 79164837199872), clock 43, endpoint 22633195241 + 31381059609 z. -/
def route1802 : Chain :=
  ⟨⟨57096644882194, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57096644882194 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 6050493 (mod 8388608): B = 57099617595154 (mod 79164837199872), clock 43, endpoint 22634373629 + 31381059609 z. -/
def route1803 : Chain :=
  ⟨⟨57099617595154, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57099617595154 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 6050589 (mod 8388608): B = 57100523564818 (mod 79164837199872), clock 43, endpoint 203712594806 + 282429536481 z. -/
def route1804 : Chain :=
  ⟨⟨57100523564818, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57100523564818 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 6050770 (mod 8388608): B = 57102231695122 (mod 79164837199872), clock 43, endpoint 22635409862 + 31381059609 z. -/
def route1805 : Chain :=
  ⟨⟨57102231695122, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57102231695122 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 6050964 (mod 8388608): B = 57104062508818 (mod 79164837199872), clock 43, endpoint 611175661166 + 847288609443 z. -/
def route1806 : Chain :=
  ⟨⟨57104062508818, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57104062508818 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 6051076 (mod 8388608): B = 57105119473426 (mod 79164837199872), clock 43, endpoint 203728991231 + 282429536481 z. -/
def route1807 : Chain :=
  ⟨⟨57105119473426, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57105119473426 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 6051808 (mod 8388608): B = 57112027492114 (mod 79164837199872), clock 43, endpoint 203753636372 + 282429536481 z. -/
def route1808 : Chain :=
  ⟨⟨57112027492114, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57112027492114 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 6051980 (mod 8388608): B = 57113650687762 (mod 79164837199872), clock 43, endpoint 1833834845747 + 2541865828329 z. -/
def route1809 : Chain :=
  ⟨⟨57113650687762, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57113650687762 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 6052452 (mod 8388608): B = 57118105038610 (mod 79164837199872), clock 43, endpoint 67925106236 + 94143178827 z. -/
def route1810 : Chain :=
  ⟨⟨57118105038610, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57118105038610 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 6052559 (mod 8388608): B = 57119114817298 (mod 79164837199872), clock 43, endpoint 67926307070 + 94143178827 z. -/
def route1811 : Chain :=
  ⟨⟨57119114817298, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57119114817298 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 6052670 (mod 8388608): B = 57120162344722 (mod 79164837199872), clock 43, endpoint 611347975139 + 847288609443 z. -/
def route1812 : Chain :=
  ⟨⟨57120162344722, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57120162344722 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 6052862 (mod 8388608): B = 57121974284050 (mod 79164837199872), clock 43, endpoint 203789122679 + 282429536481 z. -/
def route1813 : Chain :=
  ⟨⟨57121974284050, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57121974284050 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 6052909 (mod 8388608): B = 57122417831698 (mod 79164837199872), clock 43, endpoint 203790705086 + 282429536481 z. -/
def route1814 : Chain :=
  ⟨⟨57122417831698, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57122417831698 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 6053138 (mod 8388608): B = 57124578946834 (mod 79164837199872), clock 43, endpoint 22644268346 + 31381059609 z. -/
def route1815 : Chain :=
  ⟨⟨57124578946834, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57124578946834 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 6053730 (mod 8388608): B = 57130165759762 (mod 79164837199872), clock 43, endpoint 22646482967 + 31381059609 z. -/
def route1816 : Chain :=
  ⟨⟨57130165759762, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57130165759762 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 6054123 (mod 8388608): B = 57133874573074 (mod 79164837199872), clock 43, endpoint 67943859437 + 94143178827 z. -/
def route1817 : Chain :=
  ⟨⟨57133874573074, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57133874573074 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 6054265 (mod 8388608): B = 57135214653202 (mod 79164837199872), clock 43, endpoint 67945453067 + 94143178827 z. -/
def route1818 : Chain :=
  ⟨⟨57135214653202, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57135214653202 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 6054302 (mod 8388608): B = 57135563829010 (mod 79164837199872), clock 43, endpoint 611512814765 + 847288609443 z. -/
def route1819 : Chain :=
  ⟨⟨57135563829010, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57135563829010 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 6054672 (mod 8388608): B = 57139055587090 (mod 79164837199872), clock 43, endpoint 203850062165 + 282429536481 z. -/
def route1820 : Chain :=
  ⟨⟨57139055587090, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57139055587090 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 6054717 (mod 8388608): B = 57139480260370 (mod 79164837199872), clock 43, endpoint 67950525746 + 94143178827 z. -/
def route1821 : Chain :=
  ⟨⟨57139480260370, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57139480260370 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 6055457 (mod 8388608): B = 57146463776530 (mod 79164837199872), clock 43, endpoint 1834888425488 + 2541865828329 z. -/
def route1822 : Chain :=
  ⟨⟨57146463776530, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57146463776530 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 6055497 (mod 8388608): B = 57146841263890 (mod 79164837199872), clock 43, endpoint 203877838451 + 282429536481 z. -/
def route1823 : Chain :=
  ⟨⟨57146841263890, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57146841263890 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 6055888 (mod 8388608): B = 57150531202834 (mod 79164837199872), clock 43, endpoint 611673008177 + 847288609443 z. -/
def route1824 : Chain :=
  ⟨⟨57150531202834, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57150531202834 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 6056177 (mod 8388608): B = 57153258549010 (mod 79164837199872), clock 43, endpoint 67966910948 + 94143178827 z. -/
def route1825 : Chain :=
  ⟨⟨57153258549010, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57153258549010 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 6056404 (mod 8388608): B = 57155400789778 (mod 79164837199872), clock 43, endpoint 1835175379763 + 2541865828329 z. -/
def route1826 : Chain :=
  ⟨⟨57155400789778, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57155400789778 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 6056967 (mod 8388608): B = 57160713924370 (mod 79164837199872), clock 43, endpoint 22658592305 + 31381059609 z. -/
def route1827 : Chain :=
  ⟨⟨57160713924370, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57160713924370 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 6056973 (mod 8388608): B = 57160770547474 (mod 79164837199872), clock 43, endpoint 22658614751 + 31381059609 z. -/
def route1828 : Chain :=
  ⟨⟨57160770547474, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57160770547474 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 6058108 (mod 8388608): B = 57171481751314 (mod 79164837199872), clock 43, endpoint 611897238551 + 847288609443 z. -/
def route1829 : Chain :=
  ⟨⟨57171481751314, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57171481751314 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 6058544 (mod 8388608): B = 57175596363538 (mod 79164837199872), clock 43, endpoint 67993475177 + 94143178827 z. -/
def route1830 : Chain :=
  ⟨⟨57175596363538, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57175596363538 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 6059064 (mod 8388608): B = 57180503699218 (mod 79164837199872), clock 43, endpoint 611993799020 + 847288609443 z. -/
def route1831 : Chain :=
  ⟨⟨57180503699218, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57180503699218 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 6059431 (mod 8388608): B = 57183967145746 (mod 79164837199872), clock 43, endpoint 204010289246 + 282429536481 z. -/
def route1832 : Chain :=
  ⟨⟨57183967145746, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57183967145746 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 6059520 (mod 8388608): B = 57184807055122 (mod 79164837199872), clock 43, endpoint 612039857150 + 847288609443 z. -/
def route1833 : Chain :=
  ⟨⟨57184807055122, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57184807055122 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 6060087 (mod 8388608): B = 57190157938450 (mod 79164837199872), clock 43, endpoint 68010791867 + 94143178827 z. -/
def route1834 : Chain :=
  ⟨⟨57190157938450, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57190157938450 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 6060322 (mod 8388608): B = 57192375676690 (mod 79164837199872), clock 43, endpoint 68013429212 + 94143178827 z. -/
def route1835 : Chain :=
  ⟨⟨57192375676690, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57192375676690 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 6060458 (mod 8388608): B = 57193659133714 (mod 79164837199872), clock 43, endpoint 22671651836 + 31381059609 z. -/
def route1836 : Chain :=
  ⟨⟨57193659133714, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57193659133714 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 6060599 (mod 8388608): B = 57194989776658 (mod 79164837199872), clock 43, endpoint 68016537911 + 94143178827 z. -/
def route1837 : Chain :=
  ⟨⟨57194989776658, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57194989776658 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 6060652 (mod 8388608): B = 57195489947410 (mod 79164837199872), clock 43, endpoint 204051398147 + 282429536481 z. -/
def route1838 : Chain :=
  ⟨⟨57195489947410, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57195489947410 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 6061008 (mod 8388608): B = 57198849584914 (mod 79164837199872), clock 43, endpoint 204063384035 + 282429536481 z. -/
def route1839 : Chain :=
  ⟨⟨57198849584914, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57198849584914 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 6061050 (mod 8388608): B = 57199245946642 (mod 79164837199872), clock 43, endpoint 22673866457 + 31381059609 z. -/
def route1840 : Chain :=
  ⟨⟨57199245946642, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57199245946642 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 6061329 (mod 8388608): B = 57201878920978 (mod 79164837199872), clock 43, endpoint 68024730512 + 94143178827 z. -/
def route1841 : Chain :=
  ⟨⟨57201878920978, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57201878920978 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 6061469 (mod 8388608): B = 57203200126738 (mod 79164837199872), clock 43, endpoint 68026301696 + 94143178827 z. -/
def route1842 : Chain :=
  ⟨⟨57203200126738, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57203200126738 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 6061739 (mod 8388608): B = 57205748166418 (mod 79164837199872), clock 43, endpoint 204087995507 + 282429536481 z. -/
def route1843 : Chain :=
  ⟨⟨57205748166418, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57205748166418 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 6062011 (mod 8388608): B = 57208315080466 (mod 79164837199872), clock 43, endpoint 612291459791 + 847288609443 z. -/
def route1844 : Chain :=
  ⟨⟨57208315080466, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57208315080466 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 6062063 (mod 8388608): B = 57208805814034 (mod 79164837199872), clock 43, endpoint 612296712047 + 847288609443 z. -/
def route1845 : Chain :=
  ⟨⟨57208805814034, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57208805814034 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 6062702 (mod 8388608): B = 57214836174610 (mod 79164837199872), clock 43, endpoint 204120418007 + 282429536481 z. -/
def route1846 : Chain :=
  ⟨⟨57214836174610, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57214836174610 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 6062980 (mod 8388608): B = 57217459711762 (mod 79164837199872), clock 43, endpoint 1837167999959 + 2541865828329 z. -/
def route1847 : Chain :=
  ⟨⟨57217459711762, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57217459711762 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 6063102 (mod 8388608): B = 57218611048210 (mod 79164837199872), clock 43, endpoint 612401655890 + 847288609443 z. -/
def route1848 : Chain :=
  ⟨⟨57218611048210, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57218611048210 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 6063139 (mod 8388608): B = 57218960224018 (mod 79164837199872), clock 43, endpoint 68045043674 + 94143178827 z. -/
def route1849 : Chain :=
  ⟨⟨57218960224018, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57218960224018 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 6063487 (mod 8388608): B = 57222244364050 (mod 79164837199872), clock 43, endpoint 68048949188 + 94143178827 z. -/
def route1850 : Chain :=
  ⟨⟨57222244364050, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57222244364050 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 6063868 (mod 8388608): B = 57225839931154 (mod 79164837199872), clock 43, endpoint 612479025470 + 847288609443 z. -/
def route1851 : Chain :=
  ⟨⟨57225839931154, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57225839931154 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 6064039 (mod 8388608): B = 57227453689618 (mod 79164837199872), clock 43, endpoint 22685048048 + 31381059609 z. -/
def route1852 : Chain :=
  ⟨⟨57227453689618, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57227453689618 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 6064046 (mod 8388608): B = 57227519749906 (mod 79164837199872), clock 43, endpoint 68055222701 + 94143178827 z. -/
def route1853 : Chain :=
  ⟨⟨57227519749906, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57227519749906 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 6064095 (mod 8388608): B = 57227982171922 (mod 79164837199872), clock 43, endpoint 204167317844 + 282429536481 z. -/
def route1854 : Chain :=
  ⟨⟨57227982171922, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57227982171922 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 6064251 (mod 8388608): B = 57229454372626 (mod 79164837199872), clock 43, endpoint 612517710260 + 847288609443 z. -/
def route1855 : Chain :=
  ⟨⟨57229454372626, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57229454372626 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 6064555 (mod 8388608): B = 57232323276562 (mod 79164837199872), clock 43, endpoint 22686978359 + 31381059609 z. -/
def route1856 : Chain :=
  ⟨⟨57232323276562, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57232323276562 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 6064582 (mod 8388608): B = 57232578080530 (mod 79164837199872), clock 43, endpoint 204183714269 + 282429536481 z. -/
def route1857 : Chain :=
  ⟨⟨57232578080530, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57232578080530 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 6064811 (mod 8388608): B = 57234739195666 (mod 79164837199872), clock 43, endpoint 68063808098 + 94143178827 z. -/
def route1858 : Chain :=
  ⟨⟨57234739195666, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57234739195666 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 6065024 (mod 8388608): B = 57236749315858 (mod 79164837199872), clock 43, endpoint 612595786871 + 847288609443 z. -/
def route1859 : Chain :=
  ⟨⟨57236749315858, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57236749315858 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 6065217 (mod 8388608): B = 57238570692370 (mod 79164837199872), clock 43, endpoint 22689454844 + 31381059609 z. -/
def route1860 : Chain :=
  ⟨⟨57238570692370, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57238570692370 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 6066432 (mod 8388608): B = 57250036870930 (mod 79164837199872), clock 43, endpoint 612738001451 + 847288609443 z. -/
def route1861 : Chain :=
  ⟨⟨57250036870930, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57250036870930 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 6066847 (mod 8388608): B = 57253953302290 (mod 79164837199872), clock 43, endpoint 204259972799 + 282429536481 z. -/
def route1862 : Chain :=
  ⟨⟨57253953302290, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57253953302290 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 6067439 (mod 8388608): B = 57259540115218 (mod 79164837199872), clock 43, endpoint 204279904388 + 282429536481 z. -/
def route1863 : Chain :=
  ⟨⟨57259540115218, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57259540115218 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 6067888 (mod 8388608): B = 57263777410834 (mod 79164837199872), clock 43, endpoint 16547896734878 + 22876792454961 z. -/
def route1864 : Chain :=
  ⟨⟨57263777410834, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57263777410834 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 6068048 (mod 8388608): B = 57265287360274 (mod 79164837199872), clock 43, endpoint 68100136112 + 94143178827 z. -/
def route1865 : Chain :=
  ⟨⟨57265287360274, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57265287360274 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 6068203 (mod 8388608): B = 57266750123794 (mod 79164837199872), clock 43, endpoint 1838750642192 + 2541865828329 z. -/
def route1866 : Chain :=
  ⟨⟨57266750123794, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57266750123794 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 6068324 (mod 8388608): B = 57267892023058 (mod 79164837199872), clock 43, endpoint 612929102294 + 847288609443 z. -/
def route1867 : Chain :=
  ⟨⟨57267892023058, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57267892023058 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 6068736 (mod 8388608): B = 57271780142866 (mod 79164837199872), clock 43, endpoint 204323572073 + 282429536481 z. -/
def route1868 : Chain :=
  ⟨⟨57271780142866, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57271780142866 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 6069022 (mod 8388608): B = 57274479177490 (mod 79164837199872), clock 43, endpoint 68111067062 + 94143178827 z. -/
def route1869 : Chain :=
  ⟨⟨57274479177490, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57274479177490 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 6069360 (mod 8388608): B = 57277668945682 (mod 79164837199872), clock 43, endpoint 613033743134 + 847288609443 z. -/
def route1870 : Chain :=
  ⟨⟨57277668945682, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57277668945682 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 6069546 (mod 8388608): B = 57279424261906 (mod 79164837199872), clock 43, endpoint 68116947779 + 94143178827 z. -/
def route1871 : Chain :=
  ⟨⟨57279424261906, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57279424261906 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 6069774 (mod 8388608): B = 57281575939858 (mod 79164837199872), clock 43, endpoint 613075559069 + 847288609443 z. -/
def route1872 : Chain :=
  ⟨⟨57281575939858, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57281575939858 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 6069995 (mod 8388608): B = 57283661557522 (mod 79164837199872), clock 43, endpoint 613097881103 + 847288609443 z. -/
def route1873 : Chain :=
  ⟨⟨57283661557522, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57283661557522 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 6070241 (mod 8388608): B = 57285983104786 (mod 79164837199872), clock 43, endpoint 68124747584 + 94143178827 z. -/
def route1874 : Chain :=
  ⟨⟨57285983104786, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57285983104786 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 6070345 (mod 8388608): B = 57286964571922 (mod 79164837199872), clock 43, endpoint 68125914749 + 94143178827 z. -/
def route1875 : Chain :=
  ⟨⟨57286964571922, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57286964571922 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 6070644 (mod 8388608): B = 57289786289938 (mod 79164837199872), clock 43, endpoint 613163433134 + 847288609443 z. -/
def route1876 : Chain :=
  ⟨⟨57289786289938, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57289786289938 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 6070657 (mod 8388608): B = 57289908973330 (mod 79164837199872), clock 43, endpoint 613164746198 + 847288609443 z. -/
def route1877 : Chain :=
  ⟨⟨57289908973330, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57289908973330 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 6070751 (mod 8388608): B = 57290796068626 (mod 79164837199872), clock 43, endpoint 7570052354 + 10460353203 z. -/
def route1878 : Chain :=
  ⟨⟨57290796068626, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57290796068626 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 6070790 (mod 8388608): B = 57291164118802 (mod 79164837199872), clock 43, endpoint 22710302957 + 31381059609 z. -/
def route1879 : Chain :=
  ⟨⟨57291164118802, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57291164118802 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 6071099 (mod 8388608): B = 57294080208658 (mod 79164837199872), clock 43, endpoint 22711458899 + 31381059609 z. -/
def route1880 : Chain :=
  ⟨⟨57294080208658, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57294080208658 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 6071422 (mod 8388608): B = 57297128419090 (mod 79164837199872), clock 43, endpoint 613242014771 + 847288609443 z. -/
def route1881 : Chain :=
  ⟨⟨57297128419090, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57297128419090 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 6071658 (mod 8388608): B = 57299355594514 (mod 79164837199872), clock 43, endpoint 7571183357 + 10460353203 z. -/
def route1882 : Chain :=
  ⟨⟨57299355594514, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57299355594514 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 6071901 (mod 8388608): B = 57301648830226 (mod 79164837199872), clock 43, endpoint 22714459112 + 31381059609 z. -/
def route1883 : Chain :=
  ⟨⟨57301648830226, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57301648830226 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 6072030 (mod 8388608): B = 57302866226962 (mod 79164837199872), clock 43, endpoint 613303425611 + 847288609443 z. -/
def route1884 : Chain :=
  ⟨⟨57302866226962, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57302866226962 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 6072127 (mod 8388608): B = 57303781633810 (mod 79164837199872), clock 43, endpoint 68145913676 + 94143178827 z. -/
def route1885 : Chain :=
  ⟨⟨57303781633810, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57303781633810 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 6072299 (mod 8388608): B = 57305404829458 (mod 79164837199872), clock 43, endpoint 68147843987 + 94143178827 z. -/
def route1886 : Chain :=
  ⟨⟨57305404829458, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57305404829458 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 6072414 (mod 8388608): B = 57306490105618 (mod 79164837199872), clock 43, endpoint 1840026634220 + 2541865828329 z. -/
def route1887 : Chain :=
  ⟨⟨57306490105618, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57306490105618 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 6072536 (mod 8388608): B = 57307641442066 (mod 79164837199872), clock 43, endpoint 613354533977 + 847288609443 z. -/
def route1888 : Chain :=
  ⟨⟨57307641442066, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57307641442066 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 6072910 (mod 8388608): B = 57311170948882 (mod 79164837199872), clock 43, endpoint 22718233694 + 31381059609 z. -/
def route1889 : Chain :=
  ⟨⟨57311170948882, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57311170948882 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 6073650 (mod 8388608): B = 57318154465042 (mod 79164837199872), clock 43, endpoint 613467053183 + 847288609443 z. -/
def route1890 : Chain :=
  ⟨⟨57318154465042, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57318154465042 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 6073903 (mod 8388608): B = 57320542072594 (mod 79164837199872), clock 43, endpoint 68165845265 + 94143178827 z. -/
def route1891 : Chain :=
  ⟨⟨57320542072594, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57320542072594 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 6074093 (mod 8388608): B = 57322335137554 (mod 79164837199872), clock 43, endpoint 7574219732 + 10460353203 z. -/
def route1892 : Chain :=
  ⟨⟨57322335137554, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57322335137554 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 6074351 (mod 8388608): B = 57324769931026 (mod 79164837199872), clock 43, endpoint 22723624352 + 31381059609 z. -/
def route1893 : Chain :=
  ⟨⟨57324769931026, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57324769931026 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 6075453 (mod 8388608): B = 57335169707794 (mod 79164837199872), clock 43, endpoint 22727746838 + 31381059609 z. -/
def route1894 : Chain :=
  ⟨⟨57335169707794, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57335169707794 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 6075689 (mod 8388608): B = 57337396883218 (mod 79164837199872), clock 43, endpoint 204557667239 + 282429536481 z. -/
def route1895 : Chain :=
  ⟨⟨57337396883218, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57337396883218 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 6075741 (mod 8388608): B = 57337887616786 (mod 79164837199872), clock 43, endpoint 68186472662 + 94143178827 z. -/
def route1896 : Chain :=
  ⟨⟨57337887616786, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57337887616786 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 6076820 (mod 8388608): B = 57348070338322 (mod 79164837199872), clock 43, endpoint 68198582000 + 94143178827 z. -/
def route1897 : Chain :=
  ⟨⟨57348070338322, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57348070338322 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 6076987 (mod 8388608): B = 57349646348050 (mod 79164837199872), clock 43, endpoint 22733485400 + 31381059609 z. -/
def route1898 : Chain :=
  ⟨⟨57349646348050, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57349646348050 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 6077080 (mod 8388608): B = 57350524006162 (mod 79164837199872), clock 43, endpoint 204604499738 + 282429536481 z. -/
def route1899 : Chain :=
  ⟨⟨57350524006162, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57350524006162 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 6077392 (mod 8388608): B = 57353468407570 (mod 79164837199872), clock 43, endpoint 1841535038009 + 2541865828329 z. -/
def route1900 : Chain :=
  ⟨⟨57353468407570, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57353468407570 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 6077516 (mod 8388608): B = 57354638618386 (mod 79164837199872), clock 43, endpoint 68206393028 + 94143178827 z. -/
def route1901 : Chain :=
  ⟨⟨57354638618386, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57354638618386 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 6077595 (mod 8388608): B = 57355384155922 (mod 79164837199872), clock 43, endpoint 613865516618 + 847288609443 z. -/
def route1902 : Chain :=
  ⟨⟨57355384155922, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57355384155922 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 6077602 (mod 8388608): B = 57355450216210 (mod 79164837199872), clock 43, endpoint 204622074551 + 282429536481 z. -/
def route1903 : Chain :=
  ⟨⟨57355450216210, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57355450216210 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 6077657 (mod 8388608): B = 57355969261330 (mod 79164837199872), clock 43, endpoint 68207975435 + 94143178827 z. -/
def route1904 : Chain :=
  ⟨⟨57355969261330, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57355969261330 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 6077789 (mod 8388608): B = 57357214969618 (mod 79164837199872), clock 43, endpoint 22736485613 + 31381059609 z. -/
def route1905 : Chain :=
  ⟨⟨57357214969618, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57357214969618 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 6077827 (mod 8388608): B = 57357573582610 (mod 79164837199872), clock 43, endpoint 613888949702 + 847288609443 z. -/
def route1906 : Chain :=
  ⟨⟨57357573582610, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57357573582610 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 6077865 (mod 8388608): B = 57357932195602 (mod 79164837199872), clock 43, endpoint 22736769923 + 31381059609 z. -/
def route1907 : Chain :=
  ⟨⟨57357932195602, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57357932195602 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 6078611 (mod 8388608): B = 57364972334866 (mod 79164837199872), clock 43, endpoint 204656045789 + 282429536481 z. -/
def route1908 : Chain :=
  ⟨⟨57364972334866, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57364972334866 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 6078855 (mod 8388608): B = 57367275007762 (mod 79164837199872), clock 43, endpoint 204664260836 + 282429536481 z. -/
def route1909 : Chain :=
  ⟨⟨57367275007762, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57367275007762 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 6078947 (mod 8388608): B = 57368143228690 (mod 79164837199872), clock 43, endpoint 204667358312 + 282429536481 z. -/
def route1910 : Chain :=
  ⟨⟨57368143228690, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57368143228690 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 6079548 (mod 8388608): B = 57373814976274 (mod 79164837199872), clock 43, endpoint 614062778744 + 847288609443 z. -/
def route1911 : Chain :=
  ⟨⟨57373814976274, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57373814976274 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 6079675 (mod 8388608): B = 57375013498642 (mod 79164837199872), clock 43, endpoint 68230622927 + 94143178827 z. -/
def route1912 : Chain :=
  ⟨⟨57375013498642, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57375013498642 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 6079934 (mod 8388608): B = 57377457729298 (mod 79164837199872), clock 43, endpoint 204700588850 + 282429536481 z. -/
def route1913 : Chain :=
  ⟨⟨57377457729298, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57377457729298 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 6080457 (mod 8388608): B = 57382393376530 (mod 79164837199872), clock 43, endpoint 204718197332 + 282429536481 z. -/
def route1914 : Chain :=
  ⟨⟨57382393376530, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57382393376530 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 6080722 (mod 8388608): B = 57384894230290 (mod 79164837199872), clock 43, endpoint 1842544074692 + 2541865828329 z. -/
def route1915 : Chain :=
  ⟨⟨57384894230290, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57384894230290 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 6080836 (mod 8388608): B = 57385970069266 (mod 79164837199872), clock 43, endpoint 614192872763 + 847288609443 z. -/
def route1916 : Chain :=
  ⟨⟨57385970069266, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57385970069266 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 6081561 (mod 8388608): B = 57392812027666 (mod 79164837199872), clock 43, endpoint 68251789019 + 94143178827 z. -/
def route1917 : Chain :=
  ⟨⟨57392812027666, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57392812027666 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 6081761 (mod 8388608): B = 57394699464466 (mod 79164837199872), clock 43, endpoint 614286302087 + 847288609443 z. -/
def route1918 : Chain :=
  ⟨⟨57394699464466, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57394699464466 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 6081833 (mod 8388608): B = 57395378941714 (mod 79164837199872), clock 43, endpoint 68254841603 + 94143178827 z. -/
def route1919 : Chain :=
  ⟨⟨57395378941714, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57395378941714 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 6081923 (mod 8388608): B = 57396228288274 (mod 79164837199872), clock 43, endpoint 614302664843 + 847288609443 z. -/
def route1920 : Chain :=
  ⟨⟨57396228288274, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57396228288274 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 6082111 (mod 8388608): B = 57398002478866 (mod 79164837199872), clock 43, endpoint 68257961525 + 94143178827 z. -/
def route1921 : Chain :=
  ⟨⟨57398002478866, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57398002478866 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 6082322 (mod 8388608): B = 57399993724690 (mod 79164837199872), clock 43, endpoint 68260329524 + 94143178827 z. -/
def route1922 : Chain :=
  ⟨⟨57399993724690, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57399993724690 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 6082386 (mod 8388608): B = 57400597704466 (mod 79164837199872), clock 43, endpoint 204783143336 + 282429536481 z. -/
def route1923 : Chain :=
  ⟨⟨57400597704466, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57400597704466 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 6082945 (mod 8388608): B = 57405873090322 (mod 79164837199872), clock 43, endpoint 614405891621 + 847288609443 z. -/
def route1924 : Chain :=
  ⟨⟨57405873090322, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57405873090322 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 6083538 (mod 8388608): B = 57411469340434 (mod 79164837199872), clock 43, endpoint 614465787395 + 847288609443 z. -/
def route1925 : Chain :=
  ⟨⟨57411469340434, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57411469340434 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 6083598 (mod 8388608): B = 57412035571474 (mod 79164837199872), clock 43, endpoint 614471847671 + 847288609443 z. -/
def route1926 : Chain :=
  ⟨⟨57412035571474, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57412035571474 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 6084271 (mod 8388608): B = 57418386796306 (mod 79164837199872), clock 43, endpoint 7586911406 + 10460353203 z. -/
def route1927 : Chain :=
  ⟨⟨57418386796306, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57418386796306 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 6084521 (mod 8388608): B = 57420746092306 (mod 79164837199872), clock 43, endpoint 68285008334 + 94143178827 z. -/
def route1928 : Chain :=
  ⟨⟨57420746092306, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57420746092306 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 6084563 (mod 8388608): B = 57421142454034 (mod 79164837199872), clock 43, endpoint 1843707951542 + 2541865828329 z. -/
def route1929 : Chain :=
  ⟨⟨57421142454034, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57421142454034 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 6085393 (mod 8388608): B = 57428975316754 (mod 79164837199872), clock 43, endpoint 614653151060 + 847288609443 z. -/
def route1930 : Chain :=
  ⟨⟨57428975316754, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57428975316754 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 6085732 (mod 8388608): B = 57432174522130 (mod 79164837199872), clock 43, endpoint 68298599072 + 94143178827 z. -/
def route1931 : Chain :=
  ⟨⟨57432174522130, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57432174522130 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 6085764 (mod 8388608): B = 57432476512018 (mod 79164837199872), clock 43, endpoint 614690623793 + 847288609443 z. -/
def route1932 : Chain :=
  ⟨⟨57432476512018, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57432476512018 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 6085887 (mod 8388608): B = 57433637285650 (mod 79164837199872), clock 43, endpoint 1844109142112 + 2541865828329 z. -/
def route1933 : Chain :=
  ⟨⟨57433637285650, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57433637285650 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 6086637 (mod 8388608): B = 57440715173650 (mod 79164837199872), clock 43, endpoint 68308755653 + 94143178827 z. -/
def route1934 : Chain :=
  ⟨⟨57440715173650, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57440715173650 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 6086803 (mod 8388608): B = 57442281746194 (mod 79164837199872), clock 43, endpoint 204931855883 + 282429536481 z. -/
def route1935 : Chain :=
  ⟨⟨57442281746194, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57442281746194 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 6086931 (mod 8388608): B = 57443489705746 (mod 79164837199872), clock 43, endpoint 204936165416 + 282429536481 z. -/
def route1936 : Chain :=
  ⟨⟨57443489705746, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57443489705746 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 6087033 (mod 8388608): B = 57444452298514 (mod 79164837199872), clock 43, endpoint 68313199859 + 94143178827 z. -/
def route1937 : Chain :=
  ⟨⟨57444452298514, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57444452298514 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 6087128 (mod 8388608): B = 57445348830994 (mod 79164837199872), clock 43, endpoint 68314266020 + 94143178827 z. -/
def route1938 : Chain :=
  ⟨⟨57445348830994, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57445348830994 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 6087217 (mod 8388608): B = 57446188740370 (mod 79164837199872), clock 43, endpoint 22771754948 + 31381059609 z. -/
def route1939 : Chain :=
  ⟨⟨57446188740370, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57446188740370 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 6087439 (mod 8388608): B = 57448283795218 (mod 79164837199872), clock 43, endpoint 68317756292 + 94143178827 z. -/
def route1940 : Chain :=
  ⟨⟨57448283795218, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57448283795218 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 6087470 (mod 8388608): B = 57448576347922 (mod 79164837199872), clock 43, endpoint 614862937766 + 847288609443 z. -/
def route1941 : Chain :=
  ⟨⟨57448576347922, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57448576347922 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 6087704 (mod 8388608): B = 57450784648978 (mod 79164837199872), clock 43, endpoint 22773576773 + 31381059609 z. -/
def route1942 : Chain :=
  ⟨⟨57450784648978, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57450784648978 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 6088707 (mod 8388608): B = 57460250144530 (mod 79164837199872), clock 43, endpoint 204995960183 + 282429536481 z. -/
def route1943 : Chain :=
  ⟨⟨57460250144530, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57460250144530 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 6088880 (mod 8388608): B = 57461882777362 (mod 79164837199872), clock 43, endpoint 205001784785 + 282429536481 z. -/
def route1944 : Chain :=
  ⟨⟨57461882777362, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57461882777362 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 6089740 (mod 8388608): B = 57469998755602 (mod 79164837199872), clock 43, endpoint 615092218373 + 847288609443 z. -/
def route1945 : Chain :=
  ⟨⟨57469998755602, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57469998755602 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 6089936 (mod 8388608): B = 57471848443666 (mod 79164837199872), clock 43, endpoint 205037338430 + 282429536481 z. -/
def route1946 : Chain :=
  ⟨⟨57471848443666, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57471848443666 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 6089983 (mod 8388608): B = 57472291991314 (mod 79164837199872), clock 43, endpoint 68346306947 + 94143178827 z. -/
def route1947 : Chain :=
  ⟨⟨57472291991314, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57472291991314 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 6090273 (mod 8388608): B = 57475028774674 (mod 79164837199872), clock 43, endpoint 205048684622 + 282429536481 z. -/
def route1948 : Chain :=
  ⟨⟨57475028774674, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57475028774674 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 6090482 (mod 8388608): B = 57477001146130 (mod 79164837199872), clock 43, endpoint 205055721281 + 282429536481 z. -/
def route1949 : Chain :=
  ⟨⟨57477001146130, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57477001146130 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 6090594 (mod 8388608): B = 57478058110738 (mod 79164837199872), clock 43, endpoint 22784388014 + 31381059609 z. -/
def route1950 : Chain :=
  ⟨⟨57478058110738, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57478058110738 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 6090627 (mod 8388608): B = 57478369537810 (mod 79164837199872), clock 43, endpoint 615181809518 + 847288609443 z. -/
def route1951 : Chain :=
  ⟨⟨57478369537810, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57478369537810 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 6090769 (mod 8388608): B = 57479709617938 (mod 79164837199872), clock 43, endpoint 22785042674 + 31381059609 z. -/
def route1952 : Chain :=
  ⟨⟨57479709617938, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57479709617938 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 6092026 (mod 8388608): B = 57491572158226 (mod 79164837199872), clock 43, endpoint 22789745003 + 31381059609 z. -/
def route1953 : Chain :=
  ⟨⟨57491572158226, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57491572158226 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 6092335 (mod 8388608): B = 57494488248082 (mod 79164837199872), clock 43, endpoint 22790900945 + 31381059609 z. -/
def route1954 : Chain :=
  ⟨⟨57494488248082, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57494488248082 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 6092617 (mod 8388608): B = 57497149533970 (mod 79164837199872), clock 43, endpoint 205127602940 + 282429536481 z. -/
def route1955 : Chain :=
  ⟨⟨57497149533970, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57497149533970 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 6092762 (mod 8388608): B = 57498517925650 (mod 79164837199872), clock 43, endpoint 615397454498 + 847288609443 z. -/
def route1956 : Chain :=
  ⟨⟨57498517925650, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57498517925650 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 6092860 (mod 8388608): B = 57499442769682 (mod 79164837199872), clock 43, endpoint 205135784318 + 282429536481 z. -/
def route1957 : Chain :=
  ⟨⟨57499442769682, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57499442769682 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 6093495 (mod 8388608): B = 57505435381522 (mod 79164837199872), clock 43, endpoint 68385721214 + 94143178827 z. -/
def route1958 : Chain :=
  ⟨⟨57505435381522, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57505435381522 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 6093720 (mod 8388608): B = 57507558747922 (mod 79164837199872), clock 43, endpoint 205164738992 + 282429536481 z. -/
def route1959 : Chain :=
  ⟨⟨57507558747922, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57507558747922 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 6093773 (mod 8388608): B = 57508058918674 (mod 79164837199872), clock 43, endpoint 22796280380 + 31381059609 z. -/
def route1960 : Chain :=
  ⟨⟨57508058918674, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57508058918674 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 6093800 (mod 8388608): B = 57508313722642 (mod 79164837199872), clock 43, endpoint 205167432449 + 282429536481 z. -/
def route1961 : Chain :=
  ⟨⟨57508313722642, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57508313722642 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 6093801 (mod 8388608): B = 57508323159826 (mod 79164837199872), clock 43, endpoint 7598795042 + 10460353203 z. -/
def route1962 : Chain :=
  ⟨⟨57508323159826, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57508323159826 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 6094041 (mod 8388608): B = 57510588083986 (mod 79164837199872), clock 43, endpoint 22797282944 + 31381059609 z. -/
def route1963 : Chain :=
  ⟨⟨57510588083986, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57510588083986 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 6094084 (mod 8388608): B = 57510993882898 (mod 79164837199872), clock 43, endpoint 615530982674 + 847288609443 z. -/
def route1964 : Chain :=
  ⟨⟨57510993882898, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57510993882898 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 6094574 (mod 8388608): B = 57515618103058 (mod 79164837199872), clock 43, endpoint 68397830552 + 94143178827 z. -/
def route1965 : Chain :=
  ⟨⟨57515618103058, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57515618103058 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 6094834 (mod 8388608): B = 57518071770898 (mod 79164837199872), clock 43, endpoint 205202245394 + 282429536481 z. -/
def route1966 : Chain :=
  ⟨⟨57518071770898, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57518071770898 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 6094955 (mod 8388608): B = 57519213670162 (mod 79164837199872), clock 43, endpoint 615618957746 + 847288609443 z. -/
def route1967 : Chain :=
  ⟨⟨57519213670162, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57519213670162 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 6095123 (mod 8388608): B = 57520799117074 (mod 79164837199872), clock 43, endpoint 205211975510 + 282429536481 z. -/
def route1968 : Chain :=
  ⟨⟨57520799117074, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57520799117074 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 6095530 (mod 8388608): B = 57524640050962 (mod 79164837199872), clock 43, endpoint 205225678478 + 282429536481 z. -/
def route1969 : Chain :=
  ⟨⟨57524640050962, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57524640050962 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 6095549 (mod 8388608): B = 57524819357458 (mod 79164837199872), clock 43, endpoint 22802924243 + 31381059609 z. -/
def route1970 : Chain :=
  ⟨⟨57524819357458, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57524819357458 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 6095598 (mod 8388608): B = 57525281779474 (mod 79164837199872), clock 43, endpoint 16623465401216 + 22876792454961 z. -/
def route1971 : Chain :=
  ⟨⟨57525281779474, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57525281779474 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 6096017 (mod 8388608): B = 57529235959570 (mod 79164837199872), clock 43, endpoint 205242074903 + 282429536481 z. -/
def route1972 : Chain :=
  ⟨⟨57529235959570, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57529235959570 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 6096241 (mod 8388608): B = 57531349888786 (mod 79164837199872), clock 43, endpoint 205249616585 + 282429536481 z. -/
def route1973 : Chain :=
  ⟨⟨57531349888786, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57531349888786 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 6096884 (mod 8388608): B = 57537417998098 (mod 79164837199872), clock 43, endpoint 615813795758 + 847288609443 z. -/
def route1974 : Chain :=
  ⟨⟨57537417998098, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57537417998098 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 6097049 (mod 8388608): B = 57538975133458 (mod 79164837199872), clock 43, endpoint 68425606838 + 94143178827 z. -/
def route1975 : Chain :=
  ⟨⟨57538975133458, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57538975133458 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 6098036 (mod 8388608): B = 57548289634066 (mod 79164837199872), clock 43, endpoint 205310051048 + 282429536481 z. -/
def route1976 : Chain :=
  ⟨⟨57548289634066, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57548289634066 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 6098071 (mod 8388608): B = 57548619935506 (mod 79164837199872), clock 43, endpoint 205311229436 + 282429536481 z. -/
def route1977 : Chain :=
  ⟨⟨57548619935506, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57548619935506 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 6098418 (mod 8388608): B = 57551894638354 (mod 79164837199872), clock 43, endpoint 1847906210783 + 2541865828329 z. -/
def route1978 : Chain :=
  ⟨⟨57551894638354, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57551894638354 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 6098465 (mod 8388608): B = 57552338186002 (mod 79164837199872), clock 43, endpoint 205324494716 + 282429536481 z. -/
def route1979 : Chain :=
  ⟨⟨57552338186002, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57552338186002 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 6099101 (mod 8388608): B = 57558340235026 (mod 79164837199872), clock 43, endpoint 22816211969 + 31381059609 z. -/
def route1980 : Chain :=
  ⟨⟨57558340235026, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57558340235026 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 6099204 (mod 8388608): B = 57559312264978 (mod 79164837199872), clock 43, endpoint 68449791845 + 94143178827 z. -/
def route1981 : Chain :=
  ⟨⟨57559312264978, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57559312264978 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 6099407 (mod 8388608): B = 57561228013330 (mod 79164837199872), clock 43, endpoint 22817356688 + 31381059609 z. -/
def route1982 : Chain :=
  ⟨⟨57561228013330, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57561228013330 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 6099766 (mod 8388608): B = 57564615962386 (mod 79164837199872), clock 43, endpoint 616104891227 + 847288609443 z. -/
def route1983 : Chain :=
  ⟨⟨57564615962386, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57564615962386 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 6099812 (mod 8388608): B = 57565050072850 (mod 79164837199872), clock 43, endpoint 205369845815 + 282429536481 z. -/
def route1984 : Chain :=
  ⟨⟨57565050072850, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57565050072850 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 6099923 (mod 8388608): B = 57566097600274 (mod 79164837199872), clock 43, endpoint 22819286999 + 31381059609 z. -/
def route1985 : Chain :=
  ⟨⟨57566097600274, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57566097600274 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 6100237 (mod 8388608): B = 57569060876050 (mod 79164837199872), clock 43, endpoint 7606820549 + 10460353203 z. -/
def route1986 : Chain :=
  ⟨⟨57569060876050, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57569060876050 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 6100420 (mod 8388608): B = 57570787880722 (mod 79164837199872), clock 43, endpoint 616170948284 + 847288609443 z. -/
def route1987 : Chain :=
  ⟨⟨57570787880722, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57570787880722 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 6100438 (mod 8388608): B = 57570957750034 (mod 79164837199872), clock 43, endpoint 205390922123 + 282429536481 z. -/
def route1988 : Chain :=
  ⟨⟨57570957750034, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57570957750034 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 6100752 (mod 8388608): B = 57573921025810 (mod 79164837199872), clock 43, endpoint 616204481834 + 847288609443 z. -/
def route1989 : Chain :=
  ⟨⟨57573921025810, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57573921025810 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 6101097 (mod 8388608): B = 57577176854290 (mod 79164837199872), clock 43, endpoint 68471036498 + 94143178827 z. -/
def route1990 : Chain :=
  ⟨⟨57577176854290, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57577176854290 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 6101153 (mod 8388608): B = 57577705336594 (mod 79164837199872), clock 43, endpoint 68471664968 + 94143178827 z. -/
def route1991 : Chain :=
  ⟨⟨57577705336594, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57577705336594 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 6101168 (mod 8388608): B = 57577846894354 (mod 79164837199872), clock 43, endpoint 1848739499336 + 2541865828329 z. -/
def route1992 : Chain :=
  ⟨⟨57577846894354, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57577846894354 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 6101190 (mod 8388608): B = 57578054512402 (mod 79164837199872), clock 43, endpoint 68472080210 + 94143178827 z. -/
def route1993 : Chain :=
  ⟨⟨57578054512402, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57578054512402 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 6101483 (mod 8388608): B = 57580819607314 (mod 79164837199872), clock 43, endpoint 205426105418 + 282429536481 z. -/
def route1994 : Chain :=
  ⟨⟨57580819607314, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57580819607314 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 6101693 (mod 8388608): B = 57582801415954 (mod 79164837199872), clock 43, endpoint 205433175746 + 282429536481 z. -/
def route1995 : Chain :=
  ⟨⟨57582801415954, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57582801415954 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 6101714 (mod 8388608): B = 57582999596818 (mod 79164837199872), clock 43, endpoint 205433882777 + 282429536481 z. -/
def route1996 : Chain :=
  ⟨⟨57582999596818, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57582999596818 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 6102267 (mod 8388608): B = 57588218359570 (mod 79164837199872), clock 43, endpoint 68484167102 + 94143178827 z. -/
def route1997 : Chain :=
  ⟨⟨57588218359570, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57588218359570 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 6102361 (mod 8388608): B = 57589105454866 (mod 79164837199872), clock 43, endpoint 22828407347 + 31381059609 z. -/
def route1998 : Chain :=
  ⟨⟨57589105454866, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57589105454866 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 6102921 (mod 8388608): B = 57594390277906 (mod 79164837199872), clock 43, endpoint 22830502259 + 31381059609 z. -/
def route1999 : Chain :=
  ⟨⟨57594390277906, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57594390277906 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 6102930 (mod 8388608): B = 57594475212562 (mod 79164837199872), clock 43, endpoint 22830535928 + 31381059609 z. -/
def route2000 : Chain :=
  ⟨⟨57594475212562, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57594475212562 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 6102953 (mod 8388608): B = 57594692267794 (mod 79164837199872), clock 43, endpoint 22830621968 + 31381059609 z. -/
def route2001 : Chain :=
  ⟨⟨57594692267794, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57594692267794 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 6103451 (mod 8388608): B = 57599391985426 (mod 79164837199872), clock 43, endpoint 68497454828 + 94143178827 z. -/
def route2002 : Chain :=
  ⟨⟨57599391985426, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57599391985426 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 6103474 (mod 8388608): B = 57599609040658 (mod 79164837199872), clock 43, endpoint 7610856995 + 10460353203 z. -/
def route2003 : Chain :=
  ⟨⟨57599609040658, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57599609040658 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 6103886 (mod 8388608): B = 57603497160466 (mod 79164837199872), clock 43, endpoint 205507010162 + 282429536481 z. -/
def route2004 : Chain :=
  ⟨⟨57603497160466, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57603497160466 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 6103905 (mod 8388608): B = 57603676466962 (mod 79164837199872), clock 43, endpoint 68502549953 + 94143178827 z. -/
def route2005 : Chain :=
  ⟨⟨57603676466962, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57603676466962 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 6103991 (mod 8388608): B = 57604488064786 (mod 79164837199872), clock 43, endpoint 205510545326 + 282429536481 z. -/
def route2006 : Chain :=
  ⟨⟨57604488064786, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57604488064786 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 6104137 (mod 8388608): B = 57605865893650 (mod 79164837199872), clock 43, endpoint 22835051210 + 31381059609 z. -/
def route2007 : Chain :=
  ⟨⟨57605865893650, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57605865893650 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 6104530 (mod 8388608): B = 57609574706962 (mod 79164837199872), clock 43, endpoint 68509564166 + 94143178827 z. -/
def route2008 : Chain :=
  ⟨⟨57609574706962, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57609574706962 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 6104905 (mod 8388608): B = 57613113650962 (mod 79164837199872), clock 43, endpoint 205541318081 + 282429536481 z. -/
def route2009 : Chain :=
  ⟨⟨57613113650962, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57613113650962 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 6105049 (mod 8388608): B = 57614472605458 (mod 79164837199872), clock 43, endpoint 7612820975 + 10460353203 z. -/
def route2010 : Chain :=
  ⟨⟨57614472605458, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57614472605458 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 6105087 (mod 8388608): B = 57614831218450 (mod 79164837199872), clock 43, endpoint 68515815233 + 94143178827 z. -/
def route2011 : Chain :=
  ⟨⟨57614831218450, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57614831218450 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 6105204 (mod 8388608): B = 57615935368978 (mod 79164837199872), clock 43, endpoint 616654154639 + 847288609443 z. -/
def route2012 : Chain :=
  ⟨⟨57615935368978, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57615935368978 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 6105299 (mod 8388608): B = 57616831901458 (mod 79164837199872), clock 43, endpoint 68518194455 + 94143178827 z. -/
def route2013 : Chain :=
  ⟨⟨57616831901458, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57616831901458 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 6105427 (mod 8388608): B = 57618039861010 (mod 79164837199872), clock 43, endpoint 205558892894 + 282429536481 z. -/
def route2014 : Chain :=
  ⟨⟨57618039861010, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57618039861010 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 6105714 (mod 8388608): B = 57620748332818 (mod 79164837199872), clock 43, endpoint 68522851892 + 94143178827 z. -/
def route2015 : Chain :=
  ⟨⟨57620748332818, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57620748332818 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 6105757 (mod 8388608): B = 57621154131730 (mod 79164837199872), clock 43, endpoint 68523334472 + 94143178827 z. -/
def route2016 : Chain :=
  ⟨⟨57621154131730, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57621154131730 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 6105908 (mod 8388608): B = 57622579146514 (mod 79164837199872), clock 43, endpoint 616725261929 + 847288609443 z. -/
def route2017 : Chain :=
  ⟨⟨57622579146514, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57622579146514 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 6105984 (mod 8388608): B = 57623296372498 (mod 79164837199872), clock 43, endpoint 205577646095 + 282429536481 z. -/
def route2018 : Chain :=
  ⟨⟨57623296372498, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57623296372498 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 6106130 (mod 8388608): B = 57624674201362 (mod 79164837199872), clock 43, endpoint 616747684970 + 847288609443 z. -/
def route2019 : Chain :=
  ⟨⟨57624674201362, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57624674201362 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 6106322 (mod 8388608): B = 57626486140690 (mod 79164837199872), clock 43, endpoint 616767077864 + 847288609443 z. -/
def route2020 : Chain :=
  ⟨⟨57626486140690, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57626486140690 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 6106496 (mod 8388608): B = 57628128210706 (mod 79164837199872), clock 43, endpoint 205594884227 + 282429536481 z. -/
def route2021 : Chain :=
  ⟨⟨57628128210706, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57628128210706 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 6106688 (mod 8388608): B = 57629940150034 (mod 79164837199872), clock 43, endpoint 68533782842 + 94143178827 z. -/
def route2022 : Chain :=
  ⟨⟨57629940150034, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57629940150034 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 6107026 (mod 8388608): B = 57633129918226 (mod 79164837199872), clock 43, endpoint 7615286237 + 10460353203 z. -/
def route2023 : Chain :=
  ⟨⟨57633129918226, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57633129918226 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 6107088 (mod 8388608): B = 57633715023634 (mod 79164837199872), clock 43, endpoint 205614815816 + 282429536481 z. -/
def route2024 : Chain :=
  ⟨⟨57633715023634, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57633715023634 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 6107122 (mod 8388608): B = 57634035887890 (mod 79164837199872), clock 43, endpoint 205615960535 + 282429536481 z. -/
def route2025 : Chain :=
  ⟨⟨57634035887890, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57634035887890 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 6107686 (mod 8388608): B = 57639358459666 (mod 79164837199872), clock 43, endpoint 22848327713 + 31381059609 z. -/
def route2026 : Chain :=
  ⟨⟨57639358459666, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57639358459666 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 6107780 (mod 8388608): B = 57640245554962 (mod 79164837199872), clock 43, endpoint 616914342677 + 847288609443 z. -/
def route2027 : Chain :=
  ⟨⟨57640245554962, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57640245554962 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 6108000 (mod 8388608): B = 57642321735442 (mod 79164837199872), clock 43, endpoint 7616500787 + 10460353203 z. -/
def route2028 : Chain :=
  ⟨⟨57642321735442, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57642321735442 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 6108243 (mod 8388608): B = 57644614971154 (mod 79164837199872), clock 43, endpoint 22850411402 + 31381059609 z. -/
def route2029 : Chain :=
  ⟨⟨57644614971154, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57644614971154 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 6108894 (mod 8388608): B = 57650758577938 (mod 79164837199872), clock 43, endpoint 617026861883 + 847288609443 z. -/
def route2030 : Chain :=
  ⟨⟨57650758577938, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57650758577938 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 6108951 (mod 8388608): B = 57651296497426 (mod 79164837199872), clock 43, endpoint 68559179906 + 94143178827 z. -/
def route2031 : Chain :=
  ⟨⟨57651296497426, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57651296497426 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 6109072 (mod 8388608): B = 57652438396690 (mod 79164837199872), clock 43, endpoint 617044840715 + 847288609443 z. -/
def route2032 : Chain :=
  ⟨⟨57652438396690, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57652438396690 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 6109357 (mod 8388608): B = 57655127994130 (mod 79164837199872), clock 43, endpoint 22854578780 + 31381059609 z. -/
def route2033 : Chain :=
  ⟨⟨57655127994130, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57655127994130 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 6109504 (mod 8388608): B = 57656515260178 (mod 79164837199872), clock 43, endpoint 205696158245 + 282429536481 z. -/
def route2034 : Chain :=
  ⟨⟨57656515260178, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57656515260178 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 6109628 (mod 8388608): B = 57657685470994 (mod 79164837199872), clock 43, endpoint 205700333105 + 282429536481 z. -/
def route2035 : Chain :=
  ⟨⟨57657685470994, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57657685470994 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 6110279 (mod 8388608): B = 57663829077778 (mod 79164837199872), clock 43, endpoint 617166753356 + 847288609443 z. -/
def route2036 : Chain :=
  ⟨⟨57663829077778, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57663829077778 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 6110359 (mod 8388608): B = 57664584052498 (mod 79164837199872), clock 43, endpoint 205724944577 + 282429536481 z. -/
def route2037 : Chain :=
  ⟨⟨57664584052498, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57664584052498 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 6110506 (mod 8388608): B = 57665971318546 (mod 79164837199872), clock 43, endpoint 22858877090 + 31381059609 z. -/
def route2038 : Chain :=
  ⟨⟨57665971318546, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57665971318546 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 6110846 (mod 8388608): B = 57669179961106 (mod 79164837199872), clock 43, endpoint 205741341002 + 282429536481 z. -/
def route2039 : Chain :=
  ⟨⟨57669179961106, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57669179961106 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 6111652 (mod 8388608): B = 57676786331410 (mod 79164837199872), clock 43, endpoint 617305432772 + 847288609443 z. -/
def route2040 : Chain :=
  ⟨⟨57676786331410, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57676786331410 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 6112189 (mod 8388608): B = 57681854099218 (mod 79164837199872), clock 43, endpoint 68595519143 + 94143178827 z. -/
def route2041 : Chain :=
  ⟨⟨57681854099218, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57681854099218 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 6112489 (mod 8388608): B = 57684685254418 (mod 79164837199872), clock 43, endpoint 205796657900 + 282429536481 z. -/
def route2042 : Chain :=
  ⟨⟨57684685254418, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57684685254418 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 6113241 (mod 8388608): B = 57691782016786 (mod 79164837199872), clock 43, endpoint 7623036164 + 10460353203 z. -/
def route2043 : Chain :=
  ⟨⟨57691782016786, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57691782016786 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 6113409 (mod 8388608): B = 57693367463698 (mod 79164837199872), clock 43, endpoint 68609210888 + 94143178827 z. -/
def route2044 : Chain :=
  ⟨⟨57693367463698, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57693367463698 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 6113632 (mod 8388608): B = 57695471955730 (mod 79164837199872), clock 43, endpoint 205835140676 + 282429536481 z. -/
def route2045 : Chain :=
  ⟨⟨57695471955730, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57695471955730 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 6113747 (mod 8388608): B = 57696557231890 (mod 79164837199872), clock 43, endpoint 205839012521 + 282429536481 z. -/
def route2046 : Chain :=
  ⟨⟨57696557231890, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57696557231890 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 6113966 (mod 8388608): B = 57698623975186 (mod 79164837199872), clock 43, endpoint 68615461955 + 94143178827 z. -/
def route2047 : Chain :=
  ⟨⟨57698623975186, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57698623975186 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 6114034 (mod 8388608): B = 57699265703698 (mod 79164837199872), clock 43, endpoint 68616225101 + 94143178827 z. -/
def route2048 : Chain :=
  ⟨⟨57699265703698, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57699265703698 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 6114418 (mod 8388608): B = 57702889582354 (mod 79164837199872), clock 43, endpoint 68620534634 + 94143178827 z. -/
def route2049 : Chain :=
  ⟨⟨57702889582354, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57702889582354 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 6115528 (mod 8388608): B = 57713364856594 (mod 79164837199872), clock 43, endpoint 617696926886 + 847288609443 z. -/
def route2050 : Chain :=
  ⟨⟨57713364856594, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57713364856594 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 6115739 (mod 8388608): B = 57715356102418 (mod 79164837199872), clock 43, endpoint 68635359875 + 94143178827 z. -/
def route2051 : Chain :=
  ⟨⟨57715356102418, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57715356102418 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 6116100 (mod 8388608): B = 57718762925842 (mod 79164837199872), clock 43, endpoint 617754701558 + 847288609443 z. -/
def route2052 : Chain :=
  ⟨⟨57718762925842, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57718762925842 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 6116439 (mod 8388608): B = 57721962131218 (mod 79164837199872), clock 43, endpoint 205929647381 + 282429536481 z. -/
def route2053 : Chain :=
  ⟨⟨57721962131218, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57721962131218 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 6117009 (mod 8388608): B = 57727341326098 (mod 79164837199872), clock 43, endpoint 205948838270 + 282429536481 z. -/
def route2054 : Chain :=
  ⟨⟨57727341326098, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57727341326098 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 6117693 (mod 8388608): B = 57733796359954 (mod 79164837199872), clock 43, endpoint 68657289113 + 94143178827 z. -/
def route2055 : Chain :=
  ⟨⟨57733796359954, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57733796359954 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 6117744 (mod 8388608): B = 57734277656338 (mod 79164837199872), clock 43, endpoint 617920753241 + 847288609443 z. -/
def route2056 : Chain :=
  ⟨⟨57734277656338, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57734277656338 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 6117820 (mod 8388608): B = 57734994882322 (mod 79164837199872), clock 43, endpoint 205976143199 + 282429536481 z. -/
def route2057 : Chain :=
  ⟨⟨57734994882322, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57734994882322 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 6118075 (mod 8388608): B = 57737401364242 (mod 79164837199872), clock 43, endpoint 68661576200 + 94143178827 z. -/
def route2058 : Chain :=
  ⟨⟨57737401364242, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57737401364242 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 6118359 (mod 8388608): B = 57740081524498 (mod 79164837199872), clock 43, endpoint 617982871115 + 847288609443 z. -/
def route2059 : Chain :=
  ⟨⟨57740081524498, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57740081524498 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 6118551 (mod 8388608): B = 57741893463826 (mod 79164837199872), clock 43, endpoint 206000754671 + 282429536481 z. -/
def route2060 : Chain :=
  ⟨⟨57741893463826, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57741893463826 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 6118705 (mod 8388608): B = 57743346790162 (mod 79164837199872), clock 43, endpoint 68668646528 + 94143178827 z. -/
def route2061 : Chain :=
  ⟨⟨57743346790162, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57743346790162 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 6119167 (mod 8388608): B = 57747706769170 (mod 79164837199872), clock 43, endpoint 206021494298 + 282429536481 z. -/
def route2062 : Chain :=
  ⟨⟨57747706769170, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57747706769170 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 6119844 (mod 8388608): B = 57754095742738 (mod 79164837199872), clock 43, endpoint 5563195767488 + 7625597484987 z. -/
def route2063 : Chain :=
  ⟨⟨57754095742738, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57754095742738 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 6119851 (mod 8388608): B = 57754161803026 (mod 79164837199872), clock 43, endpoint 68681507789 + 94143178827 z. -/
def route2064 : Chain :=
  ⟨⟨57754161803026, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57754161803026 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 6120114 (mod 8388608): B = 57756643782418 (mod 79164837199872), clock 43, endpoint 2543868866 + 3486784401 z. -/
def route2065 : Chain :=
  ⟨⟨57756643782418, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57756643782418 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 6120187 (mod 8388608): B = 57757332696850 (mod 79164837199872), clock 43, endpoint 206055835886 + 282429536481 z. -/
def route2066 : Chain :=
  ⟨⟨57757332696850, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57757332696850 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 6120246 (mod 8388608): B = 57757889490706 (mod 79164837199872), clock 43, endpoint 206057822312 + 282429536481 z. -/
def route2067 : Chain :=
  ⟨⟨57757889490706, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57757889490706 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 6120637 (mod 8388608): B = 57761579429650 (mod 79164837199872), clock 43, endpoint 22896776288 + 31381059609 z. -/
def route2068 : Chain :=
  ⟨⟨57761579429650, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57761579429650 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 6121159 (mod 8388608): B = 57766505639698 (mod 79164837199872), clock 43, endpoint 22898729045 + 31381059609 z. -/
def route2069 : Chain :=
  ⟨⟨57766505639698, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57766505639698 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 6121197 (mod 8388608): B = 57766864252690 (mod 79164837199872), clock 43, endpoint 22898871200 + 31381059609 z. -/
def route2070 : Chain :=
  ⟨⟨57766864252690, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57766864252690 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 6121545 (mod 8388608): B = 57770148392722 (mod 79164837199872), clock 43, endpoint 206101557335 + 282429536481 z. -/
def route2071 : Chain :=
  ⟨⟨57770148392722, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57770148392722 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 6121660 (mod 8388608): B = 57771233668882 (mod 79164837199872), clock 43, endpoint 1854948862622 + 2541865828329 z. -/
def route2072 : Chain :=
  ⟨⟨57771233668882, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57771233668882 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 6122031 (mod 8388608): B = 57774734864146 (mod 79164837199872), clock 43, endpoint 22901991122 + 31381059609 z. -/
def route2073 : Chain :=
  ⟨⟨57774734864146, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57774734864146 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 6122599 (mod 8388608): B = 57780095184658 (mod 79164837199872), clock 43, endpoint 7634705321 + 10460353203 z. -/
def route2074 : Chain :=
  ⟨⟨57780095184658, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57780095184658 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 6122690 (mod 8388608): B = 57780953968402 (mod 79164837199872), clock 43, endpoint 22904456384 + 31381059609 z. -/
def route2075 : Chain :=
  ⟨⟨57780953968402, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57780953968402 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 6122806 (mod 8388608): B = 57782048681746 (mod 79164837199872), clock 43, endpoint 68714670989 + 94143178827 z. -/
def route2076 : Chain :=
  ⟨⟨57782048681746, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57782048681746 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 6122859 (mod 8388608): B = 57782548852498 (mod 79164837199872), clock 43, endpoint 206145797384 + 282429536481 z. -/
def route2077 : Chain :=
  ⟨⟨57782548852498, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57782548852498 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 6123190 (mod 8388608): B = 57785672560402 (mod 79164837199872), clock 43, endpoint 68718980522 + 94143178827 z. -/
def route2078 : Chain :=
  ⟨⟨57785672560402, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57785672560402 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 6123502 (mod 8388608): B = 57788616961810 (mod 79164837199872), clock 43, endpoint 68722482017 + 94143178827 z. -/
def route2079 : Chain :=
  ⟨⟨57788616961810, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57788616961810 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 6123575 (mod 8388608): B = 57789305876242 (mod 79164837199872), clock 43, endpoint 68723301278 + 94143178827 z. -/
def route2080 : Chain :=
  ⟨⟨57789305876242, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57789305876242 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 6123783 (mod 8388608): B = 57791268810514 (mod 79164837199872), clock 43, endpoint 7636181735 + 10460353203 z. -/
def route2081 : Chain :=
  ⟨⟨57791268810514, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57791268810514 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 6123992 (mod 8388608): B = 57793241181970 (mod 79164837199872), clock 43, endpoint 68727981161 + 94143178827 z. -/
def route2082 : Chain :=
  ⟨⟨57793241181970, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57793241181970 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 6124423 (mod 8388608): B = 57797308608274 (mod 79164837199872), clock 43, endpoint 206198454485 + 282429536481 z. -/
def route2083 : Chain :=
  ⟨⟨57797308608274, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57797308608274 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 6124649 (mod 8388608): B = 57799441411858 (mod 79164837199872), clock 43, endpoint 2545753871 + 3486784401 z. -/
def route2084 : Chain :=
  ⟨⟨57799441411858, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57799441411858 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 6124749 (mod 8388608): B = 57800385130258 (mod 79164837199872), clock 43, endpoint 22912158926 + 31381059609 z. -/
def route2085 : Chain :=
  ⟨⟨57800385130258, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57800385130258 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 6124861 (mod 8388608): B = 57801442094866 (mod 79164837199872), clock 43, endpoint 68737733723 + 94143178827 z. -/
def route2086 : Chain :=
  ⟨⟨57801442094866, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57801442094866 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 6124999 (mod 8388608): B = 57802744426258 (mod 79164837199872), clock 43, endpoint 68739282461 + 94143178827 z. -/
def route2087 : Chain :=
  ⟨⟨57802744426258, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57802744426258 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 6125409 (mod 8388608): B = 57806613671698 (mod 79164837199872), clock 43, endpoint 206231651354 + 282429536481 z. -/
def route2088 : Chain :=
  ⟨⟨57806613671698, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57806613671698 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 6125618 (mod 8388608): B = 57808586043154 (mod 79164837199872), clock 43, endpoint 206238688013 + 282429536481 z. -/
def route2089 : Chain :=
  ⟨⟨57808586043154, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57808586043154 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 6126729 (mod 8388608): B = 57819070754578 (mod 79164837199872), clock 43, endpoint 22919565935 + 31381059609 z. -/
def route2090 : Chain :=
  ⟨⟨57819070754578, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57819070754578 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 6127394 (mod 8388608): B = 57825346481938 (mod 79164837199872), clock 43, endpoint 22922053643 + 31381059609 z. -/
def route2091 : Chain :=
  ⟨⟨57825346481938, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57825346481938 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 6127627 (mod 8388608): B = 57827545345810 (mod 79164837199872), clock 43, endpoint 206306327477 + 282429536481 z. -/
def route2092 : Chain :=
  ⟨⟨57827545345810, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57827545345810 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 6127709 (mod 8388608): B = 57828319194898 (mod 79164837199872), clock 43, endpoint 22923232031 + 31381059609 z. -/
def route2093 : Chain :=
  ⟨⟨57828319194898, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57828319194898 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 6127958 (mod 8388608): B = 57830669053714 (mod 79164837199872), clock 43, endpoint 68772490553 + 94143178827 z. -/
def route2094 : Chain :=
  ⟨⟨57830669053714, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57830669053714 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 6129065 (mod 8388608): B = 57841116016402 (mod 79164837199872), clock 43, endpoint 22928304710 + 31381059609 z. -/
def route2095 : Chain :=
  ⟨⟨57841116016402, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57841116016402 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 6129104 (mod 8388608): B = 57841484066578 (mod 79164837199872), clock 43, endpoint 5571613496954 + 7625597484987 z. -/
def route2096 : Chain :=
  ⟨⟨57841484066578, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57841484066578 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 6129412 (mod 8388608): B = 57844390719250 (mod 79164837199872), clock 43, endpoint 206366425256 + 282429536481 z. -/
def route2097 : Chain :=
  ⟨⟨57844390719250, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57844390719250 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 6129603 (mod 8388608): B = 57846193221394 (mod 79164837199872), clock 43, endpoint 619118567660 + 847288609443 z. -/
def route2098 : Chain :=
  ⟨⟨57846193221394, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57846193221394 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 6130082 (mod 8388608): B = 57850713632530 (mod 79164837199872), clock 43, endpoint 68796327656 + 94143178827 z. -/
def route2099 : Chain :=
  ⟨⟨57850713632530, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57850713632530 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 6130387 (mod 8388608): B = 57853591973650 (mod 79164837199872), clock 43, endpoint 206399251775 + 282429536481 z. -/
def route2100 : Chain :=
  ⟨⟨57853591973650, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57853591973650 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 6130571 (mod 8388608): B = 57855328415506 (mod 79164837199872), clock 43, endpoint 68801815577 + 94143178827 z. -/
def route2101 : Chain :=
  ⟨⟨57855328415506, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57855328415506 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 6130697 (mod 8388608): B = 57856517500690 (mod 79164837199872), clock 43, endpoint 7644803294 + 10460353203 z. -/
def route2102 : Chain :=
  ⟨⟨57856517500690, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57856517500690 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 6130864 (mod 8388608): B = 57858093510418 (mod 79164837199872), clock 43, endpoint 206415311519 + 282429536481 z. -/
def route2103 : Chain :=
  ⟨⟨57858093510418, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57858093510418 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 6131150 (mod 8388608): B = 57860792545042 (mod 79164837199872), clock 43, endpoint 22936104515 + 31381059609 z. -/
def route2104 : Chain :=
  ⟨⟨57860792545042, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57860792545042 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 6131433 (mod 8388608): B = 57863463268114 (mod 79164837199872), clock 43, endpoint 22937163194 + 31381059609 z. -/
def route2105 : Chain :=
  ⟨⟨57863463268114, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57863463268114 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 6131881 (mod 8388608): B = 57867691126546 (mod 79164837199872), clock 43, endpoint 7646279708 + 10460353203 z. -/
def route2106 : Chain :=
  ⟨⟨57867691126546, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57867691126546 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 6132371 (mod 8388608): B = 57872315346706 (mod 79164837199872), clock 43, endpoint 206466049532 + 282429536481 z. -/
def route2107 : Chain :=
  ⟨⟨57872315346706, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57872315346706 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 6132522 (mod 8388608): B = 57873740361490 (mod 79164837199872), clock 43, endpoint 68823711146 + 94143178827 z. -/
def route2108 : Chain :=
  ⟨⟨57873740361490, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57873740361490 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 6132694 (mod 8388608): B = 57875363557138 (mod 79164837199872), clock 43, endpoint 68825641457 + 94143178827 z. -/
def route2109 : Chain :=
  ⟨⟨57875363557138, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57875363557138 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 6132864 (mod 8388608): B = 57876967878418 (mod 79164837199872), clock 43, endpoint 619447943900 + 847288609443 z. -/
def route2110 : Chain :=
  ⟨⟨57876967878418, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57876967878418 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 6133137 (mod 8388608): B = 57879544229650 (mod 79164837199872), clock 43, endpoint 206491839392 + 282429536481 z. -/
def route2111 : Chain :=
  ⟨⟨57879544229650, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57879544229650 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 6133436 (mod 8388608): B = 57882365947666 (mod 79164837199872), clock 43, endpoint 619505718572 + 847288609443 z. -/
def route2112 : Chain :=
  ⟨⟨57882365947666, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57882365947666 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 6133788 (mod 8388608): B = 57885687836434 (mod 79164837199872), clock 43, endpoint 619541272217 + 847288609443 z. -/
def route2113 : Chain :=
  ⟨⟨57885687836434, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57885687836434 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 6133911 (mod 8388608): B = 57886848610066 (mod 79164837199872), clock 43, endpoint 68839299533 + 94143178827 z. -/
def route2114 : Chain :=
  ⟨⟨57886848610066, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57886848610066 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 6134015 (mod 8388608): B = 57887830077202 (mod 79164837199872), clock 43, endpoint 68840466698 + 94143178827 z. -/
def route2115 : Chain :=
  ⟨⟨57887830077202, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57887830077202 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 6134500 (mod 8388608): B = 57892407111442 (mod 79164837199872), clock 43, endpoint 619613187545 + 847288609443 z. -/
def route2116 : Chain :=
  ⟨⟨57892407111442, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57892407111442 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 6135025 (mod 8388608): B = 57897361633042 (mod 79164837199872), clock 43, endpoint 68851801667 + 94143178827 z. -/
def route2117 : Chain :=
  ⟨⟨57897361633042, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57897361633042 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 6135479 (mod 8388608): B = 57901646114578 (mod 79164837199872), clock 43, endpoint 68856896792 + 94143178827 z. -/
def route2118 : Chain :=
  ⟨⟨57901646114578, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57901646114578 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 6135664 (mod 8388608): B = 57903391993618 (mod 79164837199872), clock 43, endpoint 619730756984 + 847288609443 z. -/
def route2119 : Chain :=
  ⟨⟨57903391993618, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57903391993618 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 6135700 (mod 8388608): B = 57903731732242 (mod 79164837199872), clock 43, endpoint 619734393152 + 847288609443 z. -/
def route2120 : Chain :=
  ⟨⟨57903731732242, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57903731732242 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 6135772 (mod 8388608): B = 57904411209490 (mod 79164837199872), clock 43, endpoint 206580555164 + 282429536481 z. -/
def route2121 : Chain :=
  ⟨⟨57904411209490, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57904411209490 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 6135858 (mod 8388608): B = 57905222807314 (mod 79164837199872), clock 43, endpoint 619750351892 + 847288609443 z. -/
def route2122 : Chain :=
  ⟨⟨57905222807314, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57905222807314 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 6136339 (mod 8388608): B = 57909762092818 (mod 79164837199872), clock 43, endpoint 1859396805416 + 2541865828329 z. -/
def route2123 : Chain :=
  ⟨⟨57909762092818, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57909762092818 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 6136867 (mod 8388608): B = 57914744925970 (mod 79164837199872), clock 43, endpoint 5578670390456 + 7625597484987 z. -/
def route2124 : Chain :=
  ⟨⟨57914744925970, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57914744925970 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 6136955 (mod 8388608): B = 57915575398162 (mod 79164837199872), clock 43, endpoint 206620384673 + 282429536481 z. -/
def route2125 : Chain :=
  ⟨⟨57915575398162, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57915575398162 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 6137255 (mod 8388608): B = 57918406553362 (mod 79164837199872), clock 43, endpoint 68876828381 + 94143178827 z. -/
def route2126 : Chain :=
  ⟨⟨57918406553362, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57918406553362 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 6137729 (mod 8388608): B = 57922879778578 (mod 79164837199872), clock 43, endpoint 22960715987 + 31381059609 z. -/
def route2127 : Chain :=
  ⟨⟨57922879778578, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57922879778578 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 6138556 (mod 8388608): B = 57930684329746 (mod 79164837199872), clock 43, endpoint 206674287500 + 282429536481 z. -/
def route2128 : Chain :=
  ⟨⟨57930684329746, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57930684329746 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 6138974 (mod 8388608): B = 57934629072658 (mod 79164837199872), clock 43, endpoint 206688360818 + 282429536481 z. -/
def route2129 : Chain :=
  ⟨⟨57934629072658, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57934629072658 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 6138994 (mod 8388608): B = 57934817816338 (mod 79164837199872), clock 43, endpoint 68896344728 + 94143178827 z. -/
def route2130 : Chain :=
  ⟨⟨57934817816338, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57934817816338 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 6139304 (mod 8388608): B = 57937743343378 (mod 79164837199872), clock 43, endpoint 620098413995 + 847288609443 z. -/
def route2131 : Chain :=
  ⟨⟨57937743343378, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57937743343378 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 6139359 (mod 8388608): B = 57938262388498 (mod 79164837199872), clock 43, endpoint 206701323086 + 282429536481 z. -/
def route2132 : Chain :=
  ⟨⟨57938262388498, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57938262388498 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 6139438 (mod 8388608): B = 57939007926034 (mod 79164837199872), clock 43, endpoint 206703982874 + 282429536481 z. -/
def route2133 : Chain :=
  ⟨⟨57939007926034, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57939007926034 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 6140519 (mod 8388608): B = 57949209521938 (mod 79164837199872), clock 43, endpoint 2552350349 + 3486784401 z. -/
def route2134 : Chain :=
  ⟨⟨57949209521938, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57949209521938 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 6140592 (mod 8388608): B = 57949898436370 (mod 79164837199872), clock 43, endpoint 620228508014 + 847288609443 z. -/
def route2135 : Chain :=
  ⟨⟨57949898436370, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57949898436370 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 6140871 (mod 8388608): B = 57952531410706 (mod 79164837199872), clock 43, endpoint 620256688319 + 847288609443 z. -/
def route2136 : Chain :=
  ⟨⟨57952531410706, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57952531410706 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 6141001 (mod 8388608): B = 57953758244626 (mod 79164837199872), clock 43, endpoint 22972956257 + 31381059609 z. -/
def route2137 : Chain :=
  ⟨⟨57953758244626, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57953758244626 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 6141172 (mod 8388608): B = 57955372003090 (mod 79164837199872), clock 43, endpoint 620287090724 + 847288609443 z. -/
def route2138 : Chain :=
  ⟨⟨57955372003090, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57955372003090 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 6141327 (mod 8388608): B = 57956834766610 (mod 79164837199872), clock 43, endpoint 68922527384 + 94143178827 z. -/
def route2139 : Chain :=
  ⟨⟨57956834766610, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57956834766610 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 6141465 (mod 8388608): B = 57958137098002 (mod 79164837199872), clock 43, endpoint 68924076122 + 94143178827 z. -/
def route2140 : Chain :=
  ⟨⟨57958137098002, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57958137098002 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 6141535 (mod 8388608): B = 57958797700882 (mod 79164837199872), clock 43, endpoint 22974953906 + 31381059609 z. -/
def route2141 : Chain :=
  ⟨⟨57958797700882, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57958797700882 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 6141776 (mod 8388608): B = 57961072062226 (mod 79164837199872), clock 43, endpoint 620348097548 + 847288609443 z. -/
def route2142 : Chain :=
  ⟨⟨57961072062226, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57961072062226 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 6141778 (mod 8388608): B = 57961090936594 (mod 79164837199872), clock 43, endpoint 68927588840 + 94143178827 z. -/
def route2143 : Chain :=
  ⟨⟨57961090936594, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57961090936594 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 6142107 (mod 8388608): B = 57964195770130 (mod 79164837199872), clock 43, endpoint 206793843365 + 282429536481 z. -/
def route2144 : Chain :=
  ⟨⟨57964195770130, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57964195770130 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 6142567 (mod 8388608): B = 57968536874770 (mod 79164837199872), clock 43, endpoint 206809330754 + 282429536481 z. -/
def route2145 : Chain :=
  ⟨⟨57968536874770, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57968536874770 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 6142753 (mod 8388608): B = 57970292190994 (mod 79164837199872), clock 43, endpoint 68938531013 + 94143178827 z. -/
def route2146 : Chain :=
  ⟨⟨57970292190994, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57970292190994 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 6143101 (mod 8388608): B = 57973576331026 (mod 79164837199872), clock 43, endpoint 68942436527 + 94143178827 z. -/
def route2147 : Chain :=
  ⟨⟨57973576331026, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57973576331026 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 6143137 (mod 8388608): B = 57973916069650 (mod 79164837199872), clock 43, endpoint 68942840546 + 94143178827 z. -/
def route2148 : Chain :=
  ⟨⟨57973916069650, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57973916069650 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 6143267 (mod 8388608): B = 57975142903570 (mod 79164837199872), clock 43, endpoint 206832898505 + 282429536481 z. -/
def route2149 : Chain :=
  ⟨⟨57975142903570, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57975142903570 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 6143360 (mod 8388608): B = 57976020561682 (mod 79164837199872), clock 43, endpoint 1861524266852 + 2541865828329 z. -/
def route2150 : Chain :=
  ⟨⟨57976020561682, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57976020561682 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 6143832 (mod 8388608): B = 57980474912530 (mod 79164837199872), clock 43, endpoint 68950640351 + 94143178827 z. -/
def route2151 : Chain :=
  ⟨⟨57980474912530, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57980474912530 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 6144161 (mod 8388608): B = 57983579746066 (mod 79164837199872), clock 43, endpoint 206862997898 + 282429536481 z. -/
def route2152 : Chain :=
  ⟨⟨57983579746066, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57983579746066 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 6145134 (mod 8388608): B = 57992762126098 (mod 79164837199872), clock 43, endpoint 620687271239 + 847288609443 z. -/
def route2153 : Chain :=
  ⟨⟨57992762126098, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57992762126098 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 6145503 (mod 8388608): B = 57996244446994 (mod 79164837199872), clock 43, endpoint 68969393552 + 94143178827 z. -/
def route2154 : Chain :=
  ⟨⟨57996244446994, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57996244446994 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 6145518 (mod 8388608): B = 57996386004754 (mod 79164837199872), clock 43, endpoint 1862178171104 + 2541865828329 z. -/
def route2155 : Chain :=
  ⟨⟨57996386004754, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57996386004754 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 6145610 (mod 8388608): B = 57997254225682 (mod 79164837199872), clock 43, endpoint 68970594386 + 94143178827 z. -/
def route2156 : Chain :=
  ⟨⟨57997254225682, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57997254225682 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 6146177 (mod 8388608): B = 58002605109010 (mod 79164837199872), clock 43, endpoint 68976957680 + 94143178827 z. -/
def route2157 : Chain :=
  ⟨⟨58002605109010, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58002605109010 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 6146427 (mod 8388608): B = 58004964405010 (mod 79164837199872), clock 43, endpoint 206939290094 + 282429536481 z. -/
def route2158 : Chain :=
  ⟨⟨58004964405010, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58004964405010 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 6146560 (mod 8388608): B = 58006219550482 (mod 79164837199872), clock 43, endpoint 620831303903 + 847288609443 z. -/
def route2159 : Chain :=
  ⟨⟨58006219550482, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58006219550482 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 6147058 (mod 8388608): B = 58010919268114 (mod 79164837199872), clock 43, endpoint 22995614972 + 31381059609 z. -/
def route2160 : Chain :=
  ⟨⟨58010919268114, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58010919268114 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 6147407 (mod 8388608): B = 58014212845330 (mod 79164837199872), clock 43, endpoint 7665640184 + 10460353203 z. -/
def route2161 : Chain :=
  ⟨⟨58014212845330, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58014212845330 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 6148009 (mod 8388608): B = 58019894030098 (mod 79164837199872), clock 43, endpoint 22999172582 + 31381059609 z. -/
def route2162 : Chain :=
  ⟨⟨58019894030098, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58019894030098 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 6148191 (mod 8388608): B = 58021611597586 (mod 79164837199872), clock 43, endpoint 68999560283 + 94143178827 z. -/
def route2163 : Chain :=
  ⟨⟨58021611597586, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58021611597586 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 6148591 (mod 8388608): B = 58025386471186 (mod 79164837199872), clock 43, endpoint 7667116598 + 10460353203 z. -/
def route2164 : Chain :=
  ⟨⟨58025386471186, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58025386471186 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 6149063 (mod 8388608): B = 58029840822034 (mod 79164837199872), clock 43, endpoint 621084118601 + 847288609443 z. -/
def route2165 : Chain :=
  ⟨⟨58029840822034, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58029840822034 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 6149385 (mod 8388608): B = 58032879595282 (mod 79164837199872), clock 43, endpoint 207038880704 + 282429536481 z. -/
def route2166 : Chain :=
  ⟨⟨58032879595282, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58032879595282 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 6149437 (mod 8388608): B = 58033370328850 (mod 79164837199872), clock 43, endpoint 69013543817 + 94143178827 z. -/
def route2167 : Chain :=
  ⟨⟨58033370328850, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58033370328850 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 6149499 (mod 8388608): B = 58033955434258 (mod 79164837199872), clock 43, endpoint 23004746543 + 31381059609 z. -/
def route2168 : Chain :=
  ⟨⟨58033955434258, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58033955434258 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 6149916 (mod 8388608): B = 58037890739986 (mod 79164837199872), clock 43, endpoint 207056758529 + 282429536481 z. -/
def route2169 : Chain :=
  ⟨⟨58037890739986, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58037890739986 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 6150123 (mod 8388608): B = 58039844237074 (mod 79164837199872), clock 43, endpoint 23007080873 + 31381059609 z. -/
def route2170 : Chain :=
  ⟨⟨58039844237074, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58039844237074 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 6150192 (mod 8388608): B = 58040495402770 (mod 79164837199872), clock 43, endpoint 621198152876 + 847288609443 z. -/
def route2171 : Chain :=
  ⟨⟨58040495402770, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58040495402770 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 6150703 (mod 8388608): B = 58045317803794 (mod 79164837199872), clock 43, endpoint 69027751808 + 94143178827 z. -/
def route2172 : Chain :=
  ⟨⟨58045317803794, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58045317803794 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 6151005 (mod 8388608): B = 58048167833362 (mod 79164837199872), clock 43, endpoint 69031141076 + 94143178827 z. -/
def route2173 : Chain :=
  ⟨⟨58048167833362, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58048167833362 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 6151158 (mod 8388608): B = 58049611722514 (mod 79164837199872), clock 43, endpoint 207098574464 + 282429536481 z. -/
def route2174 : Chain :=
  ⟨⟨58049611722514, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58049611722514 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 6151890 (mod 8388608): B = 58056519741202 (mod 79164837199872), clock 43, endpoint 207123219605 + 282429536481 z. -/
def route2175 : Chain :=
  ⟨⟨58056519741202, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58056519741202 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 6152068 (mod 8388608): B = 58058199559954 (mod 79164837199872), clock 43, endpoint 621387637643 + 847288609443 z. -/
def route2176 : Chain :=
  ⟨⟨58058199559954, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58058199559954 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 6152106 (mod 8388608): B = 58058558172946 (mod 79164837199872), clock 43, endpoint 23014499105 + 31381059609 z. -/
def route2177 : Chain :=
  ⟨⟨58058558172946, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58058558172946 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 6152153 (mod 8388608): B = 58059001720594 (mod 79164837199872), clock 43, endpoint 23014674929 + 31381059609 z. -/
def route2178 : Chain :=
  ⟨⟨58059001720594, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58059001720594 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 6152318 (mod 8388608): B = 58060558855954 (mod 79164837199872), clock 43, endpoint 207137629604 + 282429536481 z. -/
def route2179 : Chain :=
  ⟨⟨58060558855954, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58060558855954 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 6152362 (mod 8388608): B = 58060974092050 (mod 79164837199872), clock 43, endpoint 69046370336 + 94143178827 z. -/
def route2180 : Chain :=
  ⟨⟨58060974092050, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58060974092050 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 6152674 (mod 8388608): B = 58063918493458 (mod 79164837199872), clock 43, endpoint 69049871831 + 94143178827 z. -/
def route2181 : Chain :=
  ⟨⟨58063918493458, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58063918493458 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 6153182 (mod 8388608): B = 58068712582930 (mod 79164837199872), clock 43, endpoint 621500156849 + 847288609443 z. -/
def route2182 : Chain :=
  ⟨⟨58068712582930, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58068712582930 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 6153255 (mod 8388608): B = 58069401497362 (mod 79164837199872), clock 43, endpoint 23018797415 + 31381059609 z. -/
def route2183 : Chain :=
  ⟨⟨58069401497362, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58069401497362 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 6153266 (mod 8388608): B = 58069505306386 (mod 79164837199872), clock 43, endpoint 69056515694 + 94143178827 z. -/
def route2184 : Chain :=
  ⟨⟨58069505306386, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58069505306386 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 6153405 (mod 8388608): B = 58070817074962 (mod 79164837199872), clock 43, endpoint 621522680897 + 847288609443 z. -/
def route2185 : Chain :=
  ⟨⟨58070817074962, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58070817074962 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 6153838 (mod 8388608): B = 58074903375634 (mod 79164837199872), clock 43, endpoint 207188805305 + 282429536481 z. -/
def route2186 : Chain :=
  ⟨⟨58074903375634, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58074903375634 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 6154242 (mod 8388608): B = 58078715997970 (mod 79164837199872), clock 43, endpoint 69067469090 + 94143178827 z. -/
def route2187 : Chain :=
  ⟨⟨58078715997970, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58078715997970 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 6154372 (mod 8388608): B = 58079942831890 (mod 79164837199872), clock 43, endpoint 207206784137 + 282429536481 z. -/
def route2188 : Chain :=
  ⟨⟨58079942831890, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58079942831890 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 6154624 (mod 8388608): B = 58082321002258 (mod 79164837199872), clock 43, endpoint 69071756177 + 94143178827 z. -/
def route2189 : Chain :=
  ⟨⟨58082321002258, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58082321002258 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 6154722 (mod 8388608): B = 58083245846290 (mod 79164837199872), clock 43, endpoint 23024285336 + 31381059609 z. -/
def route2190 : Chain :=
  ⟨⟨58083245846290, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58083245846290 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 6154939 (mod 8388608): B = 58085293715218 (mod 79164837199872), clock 43, endpoint 69075291341 + 94143178827 z. -/
def route2191 : Chain :=
  ⟨⟨58085293715218, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58085293715218 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 6155139 (mod 8388608): B = 58087181152018 (mod 79164837199872), clock 43, endpoint 621697822994 + 847288609443 z. -/
def route2192 : Chain :=
  ⟨⟨58087181152018, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58087181152018 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 6155248 (mod 8388608): B = 58088209805074 (mod 79164837199872), clock 43, endpoint 621708832505 + 847288609443 z. -/
def route2193 : Chain :=
  ⟨⟨58088209805074, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58088209805074 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 6155598 (mod 8388608): B = 58091512819474 (mod 79164837199872), clock 43, endpoint 69082687127 + 94143178827 z. -/
def route2194 : Chain :=
  ⟨⟨58091512819474, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58091512819474 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 6155730 (mod 8388608): B = 58092758527762 (mod 79164837199872), clock 43, endpoint 207252505586 + 282429536481 z. -/
def route2195 : Chain :=
  ⟨⟨58092758527762, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58092758527762 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 6156008 (mod 8388608): B = 58095382064914 (mod 79164837199872), clock 43, endpoint 207261865352 + 282429536481 z. -/
def route2196 : Chain :=
  ⟨⟨58095382064914, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58095382064914 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 6156016 (mod 8388608): B = 58095457562386 (mod 79164837199872), clock 43, endpoint 69087378233 + 94143178827 z. -/
def route2197 : Chain :=
  ⟨⟨58095457562386, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58095457562386 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 6156287 (mod 8388608): B = 58098015039250 (mod 79164837199872), clock 43, endpoint 207271258787 + 282429536481 z. -/
def route2198 : Chain :=
  ⟨⟨58098015039250, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58098015039250 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 6157095 (mod 8388608): B = 58105640283922 (mod 79164837199872), clock 43, endpoint 69099487571 + 94143178827 z. -/
def route2199 : Chain :=
  ⟨⟨58105640283922, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58105640283922 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 6157223 (mod 8388608): B = 58106848243474 (mod 79164837199872), clock 43, endpoint 7677880454 + 10460353203 z. -/
def route2200 : Chain :=
  ⟨⟨58106848243474, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58106848243474 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 6157261 (mod 8388608): B = 58107206856466 (mod 79164837199872), clock 43, endpoint 7677927839 + 10460353203 z. -/
def route2201 : Chain :=
  ⟨⟨58107206856466, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58107206856466 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 6157470 (mod 8388608): B = 58109179227922 (mod 79164837199872), clock 43, endpoint 207311088296 + 282429536481 z. -/
def route2202 : Chain :=
  ⟨⟨58109179227922, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58109179227922 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 6157505 (mod 8388608): B = 58109509529362 (mod 79164837199872), clock 43, endpoint 207312266684 + 282429536481 z. -/
def route2203 : Chain :=
  ⟨⟨58109509529362, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58109509529362 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 6157687 (mod 8388608): B = 58111227096850 (mod 79164837199872), clock 43, endpoint 69106131434 + 94143178827 z. -/
def route2204 : Chain :=
  ⟨⟨58111227096850, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58111227096850 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 6157711 (mod 8388608): B = 58111453589266 (mod 79164837199872), clock 43, endpoint 23035466927 + 31381059609 z. -/
def route2205 : Chain :=
  ⟨⟨58111453589266, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58111453589266 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 6157757 (mod 8388608): B = 58111887699730 (mod 79164837199872), clock 43, endpoint 69106917026 + 94143178827 z. -/
def route2206 : Chain :=
  ⟨⟨58111887699730, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58111887699730 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 6158176 (mod 8388608): B = 58115841879826 (mod 79164837199872), clock 43, endpoint 69111619355 + 94143178827 z. -/
def route2207 : Chain :=
  ⟨⟨58115841879826, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58115841879826 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 6158625 (mod 8388608): B = 58120079175442 (mod 79164837199872), clock 43, endpoint 622049925287 + 847288609443 z. -/
def route2208 : Chain :=
  ⟨⟨58120079175442, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58120079175442 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 6158967 (mod 8388608): B = 58123306692370 (mod 79164837199872), clock 43, endpoint 207361489628 + 282429536481 z. -/
def route2209 : Chain :=
  ⟨⟨58123306692370, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58123306692370 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 6159209 (mod 8388608): B = 58125590490898 (mod 79164837199872), clock 43, endpoint 7680356939 + 10460353203 z. -/
def route2210 : Chain :=
  ⟨⟨58125590490898, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58125590490898 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 6159350 (mod 8388608): B = 58126921133842 (mod 79164837199872), clock 43, endpoint 207374384558 + 282429536481 z. -/
def route2211 : Chain :=
  ⟨⟨58126921133842, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58126921133842 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 6159358 (mod 8388608): B = 58126996631314 (mod 79164837199872), clock 43, endpoint 69124884635 + 94143178827 z. -/
def route2212 : Chain :=
  ⟨⟨58126996631314, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58126996631314 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 6159651 (mod 8388608): B = 58129761726226 (mod 79164837199872), clock 43, endpoint 1866460668239 + 2541865828329 z. -/
def route2213 : Chain :=
  ⟨⟨58129761726226, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58129761726226 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 6159687 (mod 8388608): B = 58130101464850 (mod 79164837199872), clock 43, endpoint 207385730750 + 282429536481 z. -/
def route2214 : Chain :=
  ⟨⟨58130101464850, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58130101464850 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 6159850 (mod 8388608): B = 58131639725842 (mod 79164837199872), clock 43, endpoint 69130406225 + 94143178827 z. -/
def route2215 : Chain :=
  ⟨⟨58131639725842, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58131639725842 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 6160019 (mod 8388608): B = 58133234609938 (mod 79164837199872), clock 43, endpoint 69132302867 + 94143178827 z. -/
def route2216 : Chain :=
  ⟨⟨58133234609938, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58133234609938 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 6160221 (mod 8388608): B = 58135140921106 (mod 79164837199872), clock 43, endpoint 207403709582 + 282429536481 z. -/
def route2217 : Chain :=
  ⟨⟨58135140921106, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58135140921106 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 6160366 (mod 8388608): B = 58136509312786 (mod 79164837199872), clock 43, endpoint 622225774424 + 847288609443 z. -/
def route2218 : Chain :=
  ⟨⟨58136509312786, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58136509312786 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 6160985 (mod 8388608): B = 58142350929682 (mod 79164837199872), clock 43, endpoint 7682571560 + 10460353203 z. -/
def route2219 : Chain :=
  ⟨⟨58142350929682, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58142350929682 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 6161374 (mod 8388608): B = 58146021994258 (mod 79164837199872), clock 43, endpoint 5600948284181 + 7625597484987 z. -/
def route2220 : Chain :=
  ⟨⟨58146021994258, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58146021994258 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 6161903 (mod 8388608): B = 58151014264594 (mod 79164837199872), clock 43, endpoint 69153446513 + 94143178827 z. -/
def route2221 : Chain :=
  ⟨⟨58151014264594, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58151014264594 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 6162403 (mod 8388608): B = 58155732856594 (mod 79164837199872), clock 43, endpoint 207477173648 + 282429536481 z. -/
def route2222 : Chain :=
  ⟨⟨58155732856594, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58155732856594 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 6162608 (mod 8388608): B = 58157667479314 (mod 79164837199872), clock 43, endpoint 622452226898 + 847288609443 z. -/
def route2223 : Chain :=
  ⟨⟨58157667479314, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58157667479314 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 6163187 (mod 8388608): B = 58163131608850 (mod 79164837199872), clock 43, endpoint 69167856512 + 94143178827 z. -/
def route2224 : Chain :=
  ⟨⟨58163131608850, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58163131608850 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 6163450 (mod 8388608): B = 58165613588242 (mod 79164837199872), clock 43, endpoint 207512424281 + 282429536481 z. -/
def route2225 : Chain :=
  ⟨⟨58165613588242, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58165613588242 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 6163946 (mod 8388608): B = 58170294431506 (mod 79164837199872), clock 43, endpoint 23058791525 + 31381059609 z. -/
def route2226 : Chain :=
  ⟨⟨58170294431506, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58170294431506 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 6164233 (mod 8388608): B = 58173002903314 (mod 79164837199872), clock 43, endpoint 69179595500 + 94143178827 z. -/
def route2227 : Chain :=
  ⟨⟨58173002903314, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58173002903314 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 6164456 (mod 8388608): B = 58175107395346 (mod 79164837199872), clock 43, endpoint 207546294512 + 282429536481 z. -/
def route2228 : Chain :=
  ⟨⟨58175107395346, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58175107395346 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 6164502 (mod 8388608): B = 58175541505810 (mod 79164837199872), clock 43, endpoint 207547843250 + 282429536481 z. -/
def route2229 : Chain :=
  ⟨⟨58175541505810, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58175541505810 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 6164509 (mod 8388608): B = 58175607566098 (mod 79164837199872), clock 43, endpoint 23060897660 + 31381059609 z. -/
def route2230 : Chain :=
  ⟨⟨58175607566098, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58175607566098 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 6164705 (mod 8388608): B = 58177457254162 (mod 79164837199872), clock 43, endpoint 622664033699 + 847288609443 z. -/
def route2231 : Chain :=
  ⟨⟨58177457254162, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58177457254162 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 6164819 (mod 8388608): B = 58178533093138 (mod 79164837199872), clock 43, endpoint 207558516077 + 282429536481 z. -/
def route2232 : Chain :=
  ⟨⟨58178533093138, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58178533093138 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 6165327 (mod 8388608): B = 58183327182610 (mod 79164837199872), clock 43, endpoint 207575619536 + 282429536481 z. -/
def route2233 : Chain :=
  ⟨⟨58183327182610, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58183327182610 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 6165745 (mod 8388608): B = 58187271925522 (mod 79164837199872), clock 43, endpoint 207589692854 + 282429536481 z. -/
def route2234 : Chain :=
  ⟨⟨58187271925522, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58187271925522 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 6165807 (mod 8388608): B = 58187857030930 (mod 79164837199872), clock 43, endpoint 23065753367 + 31381059609 z. -/
def route2235 : Chain :=
  ⟨⟨58187857030930, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58187857030930 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 6166031 (mod 8388608): B = 58189970960146 (mod 79164837199872), clock 43, endpoint 23066591330 + 31381059609 z. -/
def route2236 : Chain :=
  ⟨⟨58189970960146, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58189970960146 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 6166160 (mod 8388608): B = 58191188356882 (mod 79164837199872), clock 43, endpoint 622810995497 + 847288609443 z. -/
def route2237 : Chain :=
  ⟨⟨58191188356882, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58191188356882 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 6166623 (mod 8388608): B = 58195557773074 (mod 79164837199872), clock 43, endpoint 23068805951 + 31381059609 z. -/
def route2238 : Chain :=
  ⟨⟨58195557773074, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58195557773074 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 6166654 (mod 8388608): B = 58195850325778 (mod 79164837199872), clock 43, endpoint 622860891806 + 847288609443 z. -/
def route2239 : Chain :=
  ⟨⟨58195850325778, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58195850325778 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 6166906 (mod 8388608): B = 58198228496146 (mod 79164837199872), clock 43, endpoint 23069864630 + 31381059609 z. -/
def route2240 : Chain :=
  ⟨⟨58198228496146, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58198228496146 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 6166939 (mod 8388608): B = 58198539923218 (mod 79164837199872), clock 43, endpoint 207629892713 + 282429536481 z. -/
def route2241 : Chain :=
  ⟨⟨58198539923218, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58198539923218 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 6167415 (mod 8388608): B = 58203032022802 (mod 79164837199872), clock 43, endpoint 207645918788 + 282429536481 z. -/
def route2242 : Chain :=
  ⟨⟨58203032022802, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58203032022802 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 6167492 (mod 8388608): B = 58203758685970 (mod 79164837199872), clock 43, endpoint 23072056805 + 31381059609 z. -/
def route2243 : Chain :=
  ⟨⟨58203758685970, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58203758685970 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 6167807 (mod 8388608): B = 58206731398930 (mod 79164837199872), clock 43, endpoint 23073235193 + 31381059609 z. -/
def route2244 : Chain :=
  ⟨⟨58206731398930, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58206731398930 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 6167890 (mod 8388608): B = 58207514685202 (mod 79164837199872), clock 43, endpoint 69220637066 + 94143178827 z. -/
def route2245 : Chain :=
  ⟨⟨58207514685202, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58207514685202 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 6168215 (mod 8388608): B = 58210581770002 (mod 79164837199872), clock 43, endpoint 1869055680305 + 2541865828329 z. -/
def route2246 : Chain :=
  ⟨⟨58210581770002, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58210581770002 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 6168302 (mod 8388608): B = 58211402805010 (mod 79164837199872), clock 43, endpoint 623027347508 + 847288609443 z. -/
def route2247 : Chain :=
  ⟨⟨58211402805010, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58211402805010 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 6168329 (mod 8388608): B = 58211657608978 (mod 79164837199872), clock 43, endpoint 23075187950 + 31381059609 z. -/
def route2248 : Chain :=
  ⟨⟨58211657608978, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58211657608978 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 6168482 (mod 8388608): B = 58213101498130 (mod 79164837199872), clock 43, endpoint 69227280929 + 94143178827 z. -/
def route2249 : Chain :=
  ⟨⟨58213101498130, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58213101498130 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 6168575 (mod 8388608): B = 58213979156242 (mod 79164837199872), clock 43, endpoint 207684973928 + 282429536481 z. -/
def route2250 : Chain :=
  ⟨⟨58213979156242, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58213979156242 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 6168610 (mod 8388608): B = 58214309457682 (mod 79164837199872), clock 43, endpoint 207686152316 + 282429536481 z. -/
def route2251 : Chain :=
  ⟨⟨58214309457682, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58214309457682 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 6168636 (mod 8388608): B = 58214554824466 (mod 79164837199872), clock 43, endpoint 1869183249203 + 2541865828329 z. -/
def route2252 : Chain :=
  ⟨⟨58214554824466, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58214554824466 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 6168781 (mod 8388608): B = 58215923216146 (mod 79164837199872), clock 43, endpoint 23076878843 + 31381059609 z. -/
def route2253 : Chain :=
  ⟨⟨58215923216146, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58215923216146 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 6169121 (mod 8388608): B = 58219131858706 (mod 79164837199872), clock 43, endpoint 207703356779 + 282429536481 z. -/
def route2254 : Chain :=
  ⟨⟨58219131858706, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58219131858706 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 6169404 (mod 8388608): B = 58221802581778 (mod 79164837199872), clock 43, endpoint 623138654657 + 847288609443 z. -/
def route2255 : Chain :=
  ⟨⟨58221802581778, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58221802581778 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 6169924 (mod 8388608): B = 58226709917458 (mod 79164837199872), clock 43, endpoint 1869573531260 + 2541865828329 z. -/
def route2256 : Chain :=
  ⟨⟨58226709917458, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58226709917458 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 6169992 (mod 8388608): B = 58227351645970 (mod 79164837199872), clock 43, endpoint 623198045405 + 847288609443 z. -/
def route2257 : Chain :=
  ⟨⟨58227351645970, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58227351645970 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 6170166 (mod 8388608): B = 58228993715986 (mod 79164837199872), clock 43, endpoint 207738540074 + 282429536481 z. -/
def route2258 : Chain :=
  ⟨⟨58228993715986, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58228993715986 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 6170642 (mod 8388608): B = 58233485815570 (mod 79164837199872), clock 43, endpoint 623263698443 + 847288609443 z. -/
def route2259 : Chain :=
  ⟨⟨58233485815570, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58233485815570 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 6170793 (mod 8388608): B = 58234910830354 (mod 79164837199872), clock 43, endpoint 1869836850461 + 2541865828329 z. -/
def route2260 : Chain :=
  ⟨⟨58234910830354, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58234910830354 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 6170863 (mod 8388608): B = 58235571433234 (mod 79164837199872), clock 43, endpoint 207762006827 + 282429536481 z. -/
def route2261 : Chain :=
  ⟨⟨58235571433234, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58235571433234 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 6171012 (mod 8388608): B = 58236977573650 (mod 79164837199872), clock 43, endpoint 207767023391 + 282429536481 z. -/
def route2262 : Chain :=
  ⟨⟨58236977573650, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58236977573650 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 6171050 (mod 8388608): B = 58237336186642 (mod 79164837199872), clock 43, endpoint 23085366977 + 31381059609 z. -/
def route2263 : Chain :=
  ⟨⟨58237336186642, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58237336186642 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 6171102 (mod 8388608): B = 58237826920210 (mod 79164837199872), clock 43, endpoint 623310160592 + 847288609443 z. -/
def route2264 : Chain :=
  ⟨⟨58237826920210, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58237826920210 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 6171149 (mod 8388608): B = 58238270467858 (mod 79164837199872), clock 43, endpoint 23085737327 + 31381059609 z. -/
def route2265 : Chain :=
  ⟨⟨58238270467858, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58238270467858 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 6171471 (mod 8388608): B = 58241309241106 (mod 79164837199872), clock 43, endpoint 623347431320 + 847288609443 z. -/
def route2266 : Chain :=
  ⟨⟨58241309241106, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58241309241106 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 6172082 (mod 8388608): B = 58247075360530 (mod 79164837199872), clock 43, endpoint 207803048393 + 282429536481 z. -/
def route2267 : Chain :=
  ⟨⟨58247075360530, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58247075360530 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 6172392 (mod 8388608): B = 58250000887570 (mod 79164837199872), clock 43, endpoint 1870321369862 + 2541865828329 z. -/
def route2268 : Chain :=
  ⟨⟨58250000887570, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58250000887570 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 6172564 (mod 8388608): B = 58251624083218 (mod 79164837199872), clock 43, endpoint 623457829424 + 847288609443 z. -/
def route2269 : Chain :=
  ⟨⟨58251624083218, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58251624083218 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 6172648 (mod 8388608): B = 58252416806674 (mod 79164837199872), clock 43, endpoint 207822104606 + 282429536481 z. -/
def route2270 : Chain :=
  ⟨⟨58252416806674, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58252416806674 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 6172740 (mod 8388608): B = 58253285027602 (mod 79164837199872), clock 43, endpoint 1870426818740 + 2541865828329 z. -/
def route2271 : Chain :=
  ⟨⟨58253285027602, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58253285027602 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 6172750 (mod 8388608): B = 58253379399442 (mod 79164837199872), clock 43, endpoint 23091726530 + 31381059609 z. -/
def route2272 : Chain :=
  ⟨⟨58253379399442, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58253379399442 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 6172795 (mod 8388608): B = 58253804072722 (mod 79164837199872), clock 43, endpoint 69275684612 + 94143178827 z. -/
def route2273 : Chain :=
  ⟨⟨58253804072722, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58253804072722 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 6172903 (mod 8388608): B = 58254823288594 (mod 79164837199872), clock 43, endpoint 69276896669 + 94143178827 z. -/
def route2274 : Chain :=
  ⟨⟨58254823288594, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58254823288594 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 6173021 (mod 8388608): B = 58255936876306 (mod 79164837199872), clock 43, endpoint 207834662855 + 282429536481 z. -/
def route2275 : Chain :=
  ⟨⟨58255936876306, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58255936876306 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 6173351 (mod 8388608): B = 58259051147026 (mod 79164837199872), clock 43, endpoint 23093974820 + 31381059609 z. -/
def route2276 : Chain :=
  ⟨⟨58259051147026, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58259051147026 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 6173359 (mod 8388608): B = 58259126644498 (mod 79164837199872), clock 43, endpoint 7698001583 + 10460353203 z. -/
def route2277 : Chain :=
  ⟨⟨58259126644498, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58259126644498 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23K
