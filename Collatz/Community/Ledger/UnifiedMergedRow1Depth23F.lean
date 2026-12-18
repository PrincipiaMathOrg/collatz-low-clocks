import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 F: 1796 of 32315 merged classes

Row (2,1) is `B = 82 + 1152 n` (mali's V J map n-70e7a5cbda).
Depth <= 22 merged classes were formalized separately
(UnifiedMergedRow1Depth22 n-a49c92b707 and earlier batches);
these are the minimal equal-clock merged classes at depth 23,
excluding largest subclasses. Residues n mod 8388608 begin
120, 679, 831, 1406, ...
(full list in summary.json of the generating work directory).
Arms `B` and `9B-1` meet at equal clock 30, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 32315/8388608 of row parameter,
pairwise disjoint, disjoint from depth <= 22 classes and from mali's
largest paid row-1 class `n = 121 (mod 512)` (32 excluded
largest subclasses). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow1Depth23F
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 2302341 (mod 8388608): B = 2652296914 (mod 9663676416), clock 30, endpoint 106331600 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨2652296914, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652296914 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 2302835 (mod 8388608): B = 2652866002 (mod 9663676416), clock 30, endpoint 106354415 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨2652866002, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652866002 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 2302949 (mod 8388608): B = 2652997330 (mod 9663676416), clock 30, endpoint 106359680 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨2652997330, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652997330 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2303253 (mod 8388608): B = 2653347538 (mod 9663676416), clock 30, endpoint 106373720 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨2653347538, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2653347538 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2303321 (mod 8388608): B = 2653425874 (mod 9663676416), clock 30, endpoint 106376861 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨2653425874, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2653425874 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2303418 (mod 8388608): B = 2653537618 (mod 9663676416), clock 30, endpoint 2872296170 + 10460353203 z. -/
def route5 : Chain :=
  ⟨⟨2653537618, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2653537618 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2303998 (mod 8388608): B = 2654205778 (mod 9663676416), clock 30, endpoint 106408127 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨2654205778, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2654205778 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2304063 (mod 8388608): B = 2654280658 (mod 9663676416), clock 30, endpoint 319233386 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨2654280658, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2654280658 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2304101 (mod 8388608): B = 2654324434 (mod 9663676416), clock 30, endpoint 319238651 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨2654324434, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2654324434 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2304777 (mod 8388608): B = 2655103186 (mod 9663676416), clock 30, endpoint 319332314 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨2655103186, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2655103186 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2305138 (mod 8388608): B = 2655519058 (mod 9663676416), clock 30, endpoint 106460777 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨2655519058, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2655519058 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2305460 (mod 8388608): B = 2655890002 (mod 9663676416), clock 30, endpoint 11830628 + 43046721 z. -/
def route11 : Chain :=
  ⟨⟨2655890002, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2655890002 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2305677 (mod 8388608): B = 2656139986 (mod 9663676416), clock 30, endpoint 106485671 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨2656139986, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2656139986 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2305834 (mod 8388608): B = 2656320850 (mod 9663676416), clock 30, endpoint 319478762 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨2656320850, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2656320850 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2306033 (mod 8388608): B = 2656550098 (mod 9663676416), clock 30, endpoint 958519001 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨2656550098, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2656550098 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2306071 (mod 8388608): B = 2656593874 (mod 9663676416), clock 30, endpoint 958534796 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨2656593874, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2656593874 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2306159 (mod 8388608): B = 2656695250 (mod 9663676416), clock 30, endpoint 35502644 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨2656695250, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2656695250 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2306181 (mod 8388608): B = 2656720594 (mod 9663676416), clock 30, endpoint 319526840 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨2656720594, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2656720594 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2306926 (mod 8388608): B = 2657578834 (mod 9663676416), clock 30, endpoint 319630061 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨2657578834, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2657578834 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2306995 (mod 8388608): B = 2657658322 (mod 9663676416), clock 30, endpoint 35515514 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨2657658322, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2657658322 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2307014 (mod 8388608): B = 2657680210 (mod 9663676416), clock 30, endpoint 106547420 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨2657680210, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2657680210 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2307202 (mod 8388608): B = 2657896786 (mod 9663676416), clock 30, endpoint 319668302 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨2657896786, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2657896786 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2307304 (mod 8388608): B = 2658014290 (mod 9663676416), clock 30, endpoint 106560812 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨2658014290, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2658014290 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2308146 (mod 8388608): B = 2658984274 (mod 9663676416), clock 30, endpoint 959397284 + 3486784401 z. -/
def route23 : Chain :=
  ⟨⟨2658984274, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2658984274 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2308254 (mod 8388608): B = 2659108690 (mod 9663676416), clock 30, endpoint 106604687 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨2659108690, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2659108690 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2308342 (mod 8388608): B = 2659210066 (mod 9663676416), clock 30, endpoint 319826252 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨2659210066, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2659210066 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2308414 (mod 8388608): B = 2659293010 (mod 9663676416), clock 30, endpoint 106612076 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨2659293010, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2659293010 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2308593 (mod 8388608): B = 2659499218 (mod 9663676416), clock 30, endpoint 319861028 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨2659499218, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2659499218 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 2308902 (mod 8388608): B = 2659855186 (mod 9663676416), clock 30, endpoint 35544872 + 129140163 z. -/
def route28 : Chain :=
  ⟨⟨2659855186, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2659855186 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 2309478 (mod 8388608): B = 2660518738 (mod 9663676416), clock 30, endpoint 106661216 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨2660518738, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2660518738 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 2309528 (mod 8388608): B = 2660576338 (mod 9663676416), clock 30, endpoint 319990574 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨2660576338, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2660576338 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 2309543 (mod 8388608): B = 2660593618 (mod 9663676416), clock 30, endpoint 319992653 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨2660593618, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2660593618 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 2310660 (mod 8388608): B = 2661880402 (mod 9663676416), clock 30, endpoint 320147417 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨2661880402, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2661880402 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 2311608 (mod 8388608): B = 2662972498 (mod 9663676416), clock 30, endpoint 320278763 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨2662972498, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2662972498 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 2311831 (mod 8388608): B = 2663229394 (mod 9663676416), clock 30, endpoint 25945082480 + 94143178827 z. -/
def route34 : Chain :=
  ⟨⟨2663229394, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2663229394 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 2312330 (mod 8388608): B = 2663804242 (mod 9663676416), clock 30, endpoint 320378798 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨2663804242, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2663804242 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 2312365 (mod 8388608): B = 2663844562 (mod 9663676416), clock 30, endpoint 106794551 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨2663844562, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2663844562 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 2312654 (mod 8388608): B = 2664177490 (mod 9663676416), clock 30, endpoint 961271066 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨2664177490, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2664177490 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 2312743 (mod 8388608): B = 2664280018 (mod 9663676416), clock 30, endpoint 2883924182 + 10460353203 z. -/
def route38 : Chain :=
  ⟨⟨2664280018, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2664280018 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 2312871 (mod 8388608): B = 2664427474 (mod 9663676416), clock 30, endpoint 961361264 + 3486784401 z. -/
def route39 : Chain :=
  ⟨⟨2664427474, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2664427474 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 2312990 (mod 8388608): B = 2664564562 (mod 9663676416), clock 30, endpoint 961410728 + 3486784401 z. -/
def route40 : Chain :=
  ⟨⟨2664564562, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2664564562 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 2313042 (mod 8388608): B = 2664624466 (mod 9663676416), clock 30, endpoint 106825817 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨2664624466, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2664624466 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 2313218 (mod 8388608): B = 2664827218 (mod 9663676416), clock 30, endpoint 961505498 + 3486784401 z. -/
def route42 : Chain :=
  ⟨⟨2664827218, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2664827218 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 2313232 (mod 8388608): B = 2664843346 (mod 9663676416), clock 30, endpoint 320503772 + 1162261467 z. -/
def route43 : Chain :=
  ⟨⟨2664843346, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2664843346 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 2313474 (mod 8388608): B = 2665122130 (mod 9663676416), clock 30, endpoint 961611905 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨2665122130, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2665122130 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 2313552 (mod 8388608): B = 2665211986 (mod 9663676416), clock 30, endpoint 106849370 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨2665211986, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2665211986 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 2313560 (mod 8388608): B = 2665221202 (mod 9663676416), clock 30, endpoint 961647653 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨2665221202, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2665221202 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 2313664 (mod 8388608): B = 2665341010 (mod 9663676416), clock 30, endpoint 961690880 + 3486784401 z. -/
def route47 : Chain :=
  ⟨⟨2665341010, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2665341010 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 2313778 (mod 8388608): B = 2665472338 (mod 9663676416), clock 30, endpoint 961738265 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨2665472338, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2665472338 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 2313940 (mod 8388608): B = 2665658962 (mod 9663676416), clock 30, endpoint 961805603 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨2665658962, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2665658962 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 2314289 (mod 8388608): B = 2666061010 (mod 9663676416), clock 30, endpoint 106883408 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨2666061010, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2666061010 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 2315391 (mod 8388608): B = 2667330514 (mod 9663676416), clock 30, endpoint 106934303 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨2667330514, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2667330514 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 2315583 (mod 8388608): B = 2667551698 (mod 9663676416), clock 30, endpoint 320829509 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨2667551698, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2667551698 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 2315733 (mod 8388608): B = 2667724498 (mod 9663676416), clock 30, endpoint 106950098 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨2667724498, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2667724498 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 2315941 (mod 8388608): B = 2667964114 (mod 9663676416), clock 30, endpoint 11884412 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨2667964114, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2667964114 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 2316077 (mod 8388608): B = 2668120786 (mod 9663676416), clock 30, endpoint 35655329 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨2668120786, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668120786 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 2316084 (mod 8388608): B = 2668128850 (mod 9663676416), clock 30, endpoint 35655437 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨2668128850, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668128850 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 2316272 (mod 8388608): B = 2668345426 (mod 9663676416), clock 30, endpoint 320924972 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨2668345426, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668345426 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 2316543 (mod 8388608): B = 2668657618 (mod 9663676416), clock 30, endpoint 320962520 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨2668657618, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668657618 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 2316645 (mod 8388608): B = 2668775122 (mod 9663676416), clock 30, endpoint 106992218 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨2668775122, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668775122 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 2316657 (mod 8388608): B = 2668788946 (mod 9663676416), clock 30, endpoint 320978315 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨2668788946, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668788946 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 2316735 (mod 8388608): B = 2668878802 (mod 9663676416), clock 30, endpoint 320989121 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨2668878802, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668878802 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 2317364 (mod 8388608): B = 2669603410 (mod 9663676416), clock 30, endpoint 321076271 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨2669603410, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2669603410 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 2317395 (mod 8388608): B = 2669639122 (mod 9663676416), clock 30, endpoint 107026859 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨2669639122, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2669639122 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 2317517 (mod 8388608): B = 2669779666 (mod 9663676416), clock 30, endpoint 107032490 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨2669779666, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2669779666 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 2318082 (mod 8388608): B = 2670430546 (mod 9663676416), clock 30, endpoint 107058584 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨2670430546, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2670430546 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 2319538 (mod 8388608): B = 2672107858 (mod 9663676416), clock 30, endpoint 2892397349 + 10460353203 z. -/
def route66 : Chain :=
  ⟨⟨2672107858, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2672107858 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 2319553 (mod 8388608): B = 2672125138 (mod 9663676416), clock 30, endpoint 321379562 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨2672125138, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2672125138 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 2319845 (mod 8388608): B = 2672461522 (mod 9663676416), clock 30, endpoint 107140007 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨2672461522, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2672461522 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 2320951 (mod 8388608): B = 2673735634 (mod 9663676416), clock 30, endpoint 321573260 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨2673735634, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2673735634 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 2321755 (mod 8388608): B = 2674661842 (mod 9663676416), clock 30, endpoint 11914247 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨2674661842, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2674661842 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 2321791 (mod 8388608): B = 2674703314 (mod 9663676416), clock 30, endpoint 35743295 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨2674703314, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2674703314 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 2321799 (mod 8388608): B = 2674712530 (mod 9663676416), clock 30, endpoint 8685650270 + 31381059609 z. -/
def route72 : Chain :=
  ⟨⟨2674712530, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2674712530 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 2321875 (mod 8388608): B = 2674800082 (mod 9663676416), clock 30, endpoint 965103842 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨2674800082, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2674800082 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 2322148 (mod 8388608): B = 2675114578 (mod 9663676416), clock 30, endpoint 107246369 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨2675114578, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2675114578 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 2322338 (mod 8388608): B = 2675333458 (mod 9663676416), clock 30, endpoint 107255144 + 387420489 z. -/
def route75 : Chain :=
  ⟨⟨2675333458, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2675333458 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 2322371 (mod 8388608): B = 2675371474 (mod 9663676416), clock 30, endpoint 35752223 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨2675371474, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2675371474 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 2322779 (mod 8388608): B = 2675841490 (mod 9663676416), clock 30, endpoint 107275511 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨2675841490, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2675841490 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 2323055 (mod 8388608): B = 2676159442 (mod 9663676416), clock 30, endpoint 35762753 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨2676159442, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676159442 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 2323266 (mod 8388608): B = 2676402514 (mod 9663676416), clock 30, endpoint 965682020 + 3486784401 z. -/
def route79 : Chain :=
  ⟨⟨2676402514, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676402514 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 2323427 (mod 8388608): B = 2676587986 (mod 9663676416), clock 30, endpoint 3974276 + 14348907 z. -/
def route80 : Chain :=
  ⟨⟨2676587986, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676587986 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 2323459 (mod 8388608): B = 2676624850 (mod 9663676416), clock 30, endpoint 321920750 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨2676624850, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676624850 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 2323494 (mod 8388608): B = 2676665170 (mod 9663676416), clock 30, endpoint 965776790 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨2676665170, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676665170 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 2323540 (mod 8388608): B = 2676718162 (mod 9663676416), clock 30, endpoint 321931970 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨2676718162, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676718162 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 2323674 (mod 8388608): B = 2676872530 (mod 9663676416), clock 30, endpoint 965851607 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨2676872530, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676872530 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 2323794 (mod 8388608): B = 2677010770 (mod 9663676416), clock 30, endpoint 321967163 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨2677010770, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677010770 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 2323958 (mod 8388608): B = 2677199698 (mod 9663676416), clock 30, endpoint 321989885 + 1162261467 z. -/
def route86 : Chain :=
  ⟨⟨2677199698, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677199698 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 2324271 (mod 8388608): B = 2677560274 (mod 9663676416), clock 30, endpoint 35781473 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨2677560274, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677560274 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 2324398 (mod 8388608): B = 2677706578 (mod 9663676416), clock 30, endpoint 107350283 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨2677706578, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677706578 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 2324410 (mod 8388608): B = 2677720402 (mod 9663676416), clock 30, endpoint 2898472592 + 10460353203 z. -/
def route89 : Chain :=
  ⟨⟨2677720402, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677720402 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 2324499 (mod 8388608): B = 2677822930 (mod 9663676416), clock 30, endpoint 966194525 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨2677822930, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677822930 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 2324537 (mod 8388608): B = 2677866706 (mod 9663676416), clock 30, endpoint 35785568 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨2677866706, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677866706 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 2325758 (mod 8388608): B = 2679273298 (mod 9663676416), clock 30, endpoint 107413094 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨2679273298, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2679273298 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 2325859 (mod 8388608): B = 2679389650 (mod 9663676416), clock 30, endpoint 11935307 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨2679389650, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2679389650 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 2325952 (mod 8388608): B = 2679496786 (mod 9663676416), clock 30, endpoint 322266158 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨2679496786, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2679496786 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 2326931 (mod 8388608): B = 2680624594 (mod 9663676416), clock 30, endpoint 35822423 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨2680624594, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2680624594 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 2327103 (mod 8388608): B = 2680822738 (mod 9663676416), clock 30, endpoint 322425632 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨2680822738, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2680822738 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 2327706 (mod 8388608): B = 2681517394 (mod 9663676416), clock 30, endpoint 322509179 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨2681517394, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2681517394 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 2327912 (mod 8388608): B = 2681754706 (mod 9663676416), clock 30, endpoint 35837525 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨2681754706, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2681754706 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 2328162 (mod 8388608): B = 2682042706 (mod 9663676416), clock 30, endpoint 322572359 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨2682042706, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2682042706 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 2328838 (mod 8388608): B = 2682821458 (mod 9663676416), clock 30, endpoint 35851781 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨2682821458, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2682821458 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 2328952 (mod 8388608): B = 2682952786 (mod 9663676416), clock 30, endpoint 35853536 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨2682952786, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2682952786 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 2329384 (mod 8388608): B = 2683450450 (mod 9663676416), clock 30, endpoint 107580557 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨2683450450, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2683450450 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 2329432 (mod 8388608): B = 2683505746 (mod 9663676416), clock 30, endpoint 35860925 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨2683505746, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2683505746 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 2330230 (mod 8388608): B = 2684425042 (mod 9663676416), clock 30, endpoint 35873210 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨2684425042, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2684425042 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 2330539 (mod 8388608): B = 2684781010 (mod 9663676416), clock 30, endpoint 107633900 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨2684781010, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2684781010 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 2330681 (mod 8388608): B = 2684944594 (mod 9663676416), clock 30, endpoint 107640458 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨2684944594, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2684944594 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 2330693 (mod 8388608): B = 2684958418 (mod 9663676416), clock 30, endpoint 35880338 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨2684958418, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2684958418 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 2331307 (mod 8388608): B = 2685665746 (mod 9663676416), clock 30, endpoint 107669369 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨2685665746, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2685665746 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 2331352 (mod 8388608): B = 2685717586 (mod 9663676416), clock 30, endpoint 969043022 + 3486784401 z. -/
def route109 : Chain :=
  ⟨⟨2685717586, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2685717586 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 2331953 (mod 8388608): B = 2686409938 (mod 9663676416), clock 30, endpoint 107699204 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨2686409938, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2686409938 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 2332127 (mod 8388608): B = 2686610386 (mod 9663676416), clock 30, endpoint 323121719 + 1162261467 z. -/
def route111 : Chain :=
  ⟨⟨2686610386, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2686610386 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 2332261 (mod 8388608): B = 2686764754 (mod 9663676416), clock 30, endpoint 323140286 + 1162261467 z. -/
def route112 : Chain :=
  ⟨⟨2686764754, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2686764754 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 2332357 (mod 8388608): B = 2686875346 (mod 9663676416), clock 30, endpoint 11968652 + 43046721 z. -/
def route113 : Chain :=
  ⟨⟨2686875346, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2686875346 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 2332583 (mod 8388608): B = 2687135698 (mod 9663676416), clock 30, endpoint 323184899 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨2687135698, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2687135698 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 2332591 (mod 8388608): B = 2687144914 (mod 9663676416), clock 30, endpoint 107728670 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨2687144914, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2687144914 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 2332664 (mod 8388608): B = 2687229010 (mod 9663676416), clock 30, endpoint 323196122 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨2687229010, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2687229010 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 2333006 (mod 8388608): B = 2687622994 (mod 9663676416), clock 30, endpoint 323243507 + 1162261467 z. -/
def route117 : Chain :=
  ⟨⟨2687622994, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2687622994 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 2334142 (mod 8388608): B = 2688931666 (mod 9663676416), clock 30, endpoint 107800301 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨2688931666, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2688931666 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 2334226 (mod 8388608): B = 2689028434 (mod 9663676416), clock 30, endpoint 970237622 + 3486784401 z. -/
def route119 : Chain :=
  ⟨⟨2689028434, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2689028434 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 2334635 (mod 8388608): B = 2689499602 (mod 9663676416), clock 30, endpoint 323469209 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨2689499602, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2689499602 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 2334707 (mod 8388608): B = 2689582546 (mod 9663676416), clock 30, endpoint 35942132 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨2689582546, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2689582546 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 2335320 (mod 8388608): B = 2690288722 (mod 9663676416), clock 30, endpoint 107854706 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨2690288722, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2690288722 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 2335429 (mod 8388608): B = 2690414290 (mod 9663676416), clock 30, endpoint 323579225 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨2690414290, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2690414290 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 2335571 (mod 8388608): B = 2690577874 (mod 9663676416), clock 30, endpoint 35955434 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨2690577874, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2690577874 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 2335890 (mod 8388608): B = 2690945362 (mod 9663676416), clock 30, endpoint 107881031 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨2690945362, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2690945362 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 2337303 (mod 8388608): B = 2692573138 (mod 9663676416), clock 30, endpoint 107946290 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨2692573138, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2692573138 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 2338087 (mod 8388608): B = 2693476306 (mod 9663676416), clock 30, endpoint 971842475 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨2693476306, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2693476306 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 2338613 (mod 8388608): B = 2694082258 (mod 9663676416), clock 30, endpoint 12000755 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨2694082258, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2694082258 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 2338664 (mod 8388608): B = 2694141010 (mod 9663676416), clock 30, endpoint 108009146 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨2694141010, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2694141010 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 2338740 (mod 8388608): B = 2694228562 (mod 9663676416), clock 30, endpoint 108012656 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨2694228562, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2694228562 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 2338771 (mod 8388608): B = 2694264274 (mod 9663676416), clock 30, endpoint 972126785 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨2694264274, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2694264274 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 2338887 (mod 8388608): B = 2694397906 (mod 9663676416), clock 30, endpoint 36006482 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨2694397906, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2694397906 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 2339013 (mod 8388608): B = 2694543058 (mod 9663676416), clock 30, endpoint 108025265 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨2694543058, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2694543058 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 2339360 (mod 8388608): B = 2694942802 (mod 9663676416), clock 30, endpoint 324123869 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨2694942802, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2694942802 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 2339512 (mod 8388608): B = 2695117906 (mod 9663676416), clock 30, endpoint 324144929 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨2695117906, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2695117906 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 2339544 (mod 8388608): B = 2695154770 (mod 9663676416), clock 30, endpoint 972448085 + 3486784401 z. -/
def route136 : Chain :=
  ⟨⟨2695154770, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2695154770 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 2339892 (mod 8388608): B = 2695555666 (mod 9663676416), clock 30, endpoint 324197579 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨2695555666, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2695555666 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 2340006 (mod 8388608): B = 2695686994 (mod 9663676416), clock 30, endpoint 324213374 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨2695686994, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2695686994 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 2340078 (mod 8388608): B = 2695769938 (mod 9663676416), clock 30, endpoint 108074450 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨2695769938, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2695769938 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 2340141 (mod 8388608): B = 2695842514 (mod 9663676416), clock 30, endpoint 36025787 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨2695842514, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2695842514 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 2340306 (mod 8388608): B = 2696032594 (mod 9663676416), clock 30, endpoint 108084980 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨2696032594, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2696032594 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 2340344 (mod 8388608): B = 2696076370 (mod 9663676416), clock 30, endpoint 108086735 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨2696076370, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2696076370 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 2340462 (mod 8388608): B = 2696212306 (mod 9663676416), clock 30, endpoint 324276554 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨2696212306, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2696212306 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 2340918 (mod 8388608): B = 2696737618 (mod 9663676416), clock 30, endpoint 324339734 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨2696737618, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2696737618 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 2340979 (mod 8388608): B = 2696807890 (mod 9663676416), clock 30, endpoint 324348185 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨2696807890, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2696807890 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 2341511 (mod 8388608): B = 2697420754 (mod 9663676416), clock 30, endpoint 324421895 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨2697420754, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2697420754 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 2342419 (mod 8388608): B = 2698466770 (mod 9663676416), clock 30, endpoint 973643105 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨2698466770, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2698466770 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 2342476 (mod 8388608): B = 2698532434 (mod 9663676416), clock 30, endpoint 324555599 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨2698532434, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2698532434 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 2343744 (mod 8388608): B = 2699993170 (mod 9663676416), clock 30, endpoint 36081254 + 129140163 z. -/
def route149 : Chain :=
  ⟨⟨2699993170, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2699993170 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 2343918 (mod 8388608): B = 2700193618 (mod 9663676416), clock 30, endpoint 324755390 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨2700193618, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2700193618 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 2344374 (mod 8388608): B = 2700718930 (mod 9663676416), clock 30, endpoint 324818570 + 1162261467 z. -/
def route151 : Chain :=
  ⟨⟨2700718930, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2700718930 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 2344407 (mod 8388608): B = 2700756946 (mod 9663676416), clock 30, endpoint 2923408280 + 10460353203 z. -/
def route152 : Chain :=
  ⟨⟨2700756946, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2700756946 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 2344564 (mod 8388608): B = 2700937810 (mod 9663676416), clock 30, endpoint 324844895 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨2700937810, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2700937810 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 2347231 (mod 8388608): B = 2704010194 (mod 9663676416), clock 30, endpoint 325214414 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨2704010194, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2704010194 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 2347378 (mod 8388608): B = 2704179538 (mod 9663676416), clock 30, endpoint 325234784 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨2704179538, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2704179538 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 2347397 (mod 8388608): B = 2704201426 (mod 9663676416), clock 30, endpoint 108412472 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨2704201426, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2704201426 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 2347497 (mod 8388608): B = 2704316626 (mod 9663676416), clock 30, endpoint 325251269 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨2704316626, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2704316626 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 2347599 (mod 8388608): B = 2704434130 (mod 9663676416), clock 30, endpoint 2927388620 + 10460353203 z. -/
def route158 : Chain :=
  ⟨⟨2704434130, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2704434130 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 2348040 (mod 8388608): B = 2704942162 (mod 9663676416), clock 30, endpoint 325326503 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨2704942162, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2704942162 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 2348165 (mod 8388608): B = 2705086162 (mod 9663676416), clock 30, endpoint 108447941 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨2705086162, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705086162 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 2348309 (mod 8388608): B = 2705252050 (mod 9663676416), clock 30, endpoint 108454592 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨2705252050, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705252050 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 2348423 (mod 8388608): B = 2705383378 (mod 9663676416), clock 30, endpoint 108459857 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨2705383378, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705383378 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 2348463 (mod 8388608): B = 2705429458 (mod 9663676416), clock 30, endpoint 325385111 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨2705429458, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705429458 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 2348648 (mod 8388608): B = 2705642578 (mod 9663676416), clock 30, endpoint 325410743 + 1162261467 z. -/
def route164 : Chain :=
  ⟨⟨2705642578, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705642578 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 2348714 (mod 8388608): B = 2705718610 (mod 9663676416), clock 30, endpoint 325419887 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨2705718610, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705718610 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 2348777 (mod 8388608): B = 2705791186 (mod 9663676416), clock 30, endpoint 325428617 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨2705791186, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705791186 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 2348800 (mod 8388608): B = 2705817682 (mod 9663676416), clock 30, endpoint 325431803 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨2705817682, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705817682 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 2348995 (mod 8388608): B = 2706042322 (mod 9663676416), clock 30, endpoint 36162092 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨2706042322, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2706042322 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 2349294 (mod 8388608): B = 2706386770 (mod 9663676416), clock 30, endpoint 325500248 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨2706386770, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2706386770 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 2349335 (mod 8388608): B = 2706434002 (mod 9663676416), clock 30, endpoint 108501977 + 387420489 z. -/
def route170 : Chain :=
  ⟨⟨2706434002, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2706434002 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 2349450 (mod 8388608): B = 2706566482 (mod 9663676416), clock 30, endpoint 976565585 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨2706566482, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2706566482 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 2349859 (mod 8388608): B = 2707037650 (mod 9663676416), clock 30, endpoint 325578530 + 1162261467 z. -/
def route172 : Chain :=
  ⟨⟨2707037650, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707037650 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 2349898 (mod 8388608): B = 2707082578 (mod 9663676416), clock 30, endpoint 108527978 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨2707082578, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707082578 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 2350019 (mod 8388608): B = 2707221970 (mod 9663676416), clock 30, endpoint 108533567 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨2707221970, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707221970 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 2350031 (mod 8388608): B = 2707235794 (mod 9663676416), clock 30, endpoint 325602362 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨2707235794, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707235794 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 2350103 (mod 8388608): B = 2707318738 (mod 9663676416), clock 30, endpoint 108537446 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨2707318738, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707318738 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 2350466 (mod 8388608): B = 2707736914 (mod 9663676416), clock 30, endpoint 976987892 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨2707736914, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707736914 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 2350528 (mod 8388608): B = 2707808338 (mod 9663676416), clock 30, endpoint 325671221 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨2707808338, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707808338 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 2351134 (mod 8388608): B = 2708506450 (mod 9663676416), clock 30, endpoint 977265551 + 3486784401 z. -/
def route179 : Chain :=
  ⟨⟨2708506450, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2708506450 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 2351217 (mod 8388608): B = 2708602066 (mod 9663676416), clock 30, endpoint 325766684 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨2708602066, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2708602066 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 2351493 (mod 8388608): B = 2708920018 (mod 9663676416), clock 30, endpoint 325804925 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨2708920018, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2708920018 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 2351544 (mod 8388608): B = 2708978770 (mod 9663676416), clock 30, endpoint 2932307912 + 10460353203 z. -/
def route182 : Chain :=
  ⟨⟨2708978770, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2708978770 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 2351559 (mod 8388608): B = 2708996050 (mod 9663676416), clock 30, endpoint 325814069 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨2708996050, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2708996050 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 2351717 (mod 8388608): B = 2709178066 (mod 9663676416), clock 30, endpoint 36203996 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨2709178066, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2709178066 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 2351967 (mod 8388608): B = 2709466066 (mod 9663676416), clock 30, endpoint 325870598 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨2709466066, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2709466066 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 2352079 (mod 8388608): B = 2709595090 (mod 9663676416), clock 30, endpoint 108628706 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨2709595090, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2709595090 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 2352793 (mod 8388608): B = 2710417618 (mod 9663676416), clock 30, endpoint 108661682 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨2710417618, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2710417618 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 2353071 (mod 8388608): B = 2710737874 (mod 9663676416), clock 30, endpoint 326023562 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨2710737874, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2710737874 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 2353199 (mod 8388608): B = 2710885330 (mod 9663676416), clock 30, endpoint 36226811 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨2710885330, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2710885330 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 2353299 (mod 8388608): B = 2711000530 (mod 9663676416), clock 30, endpoint 326055152 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨2711000530, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2711000530 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 2353363 (mod 8388608): B = 2711074258 (mod 9663676416), clock 30, endpoint 108688007 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨2711074258, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2711074258 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 2353417 (mod 8388608): B = 2711136466 (mod 9663676416), clock 30, endpoint 108690500 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨2711136466, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2711136466 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 2353567 (mod 8388608): B = 2711309266 (mod 9663676416), clock 30, endpoint 978276845 + 3486784401 z. -/
def route193 : Chain :=
  ⟨⟨2711309266, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2711309266 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 2354149 (mod 8388608): B = 2711979730 (mod 9663676416), clock 30, endpoint 36241436 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨2711979730, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2711979730 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 2354368 (mod 8388608): B = 2712232018 (mod 9663676416), clock 30, endpoint 326203262 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨2712232018, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2712232018 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 2354496 (mod 8388608): B = 2712379474 (mod 9663676416), clock 30, endpoint 108740333 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨2712379474, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2712379474 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 2354637 (mod 8388608): B = 2712541906 (mod 9663676416), clock 30, endpoint 326240534 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨2712541906, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2712541906 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 2354787 (mod 8388608): B = 2712714706 (mod 9663676416), clock 30, endpoint 12083753 + 43046721 z. -/
def route198 : Chain :=
  ⟨⟨2712714706, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2712714706 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 2354898 (mod 8388608): B = 2712842578 (mod 9663676416), clock 30, endpoint 978830084 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨2712842578, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2712842578 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 2355015 (mod 8388608): B = 2712977362 (mod 9663676416), clock 30, endpoint 12084923 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨2712977362, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2712977362 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 2355496 (mod 8388608): B = 2713531474 (mod 9663676416), clock 30, endpoint 326359550 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨2713531474, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2713531474 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 2355794 (mod 8388608): B = 2713874770 (mod 9663676416), clock 30, endpoint 979202513 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨2713874770, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2713874770 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 2356127 (mod 8388608): B = 2714258386 (mod 9663676416), clock 30, endpoint 326446976 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨2714258386, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714258386 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 2356180 (mod 8388608): B = 2714319442 (mod 9663676416), clock 30, endpoint 326454320 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨2714319442, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714319442 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 2356274 (mod 8388608): B = 2714427730 (mod 9663676416), clock 30, endpoint 326467343 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨2714427730, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714427730 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 2356290 (mod 8388608): B = 2714446162 (mod 9663676416), clock 30, endpoint 108823187 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨2714446162, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714446162 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 2356294 (mod 8388608): B = 2714450770 (mod 9663676416), clock 30, endpoint 326470115 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨2714450770, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714450770 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 2356378 (mod 8388608): B = 2714547538 (mod 9663676416), clock 30, endpoint 2938335770 + 10460353203 z. -/
def route208 : Chain :=
  ⟨⟨2714547538, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714547538 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 2356583 (mod 8388608): B = 2714783698 (mod 9663676416), clock 30, endpoint 326510156 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨2714783698, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714783698 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 2356738 (mod 8388608): B = 2714962258 (mod 9663676416), clock 30, endpoint 108843878 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨2714962258, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714962258 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 2356746 (mod 8388608): B = 2714971474 (mod 9663676416), clock 30, endpoint 108844247 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨2714971474, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714971474 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 2356750 (mod 8388608): B = 2714976082 (mod 9663676416), clock 30, endpoint 326533295 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨2714976082, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714976082 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 2357054 (mod 8388608): B = 2715326290 (mod 9663676416), clock 30, endpoint 2939178737 + 10460353203 z. -/
def route213 : Chain :=
  ⟨⟨2715326290, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715326290 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 2357118 (mod 8388608): B = 2715400018 (mod 9663676416), clock 30, endpoint 108861428 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨2715400018, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715400018 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 2357300 (mod 8388608): B = 2715609682 (mod 9663676416), clock 30, endpoint 326609498 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨2715609682, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715609682 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 2357317 (mod 8388608): B = 2715629266 (mod 9663676416), clock 30, endpoint 36290207 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨2715629266, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715629266 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 2357506 (mod 8388608): B = 2715846994 (mod 9663676416), clock 30, endpoint 108879347 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨2715846994, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715846994 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 2357523 (mod 8388608): B = 2715866578 (mod 9663676416), clock 30, endpoint 12097793 + 43046721 z. -/
def route218 : Chain :=
  ⟨⟨2715866578, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715866578 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 2357569 (mod 8388608): B = 2715919570 (mod 9663676416), clock 30, endpoint 36294086 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨2715919570, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715919570 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 2357681 (mod 8388608): B = 2716048594 (mod 9663676416), clock 30, endpoint 108887429 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨2716048594, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2716048594 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 2358055 (mod 8388608): B = 2716479442 (mod 9663676416), clock 30, endpoint 326714105 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨2716479442, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2716479442 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 2358103 (mod 8388608): B = 2716534738 (mod 9663676416), clock 30, endpoint 326720756 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨2716534738, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2716534738 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 2358487 (mod 8388608): B = 2716977106 (mod 9663676416), clock 30, endpoint 980321879 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨2716977106, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2716977106 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 2359044 (mod 8388608): B = 2717618770 (mod 9663676416), clock 30, endpoint 36316793 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨2717618770, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2717618770 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 2359560 (mod 8388608): B = 2718213202 (mod 9663676416), clock 30, endpoint 326922626 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨2718213202, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2718213202 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 2359598 (mod 8388608): B = 2718256978 (mod 9663676416), clock 30, endpoint 326927891 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨2718256978, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2718256978 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 2359826 (mod 8388608): B = 2718519634 (mod 9663676416), clock 30, endpoint 326959481 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨2718519634, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2718519634 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 2359864 (mod 8388608): B = 2718563410 (mod 9663676416), clock 30, endpoint 326964746 + 1162261467 z. -/
def route228 : Chain :=
  ⟨⟨2718563410, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2718563410 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 2359923 (mod 8388608): B = 2718631378 (mod 9663676416), clock 30, endpoint 108990974 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨2718631378, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2718631378 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 2360136 (mod 8388608): B = 2718876754 (mod 9663676416), clock 30, endpoint 109000811 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨2718876754, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2718876754 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 2360146 (mod 8388608): B = 2718888274 (mod 9663676416), clock 30, endpoint 36333758 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨2718888274, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2718888274 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 2360151 (mod 8388608): B = 2718894034 (mod 9663676416), clock 30, endpoint 109001504 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨2718894034, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2718894034 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 2360259 (mod 8388608): B = 2719018450 (mod 9663676416), clock 30, endpoint 327019475 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨2719018450, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2719018450 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 2360302 (mod 8388608): B = 2719067986 (mod 9663676416), clock 30, endpoint 981076295 + 3486784401 z. -/
def route234 : Chain :=
  ⟨⟨2719067986, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2719067986 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 2360942 (mod 8388608): B = 2719805266 (mod 9663676416), clock 30, endpoint 981342317 + 3486784401 z. -/
def route235 : Chain :=
  ⟨⟨2719805266, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2719805266 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 2361286 (mod 8388608): B = 2720201554 (mod 9663676416), clock 30, endpoint 36351308 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨2720201554, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2720201554 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 2361613 (mod 8388608): B = 2720578258 (mod 9663676416), clock 30, endpoint 12118781 + 43046721 z. -/
def route237 : Chain :=
  ⟨⟨2720578258, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2720578258 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 2361654 (mod 8388608): B = 2720625490 (mod 9663676416), clock 30, endpoint 981638264 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨2720625490, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2720625490 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 2361716 (mod 8388608): B = 2720696914 (mod 9663676416), clock 30, endpoint 327221345 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨2720696914, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2720696914 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 2361780 (mod 8388608): B = 2720770642 (mod 9663676416), clock 30, endpoint 36358913 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨2720770642, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2720770642 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 2361874 (mod 8388608): B = 2720878930 (mod 9663676416), clock 30, endpoint 2945189123 + 10460353203 z. -/
def route241 : Chain :=
  ⟨⟨2720878930, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2720878930 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 2362122 (mod 8388608): B = 2721164626 (mod 9663676416), clock 30, endpoint 36364178 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨2721164626, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2721164626 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 2362431 (mod 8388608): B = 2721520594 (mod 9663676416), clock 30, endpoint 109106804 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨2721520594, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2721520594 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 2362590 (mod 8388608): B = 2721703762 (mod 9663676416), clock 30, endpoint 109114148 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨2721703762, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2721703762 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 2362618 (mod 8388608): B = 2721736018 (mod 9663676416), clock 30, endpoint 327346319 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨2721736018, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2721736018 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 2362639 (mod 8388608): B = 2721760210 (mod 9663676416), clock 30, endpoint 12124046 + 43046721 z. -/
def route246 : Chain :=
  ⟨⟨2721760210, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2721760210 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 2362690 (mod 8388608): B = 2721818962 (mod 9663676416), clock 30, endpoint 982068887 + 3486784401 z. -/
def route247 : Chain :=
  ⟨⟨2721818962, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2721818962 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 2363343 (mod 8388608): B = 2722571218 (mod 9663676416), clock 30, endpoint 109148924 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨2722571218, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2722571218 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 2363457 (mod 8388608): B = 2722702546 (mod 9663676416), clock 30, endpoint 109154189 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨2722702546, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2722702546 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 2363633 (mod 8388608): B = 2722905298 (mod 9663676416), clock 30, endpoint 327486950 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨2722905298, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2722905298 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 2363799 (mod 8388608): B = 2723096530 (mod 9663676416), clock 30, endpoint 109169984 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨2723096530, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2723096530 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 2363883 (mod 8388608): B = 2723193298 (mod 9663676416), clock 30, endpoint 109173863 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨2723193298, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2723193298 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 2364138 (mod 8388608): B = 2723487058 (mod 9663676416), clock 30, endpoint 327556919 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨2723487058, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2723487058 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 2364339 (mod 8388608): B = 2723718610 (mod 9663676416), clock 30, endpoint 109194923 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨2723718610, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2723718610 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 2364415 (mod 8388608): B = 2723806162 (mod 9663676416), clock 30, endpoint 109198433 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨2723806162, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2723806162 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 2364567 (mod 8388608): B = 2723981266 (mod 9663676416), clock 30, endpoint 109205453 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨2723981266, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2723981266 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 2364609 (mod 8388608): B = 2724029650 (mod 9663676416), clock 30, endpoint 327622178 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨2724029650, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2724029650 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 2364691 (mod 8388608): B = 2724124114 (mod 9663676416), clock 30, endpoint 12134576 + 43046721 z. -/
def route258 : Chain :=
  ⟨⟨2724124114, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2724124114 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 2364746 (mod 8388608): B = 2724187474 (mod 9663676416), clock 30, endpoint 327641159 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨2724187474, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2724187474 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 2365169 (mod 8388608): B = 2724674770 (mod 9663676416), clock 30, endpoint 36411086 + 129140163 z. -/
def route260 : Chain :=
  ⟨⟨2724674770, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2724674770 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 2365316 (mod 8388608): B = 2724844114 (mod 9663676416), clock 30, endpoint 327720134 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨2724844114, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2724844114 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 2365582 (mod 8388608): B = 2725150546 (mod 9663676416), clock 30, endpoint 327756989 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨2725150546, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2725150546 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 2365586 (mod 8388608): B = 2725155154 (mod 9663676416), clock 30, endpoint 983272628 + 3486784401 z. -/
def route263 : Chain :=
  ⟨⟨2725155154, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2725155154 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 2365844 (mod 8388608): B = 2725452370 (mod 9663676416), clock 30, endpoint 109264430 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨2725452370, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2725452370 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 2366068 (mod 8388608): B = 2725710418 (mod 9663676416), clock 30, endpoint 983472974 + 3486784401 z. -/
def route265 : Chain :=
  ⟨⟨2725710418, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2725710418 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 2366450 (mod 8388608): B = 2726150482 (mod 9663676416), clock 30, endpoint 983631755 + 3486784401 z. -/
def route266 : Chain :=
  ⟨⟨2726150482, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2726150482 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 2366915 (mod 8388608): B = 2726686162 (mod 9663676416), clock 30, endpoint 109313894 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨2726686162, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2726686162 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 2367099 (mod 8388608): B = 2726898130 (mod 9663676416), clock 30, endpoint 12146933 + 43046721 z. -/
def route268 : Chain :=
  ⟨⟨2726898130, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2726898130 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 2367321 (mod 8388608): B = 2727153874 (mod 9663676416), clock 30, endpoint 36444215 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨2727153874, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2727153874 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 2367941 (mod 8388608): B = 2727868114 (mod 9663676416), clock 30, endpoint 109361279 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨2727868114, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2727868114 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 2368223 (mod 8388608): B = 2728192978 (mod 9663676416), clock 30, endpoint 109374302 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨2728192978, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2728192978 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 2368511 (mod 8388608): B = 2728524754 (mod 9663676416), clock 30, endpoint 109387604 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨2728524754, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2728524754 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 2368789 (mod 8388608): B = 2728845010 (mod 9663676416), clock 30, endpoint 328201328 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨2728845010, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2728845010 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 2368931 (mod 8388608): B = 2729008594 (mod 9663676416), clock 30, endpoint 36469001 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨2729008594, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2729008594 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 2368967 (mod 8388608): B = 2729050066 (mod 9663676416), clock 30, endpoint 109408664 + 387420489 z. -/
def route275 : Chain :=
  ⟨⟨2729050066, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2729050066 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 2368995 (mod 8388608): B = 2729082322 (mod 9663676416), clock 30, endpoint 109409960 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨2729082322, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2729082322 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 2369242 (mod 8388608): B = 2729366866 (mod 9663676416), clock 30, endpoint 8863130423 + 31381059609 z. -/
def route277 : Chain :=
  ⟨⟨2729366866, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2729366866 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 2369273 (mod 8388608): B = 2729402578 (mod 9663676416), clock 30, endpoint 36474266 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨2729402578, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2729402578 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 2370342 (mod 8388608): B = 2730634066 (mod 9663676416), clock 30, endpoint 109472168 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨2730634066, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2730634066 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 2370355 (mod 8388608): B = 2730649042 (mod 9663676416), clock 30, endpoint 985254896 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨2730649042, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2730649042 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 2371119 (mod 8388608): B = 2731529170 (mod 9663676416), clock 30, endpoint 985572461 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨2731529170, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2731529170 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 2371247 (mod 8388608): B = 2731676626 (mod 9663676416), clock 30, endpoint 109513964 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨2731676626, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2731676626 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 2371582 (mod 8388608): B = 2732062546 (mod 9663676416), clock 30, endpoint 109529435 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨2732062546, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2732062546 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 2371626 (mod 8388608): B = 2732113234 (mod 9663676416), clock 30, endpoint 985783196 + 3486784401 z. -/
def route284 : Chain :=
  ⟨⟨2732113234, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2732113234 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 2372045 (mod 8388608): B = 2732595922 (mod 9663676416), clock 30, endpoint 109550819 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨2732595922, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2732595922 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 2372147 (mod 8388608): B = 2732713426 (mod 9663676416), clock 30, endpoint 985999754 + 3486784401 z. -/
def route286 : Chain :=
  ⟨⟨2732713426, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2732713426 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 2372550 (mod 8388608): B = 2733177682 (mod 9663676416), clock 30, endpoint 12174905 + 43046721 z. -/
def route287 : Chain :=
  ⟨⟨2733177682, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2733177682 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 2373198 (mod 8388608): B = 2733924178 (mod 9663676416), clock 30, endpoint 328812203 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨2733924178, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2733924178 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 2373224 (mod 8388608): B = 2733954130 (mod 9663676416), clock 30, endpoint 109605269 + 387420489 z. -/
def route289 : Chain :=
  ⟨⟨2733954130, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2733954130 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 2373277 (mod 8388608): B = 2734015186 (mod 9663676416), clock 30, endpoint 109607717 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨2734015186, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2734015186 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 2373555 (mod 8388608): B = 2734335442 (mod 9663676416), clock 30, endpoint 328861667 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨2734335442, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2734335442 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 2373798 (mod 8388608): B = 2734615378 (mod 9663676416), clock 30, endpoint 328895336 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨2734615378, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2734615378 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 2374163 (mod 8388608): B = 2735035858 (mod 9663676416), clock 30, endpoint 328945907 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨2735035858, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2735035858 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 2375680 (mod 8388608): B = 2736783442 (mod 9663676416), clock 30, endpoint 329156090 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨2736783442, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2736783442 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 2375886 (mod 8388608): B = 2737020754 (mod 9663676416), clock 30, endpoint 329184632 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨2737020754, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2737020754 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 2375968 (mod 8388608): B = 2737115218 (mod 9663676416), clock 30, endpoint 109731998 + 387420489 z. -/
def route296 : Chain :=
  ⟨⟨2737115218, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2737115218 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 2376090 (mod 8388608): B = 2737255762 (mod 9663676416), clock 30, endpoint 987638690 + 3486784401 z. -/
def route297 : Chain :=
  ⟨⟨2737255762, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2737255762 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 2376434 (mod 8388608): B = 2737652050 (mod 9663676416), clock 30, endpoint 36584507 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨2737652050, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2737652050 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 2376883 (mod 8388608): B = 2738169298 (mod 9663676416), clock 30, endpoint 987968306 + 3486784401 z. -/
def route299 : Chain :=
  ⟨⟨2738169298, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2738169298 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 2377144 (mod 8388608): B = 2738469970 (mod 9663676416), clock 30, endpoint 988076792 + 3486784401 z. -/
def route300 : Chain :=
  ⟨⟨2738469970, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2738469970 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 2377384 (mod 8388608): B = 2738746450 (mod 9663676416), clock 30, endpoint 36599132 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨2738746450, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2738746450 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 2377574 (mod 8388608): B = 2738965330 (mod 9663676416), clock 30, endpoint 36602057 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨2738965330, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2738965330 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 2378719 (mod 8388608): B = 2740284370 (mod 9663676416), clock 30, endpoint 109859051 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨2740284370, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2740284370 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 2379664 (mod 8388608): B = 2741373010 (mod 9663676416), clock 30, endpoint 36634232 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨2741373010, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2741373010 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 2379970 (mod 8388608): B = 2741725522 (mod 9663676416), clock 30, endpoint 329750480 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨2741725522, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2741725522 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 2379981 (mod 8388608): B = 2741738194 (mod 9663676416), clock 30, endpoint 109917335 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨2741738194, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2741738194 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 2380315 (mod 8388608): B = 2742122962 (mod 9663676416), clock 30, endpoint 109932761 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨2742122962, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2742122962 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 2380426 (mod 8388608): B = 2742250834 (mod 9663676416), clock 30, endpoint 329813660 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨2742250834, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2742250834 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 2380506 (mod 8388608): B = 2742342994 (mod 9663676416), clock 30, endpoint 989474231 + 3486784401 z. -/
def route309 : Chain :=
  ⟨⟨2742342994, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2742342994 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 2380639 (mod 8388608): B = 2742496210 (mod 9663676416), clock 30, endpoint 2968588541 + 10460353203 z. -/
def route310 : Chain :=
  ⟨⟨2742496210, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2742496210 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 2381239 (mod 8388608): B = 2743187410 (mod 9663676416), clock 30, endpoint 329926304 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨2743187410, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2743187410 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 2381342 (mod 8388608): B = 2743306066 (mod 9663676416), clock 30, endpoint 989821721 + 3486784401 z. -/
def route312 : Chain :=
  ⟨⟨2743306066, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2743306066 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 2381386 (mod 8388608): B = 2743356754 (mod 9663676416), clock 30, endpoint 989840009 + 3486784401 z. -/
def route313 : Chain :=
  ⟨⟨2743356754, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2743356754 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 2381523 (mod 8388608): B = 2743514578 (mod 9663676416), clock 30, endpoint 329965652 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨2743514578, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2743514578 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 2381752 (mod 8388608): B = 2743778386 (mod 9663676416), clock 30, endpoint 109999127 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨2743778386, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2743778386 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 2381830 (mod 8388608): B = 2743868242 (mod 9663676416), clock 30, endpoint 36667577 + 129140163 z. -/
def route316 : Chain :=
  ⟨⟨2743868242, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2743868242 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 2382137 (mod 8388608): B = 2744221906 (mod 9663676416), clock 30, endpoint 110016908 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨2744221906, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2744221906 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 2382282 (mod 8388608): B = 2744388946 (mod 9663676416), clock 30, endpoint 990212438 + 3486784401 z. -/
def route318 : Chain :=
  ⟨⟨2744388946, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2744388946 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 2382911 (mod 8388608): B = 2745113554 (mod 9663676416), clock 30, endpoint 330157964 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨2745113554, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2745113554 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 2382931 (mod 8388608): B = 2745136594 (mod 9663676416), clock 30, endpoint 12228176 + 43046721 z. -/
def route320 : Chain :=
  ⟨⟨2745136594, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2745136594 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 2383595 (mod 8388608): B = 2745901522 (mod 9663676416), clock 30, endpoint 330252734 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨2745901522, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2745901522 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 2383614 (mod 8388608): B = 2745923410 (mod 9663676416), clock 30, endpoint 110085122 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨2745923410, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2745923410 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 2384079 (mod 8388608): B = 2746459090 (mod 9663676416), clock 30, endpoint 36702200 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨2746459090, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2746459090 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 2385243 (mod 8388608): B = 2747800018 (mod 9663676416), clock 30, endpoint 36720119 + 129140163 z. -/
def route324 : Chain :=
  ⟨⟨2747800018, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2747800018 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 2385994 (mod 8388608): B = 2748665170 (mod 9663676416), clock 30, endpoint 330585119 + 1162261467 z. -/
def route325 : Chain :=
  ⟨⟨2748665170, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2748665170 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 2386155 (mod 8388608): B = 2748850642 (mod 9663676416), clock 30, endpoint 36734159 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨2748850642, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2748850642 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 2386383 (mod 8388608): B = 2749113298 (mod 9663676416), clock 30, endpoint 36737669 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨2749113298, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2749113298 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 2386488 (mod 8388608): B = 2749234258 (mod 9663676416), clock 30, endpoint 330653564 + 1162261467 z. -/
def route328 : Chain :=
  ⟨⟨2749234258, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2749234258 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 2386586 (mod 8388608): B = 2749347154 (mod 9663676416), clock 30, endpoint 110222381 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨2749347154, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2749347154 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 2386632 (mod 8388608): B = 2749400146 (mod 9663676416), clock 30, endpoint 992020547 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨2749400146, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2749400146 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 2386815 (mod 8388608): B = 2749610962 (mod 9663676416), clock 30, endpoint 36744320 + 129140163 z. -/
def route331 : Chain :=
  ⟨⟨2749610962, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2749610962 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 2386851 (mod 8388608): B = 2749652434 (mod 9663676416), clock 30, endpoint 110234621 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨2749652434, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2749652434 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 2387157 (mod 8388608): B = 2750004946 (mod 9663676416), clock 30, endpoint 36749585 + 129140163 z. -/
def route333 : Chain :=
  ⟨⟨2750004946, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2750004946 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 2387350 (mod 8388608): B = 2750227282 (mod 9663676416), clock 30, endpoint 330772997 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨2750227282, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2750227282 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 2387635 (mod 8388608): B = 2750555602 (mod 9663676416), clock 30, endpoint 992437454 + 3486784401 z. -/
def route335 : Chain :=
  ⟨⟨2750555602, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2750555602 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 2387672 (mod 8388608): B = 2750598226 (mod 9663676416), clock 30, endpoint 330817610 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨2750598226, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2750598226 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 2387781 (mod 8388608): B = 2750723794 (mod 9663676416), clock 30, endpoint 4084355 + 14348907 z. -/
def route337 : Chain :=
  ⟨⟨2750723794, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2750723794 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 2387813 (mod 8388608): B = 2750760658 (mod 9663676416), clock 30, endpoint 330837149 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨2750760658, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2750760658 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 2387916 (mod 8388608): B = 2750879314 (mod 9663676416), clock 30, endpoint 110283806 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨2750879314, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2750879314 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 2388400 (mod 8388608): B = 2751436882 (mod 9663676416), clock 30, endpoint 110306159 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨2751436882, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751436882 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 2388404 (mod 8388608): B = 2751441490 (mod 9663676416), clock 30, endpoint 36768782 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨2751441490, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751441490 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 2388414 (mod 8388608): B = 2751453010 (mod 9663676416), clock 30, endpoint 330920417 + 1162261467 z. -/
def route342 : Chain :=
  ⟨⟨2751453010, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751453010 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 2388536 (mod 8388608): B = 2751593554 (mod 9663676416), clock 30, endpoint 2978435873 + 10460353203 z. -/
def route343 : Chain :=
  ⟨⟨2751593554, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751593554 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 2388779 (mod 8388608): B = 2751873490 (mod 9663676416), clock 30, endpoint 330970988 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨2751873490, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751873490 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 2388904 (mod 8388608): B = 2752017490 (mod 9663676416), clock 30, endpoint 110329436 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨2752017490, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2752017490 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 2389086 (mod 8388608): B = 2752227154 (mod 9663676416), clock 30, endpoint 110337842 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨2752227154, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2752227154 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 2389542 (mod 8388608): B = 2752752466 (mod 9663676416), clock 30, endpoint 110358902 + 387420489 z. -/
def route347 : Chain :=
  ⟨⟨2752752466, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2752752466 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 2389543 (mod 8388608): B = 2752753618 (mod 9663676416), clock 30, endpoint 993230525 + 3486784401 z. -/
def route348 : Chain :=
  ⟨⟨2752753618, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2752753618 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 2389619 (mod 8388608): B = 2752841170 (mod 9663676416), clock 30, endpoint 993262115 + 3486784401 z. -/
def route349 : Chain :=
  ⟨⟨2752841170, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2752841170 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 2389854 (mod 8388608): B = 2753111890 (mod 9663676416), clock 30, endpoint 110373311 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨2753111890, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2753111890 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 2389893 (mod 8388608): B = 2753156818 (mod 9663676416), clock 30, endpoint 36791705 + 129140163 z. -/
def route351 : Chain :=
  ⟨⟨2753156818, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2753156818 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 2390213 (mod 8388608): B = 2753525458 (mod 9663676416), clock 30, endpoint 12265544 + 43046721 z. -/
def route352 : Chain :=
  ⟨⟨2753525458, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2753525458 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 2390451 (mod 8388608): B = 2753799634 (mod 9663676416), clock 30, endpoint 331202648 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨2753799634, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2753799634 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 2390675 (mod 8388608): B = 2754057682 (mod 9663676416), clock 30, endpoint 110411228 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨2754057682, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2754057682 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 2391224 (mod 8388608): B = 2754690130 (mod 9663676416), clock 30, endpoint 331309748 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨2754690130, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2754690130 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 2391815 (mod 8388608): B = 2755370962 (mod 9663676416), clock 30, endpoint 110463878 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨2755370962, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2755370962 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 2391903 (mod 8388608): B = 2755472338 (mod 9663676416), clock 30, endpoint 2982634427 + 10460353203 z. -/
def route357 : Chain :=
  ⟨⟨2755472338, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2755472338 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 2391946 (mod 8388608): B = 2755521874 (mod 9663676416), clock 30, endpoint 331409783 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨2755521874, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2755521874 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 2392568 (mod 8388608): B = 2756238418 (mod 9663676416), clock 30, endpoint 994487888 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨2756238418, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2756238418 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 2392727 (mod 8388608): B = 2756421586 (mod 9663676416), clock 30, endpoint 110505998 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨2756421586, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2756421586 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 2392913 (mod 8388608): B = 2756635858 (mod 9663676416), clock 30, endpoint 331543763 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨2756635858, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2756635858 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 2393335 (mod 8388608): B = 2757122002 (mod 9663676416), clock 30, endpoint 994806704 + 3486784401 z. -/
def route362 : Chain :=
  ⟨⟨2757122002, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2757122002 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 2393518 (mod 8388608): B = 2757332818 (mod 9663676416), clock 30, endpoint 994882763 + 3486784401 z. -/
def route363 : Chain :=
  ⟨⟨2757332818, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2757332818 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 2393669 (mod 8388608): B = 2757506770 (mod 9663676416), clock 30, endpoint 36849836 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨2757506770, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2757506770 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 2394354 (mod 8388608): B = 2758295890 (mod 9663676416), clock 30, endpoint 995230253 + 3486784401 z. -/
def route365 : Chain :=
  ⟨⟨2758295890, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2758295890 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 2394406 (mod 8388608): B = 2758355794 (mod 9663676416), clock 30, endpoint 331750622 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨2758355794, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2758355794 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 2395159 (mod 8388608): B = 2759223250 (mod 9663676416), clock 30, endpoint 110618318 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨2759223250, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2759223250 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 2395551 (mod 8388608): B = 2759674834 (mod 9663676416), clock 30, endpoint 331909265 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨2759674834, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2759674834 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 2395686 (mod 8388608): B = 2759830354 (mod 9663676416), clock 30, endpoint 36880886 + 129140163 z. -/
def route369 : Chain :=
  ⟨⟨2759830354, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2759830354 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 2395715 (mod 8388608): B = 2759863762 (mod 9663676416), clock 30, endpoint 331931987 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨2759863762, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2759863762 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 2395802 (mod 8388608): B = 2759963986 (mod 9663676416), clock 30, endpoint 331944041 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨2759963986, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2759963986 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 2396117 (mod 8388608): B = 2760326866 (mod 9663676416), clock 30, endpoint 110662562 + 387420489 z. -/
def route372 : Chain :=
  ⟨⟨2760326866, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2760326866 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 2396182 (mod 8388608): B = 2760401746 (mod 9663676416), clock 30, endpoint 331996691 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨2760401746, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2760401746 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 2396258 (mod 8388608): B = 2760489298 (mod 9663676416), clock 30, endpoint 332007221 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨2760489298, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2760489298 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 2396307 (mod 8388608): B = 2760545746 (mod 9663676416), clock 30, endpoint 110671337 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨2760545746, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2760545746 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 2396497 (mod 8388608): B = 2760764626 (mod 9663676416), clock 30, endpoint 110680112 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨2760764626, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2760764626 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 2396527 (mod 8388608): B = 2760799186 (mod 9663676416), clock 30, endpoint 110681498 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨2760799186, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2760799186 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 2396655 (mod 8388608): B = 2760946642 (mod 9663676416), clock 30, endpoint 110687411 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨2760946642, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2760946642 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 2396926 (mod 8388608): B = 2761258834 (mod 9663676416), clock 30, endpoint 332099777 + 1162261467 z. -/
def route379 : Chain :=
  ⟨⟨2761258834, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2761258834 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 2397143 (mod 8388608): B = 2761508818 (mod 9663676416), clock 30, endpoint 110709947 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨2761508818, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2761508818 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 2397219 (mod 8388608): B = 2761596370 (mod 9663676416), clock 30, endpoint 110713457 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨2761596370, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2761596370 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 2397287 (mod 8388608): B = 2761674706 (mod 9663676416), clock 30, endpoint 110716598 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨2761674706, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2761674706 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 2397288 (mod 8388608): B = 2761675858 (mod 9663676416), clock 30, endpoint 996449789 + 3486784401 z. -/
def route383 : Chain :=
  ⟨⟨2761675858, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2761675858 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 2397854 (mod 8388608): B = 2762327890 (mod 9663676416), clock 30, endpoint 332228351 + 1162261467 z. -/
def route384 : Chain :=
  ⟨⟨2762327890, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2762327890 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 2397859 (mod 8388608): B = 2762333650 (mod 9663676416), clock 30, endpoint 36914339 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨2762333650, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2762333650 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 2397973 (mod 8388608): B = 2762464978 (mod 9663676416), clock 30, endpoint 36916094 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨2762464978, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2762464978 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 2398040 (mod 8388608): B = 2762542162 (mod 9663676416), clock 30, endpoint 110751374 + 387420489 z. -/
def route387 : Chain :=
  ⟨⟨2762542162, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2762542162 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 2398545 (mod 8388608): B = 2763123922 (mod 9663676416), clock 30, endpoint 332324090 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨2763123922, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2763123922 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 2398863 (mod 8388608): B = 2763490258 (mod 9663676416), clock 30, endpoint 12309932 + 43046721 z. -/
def route389 : Chain :=
  ⟨⟨2763490258, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2763490258 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 2398985 (mod 8388608): B = 2763630802 (mod 9663676416), clock 30, endpoint 36931673 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨2763630802, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2763630802 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 2399539 (mod 8388608): B = 2764269010 (mod 9663676416), clock 30, endpoint 332461811 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨2764269010, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764269010 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 2399571 (mod 8388608): B = 2764305874 (mod 9663676416), clock 30, endpoint 332466245 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨2764305874, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764305874 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 2399591 (mod 8388608): B = 2764328914 (mod 9663676416), clock 30, endpoint 8976663425 + 31381059609 z. -/
def route393 : Chain :=
  ⟨⟨2764328914, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764328914 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 2399683 (mod 8388608): B = 2764434898 (mod 9663676416), clock 30, endpoint 36942419 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨2764434898, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764434898 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 2399762 (mod 8388608): B = 2764525906 (mod 9663676416), clock 30, endpoint 2992434374 + 10460353203 z. -/
def route395 : Chain :=
  ⟨⟨2764525906, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764525906 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 2399897 (mod 8388608): B = 2764681426 (mod 9663676416), clock 30, endpoint 36945713 + 129140163 z. -/
def route396 : Chain :=
  ⟨⟨2764681426, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764681426 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 2400001 (mod 8388608): B = 2764801234 (mod 9663676416), clock 30, endpoint 110841941 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨2764801234, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764801234 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 2400111 (mod 8388608): B = 2764927954 (mod 9663676416), clock 30, endpoint 332541065 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨2764927954, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764927954 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 2400289 (mod 8388608): B = 2765133010 (mod 9663676416), clock 30, endpoint 110855243 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨2765133010, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2765133010 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 2400351 (mod 8388608): B = 2765204434 (mod 9663676416), clock 30, endpoint 997722947 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨2765204434, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2765204434 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 2400505 (mod 8388608): B = 2765381842 (mod 9663676416), clock 30, endpoint 36955073 + 129140163 z. -/
def route401 : Chain :=
  ⟨⟨2765381842, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2765381842 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 2400709 (mod 8388608): B = 2765616850 (mod 9663676416), clock 30, endpoint 36958214 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨2765616850, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2765616850 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 2400807 (mod 8388608): B = 2765729746 (mod 9663676416), clock 30, endpoint 997912487 + 3486784401 z. -/
def route403 : Chain :=
  ⟨⟨2765729746, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2765729746 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 2400847 (mod 8388608): B = 2765775826 (mod 9663676416), clock 30, endpoint 36960338 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨2765775826, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2765775826 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 2401386 (mod 8388608): B = 2766396754 (mod 9663676416), clock 30, endpoint 332717717 + 1162261467 z. -/
def route405 : Chain :=
  ⟨⟨2766396754, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2766396754 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 2401954 (mod 8388608): B = 2767051090 (mod 9663676416), clock 30, endpoint 110932139 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨2767051090, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767051090 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 2402296 (mod 8388608): B = 2767445074 (mod 9663676416), clock 30, endpoint 110947934 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨2767445074, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767445074 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 2402327 (mod 8388608): B = 2767480786 (mod 9663676416), clock 30, endpoint 998544287 + 3486784401 z. -/
def route408 : Chain :=
  ⟨⟨2767480786, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767480786 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 2402511 (mod 8388608): B = 2767692754 (mod 9663676416), clock 30, endpoint 12328652 + 43046721 z. -/
def route409 : Chain :=
  ⟨⟨2767692754, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767692754 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 2402602 (mod 8388608): B = 2767797586 (mod 9663676416), clock 30, endpoint 332886197 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨2767797586, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767797586 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 2402671 (mod 8388608): B = 2767877074 (mod 9663676416), clock 30, endpoint 36988418 + 129140163 z. -/
def route411 : Chain :=
  ⟨⟨2767877074, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767877074 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 2402868 (mod 8388608): B = 2768104018 (mod 9663676416), clock 30, endpoint 36991451 + 129140163 z. -/
def route412 : Chain :=
  ⟨⟨2768104018, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2768104018 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 2403156 (mod 8388608): B = 2768435794 (mod 9663676416), clock 30, endpoint 332962955 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨2768435794, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2768435794 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 2403254 (mod 8388608): B = 2768548690 (mod 9663676416), clock 30, endpoint 110992178 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨2768548690, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2768548690 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 2403501 (mod 8388608): B = 2768833234 (mod 9663676416), clock 30, endpoint 333010757 + 1162261467 z. -/
def route415 : Chain :=
  ⟨⟨2768833234, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2768833234 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 2403638 (mod 8388608): B = 2768991058 (mod 9663676416), clock 30, endpoint 333029738 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨2768991058, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2768991058 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 2404094 (mod 8388608): B = 2769516370 (mod 9663676416), clock 30, endpoint 333092918 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨2769516370, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2769516370 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 2404837 (mod 8388608): B = 2770372306 (mod 9663676416), clock 30, endpoint 999587585 + 3486784401 z. -/
def route418 : Chain :=
  ⟨⟨2770372306, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2770372306 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 2405105 (mod 8388608): B = 2770681042 (mod 9663676416), clock 30, endpoint 333232994 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨2770681042, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2770681042 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 2405523 (mod 8388608): B = 2771162578 (mod 9663676416), clock 30, endpoint 333290909 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨2771162578, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2771162578 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 2405568 (mod 8388608): B = 2771214418 (mod 9663676416), clock 30, endpoint 333297143 + 1162261467 z. -/
def route421 : Chain :=
  ⟨⟨2771214418, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2771214418 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 2406260 (mod 8388608): B = 2772011602 (mod 9663676416), clock 30, endpoint 333393023 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨2772011602, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2772011602 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 2406878 (mod 8388608): B = 2772723538 (mod 9663676416), clock 30, endpoint 12351062 + 43046721 z. -/
def route423 : Chain :=
  ⟨⟨2772723538, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2772723538 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 2407110 (mod 8388608): B = 2772990802 (mod 9663676416), clock 30, endpoint 37056755 + 129140163 z. -/
def route424 : Chain :=
  ⟨⟨2772990802, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2772990802 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 2407222 (mod 8388608): B = 2773119826 (mod 9663676416), clock 30, endpoint 9005210336 + 31381059609 z. -/
def route425 : Chain :=
  ⟨⟨2773119826, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2773119826 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 2408330 (mod 8388608): B = 2774396242 (mod 9663676416), clock 30, endpoint 1001039474 + 3486784401 z. -/
def route426 : Chain :=
  ⟨⟨2774396242, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2774396242 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 2408897 (mod 8388608): B = 2775049426 (mod 9663676416), clock 30, endpoint 333758384 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨2775049426, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2775049426 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 2409478 (mod 8388608): B = 2775718738 (mod 9663676416), clock 30, endpoint 111279629 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨2775718738, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2775718738 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 2409732 (mod 8388608): B = 2776011346 (mod 9663676416), clock 30, endpoint 37097120 + 129140163 z. -/
def route429 : Chain :=
  ⟨⟨2776011346, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2776011346 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 2410086 (mod 8388608): B = 2776419154 (mod 9663676416), clock 30, endpoint 111307709 + 387420489 z. -/
def route430 : Chain :=
  ⟨⟨2776419154, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2776419154 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 2410302 (mod 8388608): B = 2776667986 (mod 9663676416), clock 30, endpoint 37105895 + 129140163 z. -/
def route431 : Chain :=
  ⟨⟨2776667986, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2776667986 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 2410435 (mod 8388608): B = 2776821202 (mod 9663676416), clock 30, endpoint 111323828 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨2776821202, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2776821202 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 2410456 (mod 8388608): B = 2776845394 (mod 9663676416), clock 30, endpoint 333974387 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨2776845394, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2776845394 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 2410855 (mod 8388608): B = 2777305042 (mod 9663676416), clock 30, endpoint 1002089009 + 3486784401 z. -/
def route434 : Chain :=
  ⟨⟨2777305042, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2777305042 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 2411371 (mod 8388608): B = 2777899474 (mod 9663676416), clock 30, endpoint 111367055 + 387420489 z. -/
def route435 : Chain :=
  ⟨⟨2777899474, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2777899474 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 2411379 (mod 8388608): B = 2777908690 (mod 9663676416), clock 30, endpoint 111367424 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨2777908690, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2777908690 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 2411763 (mod 8388608): B = 2778351058 (mod 9663676416), clock 30, endpoint 334155476 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨2778351058, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2778351058 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 2412014 (mod 8388608): B = 2778640210 (mod 9663676416), clock 30, endpoint 334190252 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨2778640210, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2778640210 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 2412199 (mod 8388608): B = 2778853330 (mod 9663676416), clock 30, endpoint 334215884 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨2778853330, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2778853330 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 2412498 (mod 8388608): B = 2779197778 (mod 9663676416), clock 30, endpoint 334257311 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨2779197778, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779197778 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 2412546 (mod 8388608): B = 2779253074 (mod 9663676416), clock 30, endpoint 334263962 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨2779253074, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779253074 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 2412671 (mod 8388608): B = 2779397074 (mod 9663676416), clock 30, endpoint 111427094 + 387420489 z. -/
def route442 : Chain :=
  ⟨⟨2779397074, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779397074 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 2412785 (mod 8388608): B = 2779528402 (mod 9663676416), clock 30, endpoint 111432359 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨2779528402, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779528402 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 2412891 (mod 8388608): B = 2779650514 (mod 9663676416), clock 30, endpoint 111437255 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨2779650514, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779650514 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 2412903 (mod 8388608): B = 2779664338 (mod 9663676416), clock 30, endpoint 334313426 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨2779664338, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779664338 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 2412975 (mod 8388608): B = 2779747282 (mod 9663676416), clock 30, endpoint 111441134 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨2779747282, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779747282 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 2413005 (mod 8388608): B = 2779781842 (mod 9663676416), clock 30, endpoint 111442520 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨2779781842, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779781842 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 2413006 (mod 8388608): B = 2779782994 (mod 9663676416), clock 30, endpoint 1002983087 + 3486784401 z. -/
def route448 : Chain :=
  ⟨⟨2779782994, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779782994 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 2413363 (mod 8388608): B = 2780194258 (mod 9663676416), clock 30, endpoint 1003131476 + 3486784401 z. -/
def route449 : Chain :=
  ⟨⟨2780194258, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2780194258 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 2413378 (mod 8388608): B = 2780211538 (mod 9663676416), clock 30, endpoint 111459746 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨2780211538, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2780211538 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 2413606 (mod 8388608): B = 2780474194 (mod 9663676416), clock 30, endpoint 111470276 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨2780474194, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2780474194 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 2414039 (mod 8388608): B = 2780973010 (mod 9663676416), clock 30, endpoint 111490274 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨2780973010, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2780973010 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 2414328 (mod 8388608): B = 2781305938 (mod 9663676416), clock 30, endpoint 111503621 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨2781305938, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2781305938 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 2414406 (mod 8388608): B = 2781395794 (mod 9663676416), clock 30, endpoint 37169075 + 129140163 z. -/
def route454 : Chain :=
  ⟨⟨2781395794, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2781395794 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 2414457 (mod 8388608): B = 2781454546 (mod 9663676416), clock 30, endpoint 4129985 + 14348907 z. -/
def route455 : Chain :=
  ⟨⟨2781454546, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2781454546 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 2414703 (mod 8388608): B = 2781737938 (mod 9663676416), clock 30, endpoint 37173647 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨2781737938, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2781737938 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 2415316 (mod 8388608): B = 2782444114 (mod 9663676416), clock 30, endpoint 111549251 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨2782444114, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2782444114 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 2415601 (mod 8388608): B = 2782772434 (mod 9663676416), clock 30, endpoint 334687241 + 1162261467 z. -/
def route458 : Chain :=
  ⟨⟨2782772434, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2782772434 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 2415757 (mod 8388608): B = 2782952146 (mod 9663676416), clock 30, endpoint 37189874 + 129140163 z. -/
def route459 : Chain :=
  ⟨⟨2782952146, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2782952146 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 2415929 (mod 8388608): B = 2783150290 (mod 9663676416), clock 30, endpoint 111577562 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨2783150290, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2783150290 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 2417244 (mod 8388608): B = 2784665170 (mod 9663676416), clock 30, endpoint 111638294 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨2784665170, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2784665170 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 2417771 (mod 8388608): B = 2785272274 (mod 9663676416), clock 30, endpoint 111662633 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨2785272274, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2785272274 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 2417893 (mod 8388608): B = 2785412818 (mod 9663676416), clock 30, endpoint 1005014405 + 3486784401 z. -/
def route463 : Chain :=
  ⟨⟨2785412818, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2785412818 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 2418030 (mod 8388608): B = 2785570642 (mod 9663676416), clock 30, endpoint 1005071348 + 3486784401 z. -/
def route464 : Chain :=
  ⟨⟨2785570642, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2785570642 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 2418047 (mod 8388608): B = 2785590226 (mod 9663676416), clock 30, endpoint 37225127 + 129140163 z. -/
def route465 : Chain :=
  ⟨⟨2785590226, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2785590226 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 2418387 (mod 8388608): B = 2785981906 (mod 9663676416), clock 30, endpoint 1005219740 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨2785981906, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2785981906 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 2418402 (mod 8388608): B = 2785999186 (mod 9663676416), clock 30, endpoint 111691775 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨2785999186, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2785999186 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 2418434 (mod 8388608): B = 2786036050 (mod 9663676416), clock 30, endpoint 335079758 + 1162261467 z. -/
def route468 : Chain :=
  ⟨⟨2786036050, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2786036050 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 2418667 (mod 8388608): B = 2786304466 (mod 9663676416), clock 30, endpoint 335112041 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨2786304466, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2786304466 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 2418921 (mod 8388608): B = 2786597074 (mod 9663676416), clock 30, endpoint 37238582 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨2786597074, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2786597074 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 2418928 (mod 8388608): B = 2786605138 (mod 9663676416), clock 30, endpoint 37238690 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨2786605138, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2786605138 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 2418938 (mod 8388608): B = 2786616658 (mod 9663676416), clock 30, endpoint 335149589 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨2786616658, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2786616658 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 2419415 (mod 8388608): B = 2787166162 (mod 9663676416), clock 30, endpoint 37246187 + 129140163 z. -/
def route473 : Chain :=
  ⟨⟨2787166162, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2787166162 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 2419838 (mod 8388608): B = 2787653458 (mod 9663676416), clock 30, endpoint 111758096 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨2787653458, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2787653458 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 2419922 (mod 8388608): B = 2787750226 (mod 9663676416), clock 30, endpoint 111761975 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨2787750226, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2787750226 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 2420078 (mod 8388608): B = 2787929938 (mod 9663676416), clock 30, endpoint 335307539 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨2787929938, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2787929938 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 2420503 (mod 8388608): B = 2788419538 (mod 9663676416), clock 30, endpoint 335366426 + 1162261467 z. -/
def route477 : Chain :=
  ⟨⟨2788419538, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2788419538 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 2420785 (mod 8388608): B = 2788744402 (mod 9663676416), clock 30, endpoint 335405495 + 1162261467 z. -/
def route478 : Chain :=
  ⟨⟨2788744402, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2788744402 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 2421176 (mod 8388608): B = 2789194834 (mod 9663676416), clock 30, endpoint 111819890 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨2789194834, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2789194834 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 2421431 (mod 8388608): B = 2789488594 (mod 9663676416), clock 30, endpoint 335495000 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨2789488594, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2789488594 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 2421999 (mod 8388608): B = 2790142930 (mod 9663676416), clock 30, endpoint 37285967 + 129140163 z. -/
def route481 : Chain :=
  ⟨⟨2790142930, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2790142930 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 2422757 (mod 8388608): B = 2791016146 (mod 9663676416), clock 30, endpoint 111892907 + 387420489 z. -/
def route482 : Chain :=
  ⟨⟨2791016146, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2791016146 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 2423534 (mod 8388608): B = 2791911250 (mod 9663676416), clock 30, endpoint 335786375 + 1162261467 z. -/
def route483 : Chain :=
  ⟨⟨2791911250, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2791911250 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 2423890 (mod 8388608): B = 2792321362 (mod 9663676416), clock 30, endpoint 1007507099 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨2792321362, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2792321362 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 2423974 (mod 8388608): B = 2792418130 (mod 9663676416), clock 30, endpoint 335847338 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨2792418130, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2792418130 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 2424270 (mod 8388608): B = 2792759122 (mod 9663676416), clock 30, endpoint 1007665049 + 3486784401 z. -/
def route486 : Chain :=
  ⟨⟨2792759122, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2792759122 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 2424935 (mod 8388608): B = 2793525202 (mod 9663676416), clock 30, endpoint 3023824385 + 10460353203 z. -/
def route487 : Chain :=
  ⟨⟨2793525202, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2793525202 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 2425096 (mod 8388608): B = 2793710674 (mod 9663676416), clock 30, endpoint 1008008381 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨2793710674, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2793710674 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 2425222 (mod 8388608): B = 2793855826 (mod 9663676416), clock 30, endpoint 37335584 + 129140163 z. -/
def route489 : Chain :=
  ⟨⟨2793855826, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2793855826 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 2426423 (mod 8388608): B = 2795239378 (mod 9663676416), clock 30, endpoint 12451358 + 43046721 z. -/
def route490 : Chain :=
  ⟨⟨2795239378, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2795239378 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 2426488 (mod 8388608): B = 2795314258 (mod 9663676416), clock 30, endpoint 112065221 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨2795314258, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2795314258 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 2427241 (mod 8388608): B = 2796181714 (mod 9663676416), clock 30, endpoint 112099997 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨2796181714, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796181714 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 2427293 (mod 8388608): B = 2796241618 (mod 9663676416), clock 30, endpoint 112102400 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨2796241618, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796241618 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 2427507 (mod 8388608): B = 2796488146 (mod 9663676416), clock 30, endpoint 112112282 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨2796488146, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2796488146 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 2428051 (mod 8388608): B = 2797114834 (mod 9663676416), clock 30, endpoint 336412217 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨2797114834, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2797114834 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 2428155 (mod 8388608): B = 2797234642 (mod 9663676416), clock 30, endpoint 37380737 + 129140163 z. -/
def route496 : Chain :=
  ⟨⟨2797234642, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2797234642 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 2428264 (mod 8388608): B = 2797360210 (mod 9663676416), clock 30, endpoint 336441728 + 1162261467 z. -/
def route497 : Chain :=
  ⟨⟨2797360210, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2797360210 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 2428302 (mod 8388608): B = 2797403986 (mod 9663676416), clock 30, endpoint 336446993 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨2797403986, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2797403986 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 2428655 (mod 8388608): B = 2797810642 (mod 9663676416), clock 30, endpoint 112165301 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨2797810642, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2797810642 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 2428715 (mod 8388608): B = 2797879762 (mod 9663676416), clock 30, endpoint 336504215 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨2797879762, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2797879762 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 2428870 (mod 8388608): B = 2798058322 (mod 9663676416), clock 30, endpoint 37391744 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨2798058322, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2798058322 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 2429362 (mod 8388608): B = 2798625106 (mod 9663676416), clock 30, endpoint 112197953 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨2798625106, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2798625106 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 2429400 (mod 8388608): B = 2798668882 (mod 9663676416), clock 30, endpoint 112199708 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨2798668882, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2798668882 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 2429491 (mod 8388608): B = 2798773714 (mod 9663676416), clock 30, endpoint 112203911 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨2798773714, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2798773714 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 2429567 (mod 8388608): B = 2798861266 (mod 9663676416), clock 30, endpoint 112207421 + 387420489 z. -/
def route505 : Chain :=
  ⟨⟨2798861266, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2798861266 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 2429704 (mod 8388608): B = 2799019090 (mod 9663676416), clock 30, endpoint 112213748 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨2799019090, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2799019090 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 2429871 (mod 8388608): B = 2799211474 (mod 9663676416), clock 30, endpoint 112221461 + 387420489 z. -/
def route507 : Chain :=
  ⟨⟨2799211474, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2799211474 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 2429958 (mod 8388608): B = 2799311698 (mod 9663676416), clock 30, endpoint 336676439 + 1162261467 z. -/
def route508 : Chain :=
  ⟨⟨2799311698, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2799311698 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 2430144 (mod 8388608): B = 2799525970 (mod 9663676416), clock 30, endpoint 336702206 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨2799525970, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2799525970 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 2430833 (mod 8388608): B = 2800319698 (mod 9663676416), clock 30, endpoint 336797669 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨2800319698, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2800319698 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 2431024 (mod 8388608): B = 2800539730 (mod 9663676416), clock 30, endpoint 112274711 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨2800539730, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2800539730 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 2431117 (mod 8388608): B = 2800646866 (mod 9663676416), clock 30, endpoint 112279007 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨2800646866, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2800646866 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 2431122 (mod 8388608): B = 2800652626 (mod 9663676416), clock 30, endpoint 3031539392 + 10460353203 z. -/
def route513 : Chain :=
  ⟨⟨2800652626, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2800652626 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 2431333 (mod 8388608): B = 2800895698 (mod 9663676416), clock 30, endpoint 37429661 + 129140163 z. -/
def route514 : Chain :=
  ⟨⟨2800895698, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2800895698 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 2432471 (mod 8388608): B = 2802206674 (mod 9663676416), clock 30, endpoint 1011073853 + 3486784401 z. -/
def route515 : Chain :=
  ⟨⟨2802206674, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2802206674 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 2432891 (mod 8388608): B = 2802690514 (mod 9663676416), clock 30, endpoint 12484550 + 43046721 z. -/
def route516 : Chain :=
  ⟨⟨2802690514, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2802690514 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 2432979 (mod 8388608): B = 2802791890 (mod 9663676416), clock 30, endpoint 112365002 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨2802791890, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2802791890 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 2433314 (mod 8388608): B = 2803177810 (mod 9663676416), clock 30, endpoint 112380473 + 387420489 z. -/
def route518 : Chain :=
  ⟨⟨2803177810, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2803177810 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 2433326 (mod 8388608): B = 2803191634 (mod 9663676416), clock 30, endpoint 337143080 + 1162261467 z. -/
def route519 : Chain :=
  ⟨⟨2803191634, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2803191634 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 2433349 (mod 8388608): B = 2803218130 (mod 9663676416), clock 30, endpoint 112382093 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨2803218130, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2803218130 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 2433554 (mod 8388608): B = 2803454290 (mod 9663676416), clock 30, endpoint 337174670 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨2803454290, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2803454290 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 2433603 (mod 8388608): B = 2803510738 (mod 9663676416), clock 30, endpoint 112393820 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨2803510738, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2803510738 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 2433605 (mod 8388608): B = 2803513042 (mod 9663676416), clock 30, endpoint 12488213 + 43046721 z. -/
def route523 : Chain :=
  ⟨⟨2803513042, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2803513042 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 2433960 (mod 8388608): B = 2803922002 (mod 9663676416), clock 30, endpoint 112410308 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨2803922002, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2803922002 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 2434461 (mod 8388608): B = 2804499154 (mod 9663676416), clock 30, endpoint 112433447 + 387420489 z. -/
def route525 : Chain :=
  ⟨⟨2804499154, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2804499154 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 2434470 (mod 8388608): B = 2804509522 (mod 9663676416), clock 30, endpoint 1011904751 + 3486784401 z. -/
def route526 : Chain :=
  ⟨⟨2804509522, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2804509522 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 2434531 (mod 8388608): B = 2804579794 (mod 9663676416), clock 30, endpoint 12492965 + 43046721 z. -/
def route527 : Chain :=
  ⟨⟨2804579794, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2804579794 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 2434576 (mod 8388608): B = 2804631634 (mod 9663676416), clock 30, endpoint 112438757 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨2804631634, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2804631634 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 2434766 (mod 8388608): B = 2804850514 (mod 9663676416), clock 30, endpoint 112447532 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨2804850514, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2804850514 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 2434789 (mod 8388608): B = 2804877010 (mod 9663676416), clock 30, endpoint 1012037348 + 3486784401 z. -/
def route530 : Chain :=
  ⟨⟨2804877010, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2804877010 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 2435390 (mod 8388608): B = 2805569362 (mod 9663676416), clock 30, endpoint 337429052 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨2805569362, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2805569362 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 2435640 (mod 8388608): B = 2805857362 (mod 9663676416), clock 30, endpoint 112487897 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨2805857362, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2805857362 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 2435878 (mod 8388608): B = 2806131538 (mod 9663676416), clock 30, endpoint 12499877 + 43046721 z. -/
def route533 : Chain :=
  ⟨⟨2806131538, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2806131538 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 2435906 (mod 8388608): B = 2806163794 (mod 9663676416), clock 30, endpoint 112500182 + 387420489 z. -/
def route534 : Chain :=
  ⟨⟨2806163794, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2806163794 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 2436134 (mod 8388608): B = 2806426450 (mod 9663676416), clock 30, endpoint 112510712 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨2806426450, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2806426450 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 2436465 (mod 8388608): B = 2806807762 (mod 9663676416), clock 30, endpoint 337577996 + 1162261467 z. -/
def route536 : Chain :=
  ⟨⟨2806807762, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2806807762 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 2436926 (mod 8388608): B = 2807338834 (mod 9663676416), clock 30, endpoint 37515764 + 129140163 z. -/
def route537 : Chain :=
  ⟨⟨2807338834, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2807338834 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 2437297 (mod 8388608): B = 2807766226 (mod 9663676416), clock 30, endpoint 112564424 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨2807766226, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2807766226 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 2437384 (mod 8388608): B = 2807866450 (mod 9663676416), clock 30, endpoint 337705325 + 1162261467 z. -/
def route539 : Chain :=
  ⟨⟨2807866450, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2807866450 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 2437395 (mod 8388608): B = 2807879122 (mod 9663676416), clock 30, endpoint 12507662 + 43046721 z. -/
def route540 : Chain :=
  ⟨⟨2807879122, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2807879122 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 2437603 (mod 8388608): B = 2808118738 (mod 9663676416), clock 30, endpoint 337735676 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨2808118738, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2808118738 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 2437975 (mod 8388608): B = 2808547282 (mod 9663676416), clock 30, endpoint 337787210 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨2808547282, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2808547282 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 2438056 (mod 8388608): B = 2808640594 (mod 9663676416), clock 30, endpoint 337798433 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨2808640594, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2808640594 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 2438834 (mod 8388608): B = 2809536850 (mod 9663676416), clock 30, endpoint 337906226 + 1162261467 z. -/
def route544 : Chain :=
  ⟨⟨2809536850, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809536850 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 2439007 (mod 8388608): B = 2809736146 (mod 9663676416), clock 30, endpoint 112643399 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨2809736146, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809736146 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 2439230 (mod 8388608): B = 2809993042 (mod 9663676416), clock 30, endpoint 37551233 + 129140163 z. -/
def route546 : Chain :=
  ⟨⟨2809993042, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809993042 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 2439722 (mod 8388608): B = 2810559826 (mod 9663676416), clock 30, endpoint 1014087782 + 3486784401 z. -/
def route547 : Chain :=
  ⟨⟨2810559826, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2810559826 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 2440446 (mod 8388608): B = 2811393874 (mod 9663676416), clock 30, endpoint 37569953 + 129140163 z. -/
def route548 : Chain :=
  ⟨⟨2811393874, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2811393874 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 2440558 (mod 8388608): B = 2811522898 (mod 9663676416), clock 30, endpoint 1014435272 + 3486784401 z. -/
def route549 : Chain :=
  ⟨⟨2811522898, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2811522898 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 2440831 (mod 8388608): B = 2811837394 (mod 9663676416), clock 30, endpoint 1014548753 + 3486784401 z. -/
def route550 : Chain :=
  ⟨⟨2811837394, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2811837394 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 2441030 (mod 8388608): B = 2812066642 (mod 9663676416), clock 30, endpoint 37578944 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨2812066642, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2812066642 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 2441054 (mod 8388608): B = 2812094290 (mod 9663676416), clock 30, endpoint 37579313 + 129140163 z. -/
def route552 : Chain :=
  ⟨⟨2812094290, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2812094290 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 2441348 (mod 8388608): B = 2812432978 (mod 9663676416), clock 30, endpoint 112751516 + 387420489 z. -/
def route553 : Chain :=
  ⟨⟨2812432978, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2812432978 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 2442275 (mod 8388608): B = 2813500882 (mod 9663676416), clock 30, endpoint 112794329 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨2813500882, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2813500882 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 2443060 (mod 8388608): B = 2814405202 (mod 9663676416), clock 30, endpoint 12536732 + 43046721 z. -/
def route555 : Chain :=
  ⟨⟨2814405202, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2814405202 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 2443073 (mod 8388608): B = 2814420178 (mod 9663676416), clock 30, endpoint 112831184 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨2814420178, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2814420178 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 2443111 (mod 8388608): B = 2814463954 (mod 9663676416), clock 30, endpoint 112832939 + 387420489 z. -/
def route557 : Chain :=
  ⟨⟨2814463954, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2814463954 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 2443313 (mod 8388608): B = 2814696658 (mod 9663676416), clock 30, endpoint 338526803 + 1162261467 z. -/
def route558 : Chain :=
  ⟨⟨2814696658, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2814696658 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 2443537 (mod 8388608): B = 2814954706 (mod 9663676416), clock 30, endpoint 112852613 + 387420489 z. -/
def route559 : Chain :=
  ⟨⟨2814954706, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2814954706 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 2444096 (mod 8388608): B = 2815598674 (mod 9663676416), clock 30, endpoint 338635289 + 1162261467 z. -/
def route560 : Chain :=
  ⟨⟨2815598674, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2815598674 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 2444248 (mod 8388608): B = 2815773778 (mod 9663676416), clock 30, endpoint 338656349 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨2815773778, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2815773778 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 2444339 (mod 8388608): B = 2815878610 (mod 9663676416), clock 30, endpoint 338668958 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨2815878610, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2815878610 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 2444639 (mod 8388608): B = 2816224210 (mod 9663676416), clock 30, endpoint 112903508 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨2816224210, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2816224210 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 2444905 (mod 8388608): B = 2816530642 (mod 9663676416), clock 30, endpoint 112915793 + 387420489 z. -/
def route564 : Chain :=
  ⟨⟨2816530642, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2816530642 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 2445127 (mod 8388608): B = 2816786386 (mod 9663676416), clock 30, endpoint 37642016 + 129140163 z. -/
def route565 : Chain :=
  ⟨⟨2816786386, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2816786386 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 2445555 (mod 8388608): B = 2817279442 (mod 9663676416), clock 30, endpoint 338837438 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨2817279442, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2817279442 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 2445711 (mod 8388608): B = 2817459154 (mod 9663676416), clock 30, endpoint 37651007 + 129140163 z. -/
def route567 : Chain :=
  ⟨⟨2817459154, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2817459154 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 2446747 (mod 8388608): B = 2818652626 (mod 9663676416), clock 30, endpoint 37666955 + 129140163 z. -/
def route568 : Chain :=
  ⟨⟨2818652626, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2818652626 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 2447106 (mod 8388608): B = 2819066194 (mod 9663676416), clock 30, endpoint 3051470981 + 10460353203 z. -/
def route569 : Chain :=
  ⟨⟨2819066194, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2819066194 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 2447919 (mod 8388608): B = 2820002770 (mod 9663676416), clock 30, endpoint 339164975 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨2820002770, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2820002770 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 2447955 (mod 8388608): B = 2820044242 (mod 9663676416), clock 30, endpoint 12561851 + 43046721 z. -/
def route571 : Chain :=
  ⟨⟨2820044242, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2820044242 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 2448229 (mod 8388608): B = 2820359890 (mod 9663676416), clock 30, endpoint 37689770 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨2820359890, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2820359890 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 2448855 (mod 8388608): B = 2821081042 (mod 9663676416), clock 30, endpoint 3053651933 + 10460353203 z. -/
def route573 : Chain :=
  ⟨⟨2821081042, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2821081042 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 2449678 (mod 8388608): B = 2822029138 (mod 9663676416), clock 30, endpoint 113136230 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨2822029138, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822029138 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 2449875 (mod 8388608): B = 2822256082 (mod 9663676416), clock 30, endpoint 339435983 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨2822256082, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822256082 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 2450053 (mod 8388608): B = 2822461138 (mod 9663676416), clock 30, endpoint 37717850 + 129140163 z. -/
def route576 : Chain :=
  ⟨⟨2822461138, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822461138 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 2450158 (mod 8388608): B = 2822582098 (mod 9663676416), clock 30, endpoint 339475193 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨2822582098, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822582098 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 2450222 (mod 8388608): B = 2822655826 (mod 9663676416), clock 30, endpoint 339484061 + 1162261467 z. -/
def route578 : Chain :=
  ⟨⟨2822655826, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822655826 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 2450228 (mod 8388608): B = 2822662738 (mod 9663676416), clock 30, endpoint 12573515 + 43046721 z. -/
def route579 : Chain :=
  ⟨⟨2822662738, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822662738 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 2450349 (mod 8388608): B = 2822802130 (mod 9663676416), clock 30, endpoint 12574136 + 43046721 z. -/
def route580 : Chain :=
  ⟨⟨2822802130, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822802130 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 2450704 (mod 8388608): B = 2823211090 (mod 9663676416), clock 30, endpoint 113183615 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨2823211090, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823211090 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 2450782 (mod 8388608): B = 2823300946 (mod 9663676416), clock 30, endpoint 339561650 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨2823300946, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823300946 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 2450851 (mod 8388608): B = 2823380434 (mod 9663676416), clock 30, endpoint 37730135 + 129140163 z. -/
def route583 : Chain :=
  ⟨⟨2823380434, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823380434 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 2451046 (mod 8388608): B = 2823605074 (mod 9663676416), clock 30, endpoint 113199410 + 387420489 z. -/
def route584 : Chain :=
  ⟨⟨2823605074, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823605074 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 2451205 (mod 8388608): B = 2823788242 (mod 9663676416), clock 30, endpoint 113206754 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨2823788242, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823788242 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 2451242 (mod 8388608): B = 2823830866 (mod 9663676416), clock 30, endpoint 1018876151 + 3486784401 z. -/
def route586 : Chain :=
  ⟨⟨2823830866, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823830866 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 2451244 (mod 8388608): B = 2823833170 (mod 9663676416), clock 30, endpoint 113208554 + 387420489 z. -/
def route587 : Chain :=
  ⟨⟨2823833170, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823833170 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 2451586 (mod 8388608): B = 2824227154 (mod 9663676416), clock 30, endpoint 113224349 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨2824227154, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2824227154 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 2451608 (mod 8388608): B = 2824252498 (mod 9663676416), clock 30, endpoint 339676094 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨2824252498, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2824252498 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 2452198 (mod 8388608): B = 2824932178 (mod 9663676416), clock 30, endpoint 339757841 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨2824932178, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2824932178 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 2452206 (mod 8388608): B = 2824941394 (mod 9663676416), clock 30, endpoint 3057830534 + 10460353203 z. -/
def route591 : Chain :=
  ⟨⟨2824941394, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2824941394 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 2452335 (mod 8388608): B = 2825090002 (mod 9663676416), clock 30, endpoint 339776822 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨2825090002, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2825090002 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 2452520 (mod 8388608): B = 2825303122 (mod 9663676416), clock 30, endpoint 339802454 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨2825303122, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2825303122 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 2452536 (mod 8388608): B = 2825321554 (mod 9663676416), clock 30, endpoint 113268224 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨2825321554, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2825321554 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 2454782 (mod 8388608): B = 2827908946 (mod 9663676416), clock 30, endpoint 340115861 + 1162261467 z. -/
def route595 : Chain :=
  ⟨⟨2827908946, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2827908946 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 2454894 (mod 8388608): B = 2828037970 (mod 9663676416), clock 30, endpoint 340131377 + 1162261467 z. -/
def route596 : Chain :=
  ⟨⟨2828037970, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2828037970 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 2455426 (mod 8388608): B = 2828650834 (mod 9663676416), clock 30, endpoint 340205087 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨2828650834, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2828650834 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 2455502 (mod 8388608): B = 2828738386 (mod 9663676416), clock 30, endpoint 340215617 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨2828738386, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2828738386 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 2455599 (mod 8388608): B = 2828850130 (mod 9663676416), clock 30, endpoint 113409686 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨2828850130, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2828850130 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 2455706 (mod 8388608): B = 2828973394 (mod 9663676416), clock 30, endpoint 1020731645 + 3486784401 z. -/
def route600 : Chain :=
  ⟨⟨2828973394, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2828973394 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 2455744 (mod 8388608): B = 2829017170 (mod 9663676416), clock 30, endpoint 1020747440 + 3486784401 z. -/
def route601 : Chain :=
  ⟨⟨2829017170, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2829017170 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 2456276 (mod 8388608): B = 2829630034 (mod 9663676416), clock 30, endpoint 1020968570 + 3486784401 z. -/
def route602 : Chain :=
  ⟨⟨2829630034, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2829630034 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 2456494 (mod 8388608): B = 2829881170 (mod 9663676416), clock 30, endpoint 1021059182 + 3486784401 z. -/
def route603 : Chain :=
  ⟨⟨2829881170, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2829881170 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 2456760 (mod 8388608): B = 2830187602 (mod 9663676416), clock 30, endpoint 1021169747 + 3486784401 z. -/
def route604 : Chain :=
  ⟨⟨2830187602, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2830187602 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 2457126 (mod 8388608): B = 2830609234 (mod 9663676416), clock 30, endpoint 113480210 + 387420489 z. -/
def route605 : Chain :=
  ⟨⟨2830609234, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2830609234 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 2457912 (mod 8388608): B = 2831514706 (mod 9663676416), clock 30, endpoint 37838837 + 129140163 z. -/
def route606 : Chain :=
  ⟨⟨2831514706, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2831514706 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 2458803 (mod 8388608): B = 2832541138 (mod 9663676416), clock 30, endpoint 340672979 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨2832541138, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2832541138 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 2459007 (mod 8388608): B = 2832776146 (mod 9663676416), clock 30, endpoint 340701248 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨2832776146, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2832776146 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 2459021 (mod 8388608): B = 2832792274 (mod 9663676416), clock 30, endpoint 37855910 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨2832792274, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2832792274 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 2459462 (mod 8388608): B = 2833300306 (mod 9663676416), clock 30, endpoint 12620900 + 43046721 z. -/
def route610 : Chain :=
  ⟨⟨2833300306, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2833300306 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 2459749 (mod 8388608): B = 2833630930 (mod 9663676416), clock 30, endpoint 113601350 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨2833630930, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2833630930 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 2460015 (mod 8388608): B = 2833937362 (mod 9663676416), clock 30, endpoint 113613635 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨2833937362, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2833937362 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 2460042 (mod 8388608): B = 2833968466 (mod 9663676416), clock 30, endpoint 340844645 + 1162261467 z. -/
def route613 : Chain :=
  ⟨⟨2833968466, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2833968466 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 2460689 (mod 8388608): B = 2834713810 (mod 9663676416), clock 30, endpoint 113644763 + 387420489 z. -/
def route614 : Chain :=
  ⟨⟨2834713810, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2834713810 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 2460721 (mod 8388608): B = 2834750674 (mod 9663676416), clock 30, endpoint 340938722 + 1162261467 z. -/
def route615 : Chain :=
  ⟨⟨2834750674, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2834750674 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 2460851 (mod 8388608): B = 2834900434 (mod 9663676416), clock 30, endpoint 113652245 + 387420489 z. -/
def route616 : Chain :=
  ⟨⟨2834900434, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2834900434 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 2462046 (mod 8388608): B = 2836277074 (mod 9663676416), clock 30, endpoint 341122304 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨2836277074, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2836277074 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 2462191 (mod 8388608): B = 2836444114 (mod 9663676416), clock 30, endpoint 12634904 + 43046721 z. -/
def route618 : Chain :=
  ⟨⟨2836444114, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2836444114 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 2462485 (mod 8388608): B = 2836782802 (mod 9663676416), clock 30, endpoint 113727710 + 387420489 z. -/
def route619 : Chain :=
  ⟨⟨2836782802, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2836782802 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 2462755 (mod 8388608): B = 2837093842 (mod 9663676416), clock 30, endpoint 341220539 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨2837093842, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2837093842 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 2462893 (mod 8388608): B = 2837252818 (mod 9663676416), clock 30, endpoint 113746553 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨2837252818, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2837252818 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 2462895 (mod 8388608): B = 2837255122 (mod 9663676416), clock 30, endpoint 113746646 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨2837255122, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2837255122 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 2462933 (mod 8388608): B = 2837298898 (mod 9663676416), clock 30, endpoint 113748401 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨2837298898, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2837298898 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 2463567 (mod 8388608): B = 2838029266 (mod 9663676416), clock 30, endpoint 37925894 + 129140163 z. -/
def route624 : Chain :=
  ⟨⟨2838029266, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2838029266 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 2463895 (mod 8388608): B = 2838407122 (mod 9663676416), clock 30, endpoint 341378489 + 1162261467 z. -/
def route625 : Chain :=
  ⟨⟨2838407122, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2838407122 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 2464023 (mod 8388608): B = 2838554578 (mod 9663676416), clock 30, endpoint 37932914 + 129140163 z. -/
def route626 : Chain :=
  ⟨⟨2838554578, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2838554578 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 2464517 (mod 8388608): B = 2839123666 (mod 9663676416), clock 30, endpoint 37940519 + 129140163 z. -/
def route627 : Chain :=
  ⟨⟨2839123666, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839123666 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 2464707 (mod 8388608): B = 2839342546 (mod 9663676416), clock 30, endpoint 37943444 + 129140163 z. -/
def route628 : Chain :=
  ⟨⟨2839342546, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839342546 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 2464819 (mod 8388608): B = 2839471570 (mod 9663676416), clock 30, endpoint 1024519529 + 3486784401 z. -/
def route629 : Chain :=
  ⟨⟨2839471570, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839471570 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 2464973 (mod 8388608): B = 2839648978 (mod 9663676416), clock 30, endpoint 37947539 + 129140163 z. -/
def route630 : Chain :=
  ⟨⟨2839648978, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839648978 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 2465034 (mod 8388608): B = 2839719250 (mod 9663676416), clock 30, endpoint 12649493 + 43046721 z. -/
def route631 : Chain :=
  ⟨⟨2839719250, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839719250 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 2465047 (mod 8388608): B = 2839734226 (mod 9663676416), clock 30, endpoint 1024614299 + 3486784401 z. -/
def route632 : Chain :=
  ⟨⟨2839734226, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839734226 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 2465075 (mod 8388608): B = 2839766482 (mod 9663676416), clock 30, endpoint 1024625936 + 3486784401 z. -/
def route633 : Chain :=
  ⟨⟨2839766482, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839766482 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 2465610 (mod 8388608): B = 2840382802 (mod 9663676416), clock 30, endpoint 341616104 + 1162261467 z. -/
def route634 : Chain :=
  ⟨⟨2840382802, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2840382802 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 2466111 (mod 8388608): B = 2840959954 (mod 9663676416), clock 30, endpoint 1025056559 + 3486784401 z. -/
def route635 : Chain :=
  ⟨⟨2840959954, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2840959954 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 2466434 (mod 8388608): B = 2841332050 (mod 9663676416), clock 30, endpoint 341730272 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨2841332050, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2841332050 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 2466614 (mod 8388608): B = 2841539410 (mod 9663676416), clock 30, endpoint 341755211 + 1162261467 z. -/
def route637 : Chain :=
  ⟨⟨2841539410, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2841539410 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 2466652 (mod 8388608): B = 2841583186 (mod 9663676416), clock 30, endpoint 37973387 + 129140163 z. -/
def route638 : Chain :=
  ⟨⟨2841583186, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2841583186 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 2466745 (mod 8388608): B = 2841690322 (mod 9663676416), clock 30, endpoint 341773364 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨2841690322, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2841690322 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 2466802 (mod 8388608): B = 2841755986 (mod 9663676416), clock 30, endpoint 113927087 + 387420489 z. -/
def route640 : Chain :=
  ⟨⟨2841755986, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2841755986 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 2467054 (mod 8388608): B = 2842046290 (mod 9663676416), clock 30, endpoint 341816174 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨2842046290, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842046290 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 2467129 (mod 8388608): B = 2842132690 (mod 9663676416), clock 30, endpoint 113942189 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨2842132690, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842132690 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 2467304 (mod 8388608): B = 2842334290 (mod 9663676416), clock 30, endpoint 113950271 + 387420489 z. -/
def route643 : Chain :=
  ⟨⟨2842334290, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842334290 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 2467607 (mod 8388608): B = 2842683346 (mod 9663676416), clock 30, endpoint 113964266 + 387420489 z. -/
def route644 : Chain :=
  ⟨⟨2842683346, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842683346 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 2467688 (mod 8388608): B = 2842776658 (mod 9663676416), clock 30, endpoint 341904017 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨2842776658, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842776658 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 2467798 (mod 8388608): B = 2842903378 (mod 9663676416), clock 30, endpoint 113973086 + 387420489 z. -/
def route646 : Chain :=
  ⟨⟨2842903378, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842903378 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 2467825 (mod 8388608): B = 2842934482 (mod 9663676416), clock 30, endpoint 341922998 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨2842934482, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842934482 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 2467886 (mod 8388608): B = 2843004754 (mod 9663676416), clock 30, endpoint 3077383043 + 10460353203 z. -/
def route648 : Chain :=
  ⟨⟨2843004754, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2843004754 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 2468051 (mod 8388608): B = 2843194834 (mod 9663676416), clock 30, endpoint 37994924 + 129140163 z. -/
def route649 : Chain :=
  ⟨⟨2843194834, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2843194834 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 2468525 (mod 8388608): B = 2843740882 (mod 9663676416), clock 30, endpoint 38002223 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨2843740882, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2843740882 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 2468702 (mod 8388608): B = 2843944786 (mod 9663676416), clock 30, endpoint 114014837 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨2843944786, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2843944786 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 2468710 (mod 8388608): B = 2843954002 (mod 9663676416), clock 30, endpoint 114015206 + 387420489 z. -/
def route652 : Chain :=
  ⟨⟨2843954002, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2843954002 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 2469031 (mod 8388608): B = 2844323794 (mod 9663676416), clock 30, endpoint 342090092 + 1162261467 z. -/
def route653 : Chain :=
  ⟨⟨2844323794, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2844323794 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 2469616 (mod 8388608): B = 2844997714 (mod 9663676416), clock 30, endpoint 38019017 + 129140163 z. -/
def route654 : Chain :=
  ⟨⟨2844997714, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2844997714 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 2469806 (mod 8388608): B = 2845216594 (mod 9663676416), clock 30, endpoint 1026592409 + 3486784401 z. -/
def route655 : Chain :=
  ⟨⟨2845216594, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2845216594 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 2469926 (mod 8388608): B = 2845354834 (mod 9663676416), clock 30, endpoint 114071366 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨2845354834, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2845354834 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 2470802 (mod 8388608): B = 2846363986 (mod 9663676416), clock 30, endpoint 342335468 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨2846363986, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2846363986 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 2471154 (mod 8388608): B = 2846769490 (mod 9663676416), clock 30, endpoint 342384239 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨2846769490, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2846769490 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 2471242 (mod 8388608): B = 2846870866 (mod 9663676416), clock 30, endpoint 342396431 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨2846870866, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2846870866 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 2471426 (mod 8388608): B = 2847082834 (mod 9663676416), clock 30, endpoint 38046881 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨2847082834, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2847082834 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 2471590 (mod 8388608): B = 2847271762 (mod 9663676416), clock 30, endpoint 114148217 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨2847271762, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2847271762 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 2471803 (mod 8388608): B = 2847517138 (mod 9663676416), clock 30, endpoint 38052686 + 129140163 z. -/
def route662 : Chain :=
  ⟨⟨2847517138, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2847517138 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 2472056 (mod 8388608): B = 2847808594 (mod 9663676416), clock 30, endpoint 342509213 + 1162261467 z. -/
def route663 : Chain :=
  ⟨⟨2847808594, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2847808594 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 2472450 (mod 8388608): B = 2848262482 (mod 9663676416), clock 30, endpoint 1027691408 + 3486784401 z. -/
def route664 : Chain :=
  ⟨⟨2848262482, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2848262482 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 2473483 (mod 8388608): B = 2849452498 (mod 9663676416), clock 30, endpoint 114235643 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨2849452498, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2849452498 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 2473855 (mod 8388608): B = 2849881042 (mod 9663676416), clock 30, endpoint 38084276 + 129140163 z. -/
def route666 : Chain :=
  ⟨⟨2849881042, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2849881042 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 2474663 (mod 8388608): B = 2850811858 (mod 9663676416), clock 30, endpoint 342870419 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨2850811858, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2850811858 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 2474737 (mod 8388608): B = 2850897106 (mod 9663676416), clock 30, endpoint 114293558 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨2850897106, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2850897106 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 2475011 (mod 8388608): B = 2851212754 (mod 9663676416), clock 30, endpoint 114306212 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨2851212754, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2851212754 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 2475079 (mod 8388608): B = 2851291090 (mod 9663676416), clock 30, endpoint 114309353 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨2851291090, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2851291090 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 2475847 (mod 8388608): B = 2852175826 (mod 9663676416), clock 30, endpoint 114344822 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨2852175826, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852175826 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 2475971 (mod 8388608): B = 2852318674 (mod 9663676416), clock 30, endpoint 12705617 + 43046721 z. -/
def route672 : Chain :=
  ⟨⟨2852318674, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852318674 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 2475988 (mod 8388608): B = 2852338258 (mod 9663676416), clock 30, endpoint 343054001 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨2852338258, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852338258 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 2476265 (mod 8388608): B = 2852657362 (mod 9663676416), clock 30, endpoint 114364127 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨2852657362, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852657362 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 2476535 (mod 8388608): B = 2852968402 (mod 9663676416), clock 30, endpoint 343129790 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨2852968402, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852968402 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 2476677 (mod 8388608): B = 2853131986 (mod 9663676416), clock 30, endpoint 38127719 + 129140163 z. -/
def route676 : Chain :=
  ⟨⟨2853131986, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2853131986 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 2477333 (mod 8388608): B = 2853887698 (mod 9663676416), clock 30, endpoint 3089163197 + 10460353203 z. -/
def route677 : Chain :=
  ⟨⟨2853887698, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2853887698 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 2477656 (mod 8388608): B = 2854259794 (mod 9663676416), clock 30, endpoint 114428369 + 387420489 z. -/
def route678 : Chain :=
  ⟨⟨2854259794, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2854259794 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 2477701 (mod 8388608): B = 2854311634 (mod 9663676416), clock 30, endpoint 114430448 + 387420489 z. -/
def route679 : Chain :=
  ⟨⟨2854311634, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2854311634 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 2477703 (mod 8388608): B = 2854313938 (mod 9663676416), clock 30, endpoint 38143514 + 129140163 z. -/
def route680 : Chain :=
  ⟨⟨2854313938, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2854313938 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 2477878 (mod 8388608): B = 2854515538 (mod 9663676416), clock 30, endpoint 343315865 + 1162261467 z. -/
def route681 : Chain :=
  ⟨⟨2854515538, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2854515538 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 2477926 (mod 8388608): B = 2854570834 (mod 9663676416), clock 30, endpoint 343322516 + 1162261467 z. -/
def route682 : Chain :=
  ⟨⟨2854570834, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2854570834 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 2478041 (mod 8388608): B = 2854703314 (mod 9663676416), clock 30, endpoint 114446150 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨2854703314, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2854703314 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 2478378 (mod 8388608): B = 2855091538 (mod 9663676416), clock 30, endpoint 114461714 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨2855091538, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2855091538 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 2478735 (mod 8388608): B = 2855502802 (mod 9663676416), clock 30, endpoint 12719801 + 43046721 z. -/
def route685 : Chain :=
  ⟨⟨2855502802, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2855502802 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 2478834 (mod 8388608): B = 2855616850 (mod 9663676416), clock 30, endpoint 114482774 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨2855616850, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2855616850 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 2479150 (mod 8388608): B = 2855980882 (mod 9663676416), clock 30, endpoint 3091428929 + 10460353203 z. -/
def route687 : Chain :=
  ⟨⟨2855980882, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2855980882 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 2479955 (mod 8388608): B = 2856908242 (mod 9663676416), clock 30, endpoint 343603640 + 1162261467 z. -/
def route688 : Chain :=
  ⟨⟨2856908242, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2856908242 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 2480111 (mod 8388608): B = 2857087954 (mod 9663676416), clock 30, endpoint 38180585 + 129140163 z. -/
def route689 : Chain :=
  ⟨⟨2857087954, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2857087954 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 2480235 (mod 8388608): B = 2857230802 (mod 9663676416), clock 30, endpoint 38182493 + 129140163 z. -/
def route690 : Chain :=
  ⟨⟨2857230802, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2857230802 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 2480361 (mod 8388608): B = 2857375954 (mod 9663676416), clock 30, endpoint 114553298 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨2857375954, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2857375954 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 2480475 (mod 8388608): B = 2857507282 (mod 9663676416), clock 30, endpoint 114558563 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨2857507282, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2857507282 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 2480691 (mod 8388608): B = 2857756114 (mod 9663676416), clock 30, endpoint 38189513 + 129140163 z. -/
def route693 : Chain :=
  ⟨⟨2857756114, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2857756114 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 2480880 (mod 8388608): B = 2857973842 (mod 9663676416), clock 30, endpoint 12730808 + 43046721 z. -/
def route694 : Chain :=
  ⟨⟨2857973842, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2857973842 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 2480985 (mod 8388608): B = 2858094802 (mod 9663676416), clock 30, endpoint 114582116 + 387420489 z. -/
def route695 : Chain :=
  ⟨⟨2858094802, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858094802 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 2481076 (mod 8388608): B = 2858199634 (mod 9663676416), clock 30, endpoint 114586319 + 387420489 z. -/
def route696 : Chain :=
  ⟨⟨2858199634, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858199634 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 2481311 (mod 8388608): B = 2858470354 (mod 9663676416), clock 30, endpoint 343791515 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨2858470354, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858470354 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 2481539 (mod 8388608): B = 2858733010 (mod 9663676416), clock 30, endpoint 343823105 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨2858733010, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858733010 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 2481738 (mod 8388608): B = 2858962258 (mod 9663676416), clock 30, endpoint 1031552030 + 3486784401 z. -/
def route699 : Chain :=
  ⟨⟨2858962258, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858962258 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 2481843 (mod 8388608): B = 2859083218 (mod 9663676416), clock 30, endpoint 114621743 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨2859083218, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2859083218 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 2482064 (mod 8388608): B = 2859337810 (mod 9663676416), clock 30, endpoint 114631949 + 387420489 z. -/
def route701 : Chain :=
  ⟨⟨2859337810, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2859337810 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 2482104 (mod 8388608): B = 2859383890 (mod 9663676416), clock 30, endpoint 343901387 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨2859383890, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2859383890 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 2482634 (mod 8388608): B = 2859994450 (mod 9663676416), clock 30, endpoint 114658274 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨2859994450, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2859994450 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 2482743 (mod 8388608): B = 2860120018 (mod 9663676416), clock 30, endpoint 38221103 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨2860120018, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2860120018 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 2483239 (mod 8388608): B = 2860691410 (mod 9663676416), clock 30, endpoint 344058644 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨2860691410, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2860691410 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 2483250 (mod 8388608): B = 2860704082 (mod 9663676416), clock 30, endpoint 114686723 + 387420489 z. -/
def route706 : Chain :=
  ⟨⟨2860704082, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2860704082 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 2483402 (mod 8388608): B = 2860879186 (mod 9663676416), clock 30, endpoint 114693743 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨2860879186, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2860879186 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 2483432 (mod 8388608): B = 2860913746 (mod 9663676416), clock 30, endpoint 114695129 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨2860913746, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2860913746 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 2483520 (mod 8388608): B = 2861015122 (mod 9663676416), clock 30, endpoint 344097578 + 1162261467 z. -/
def route709 : Chain :=
  ⟨⟨2861015122, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2861015122 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 2483614 (mod 8388608): B = 2861123410 (mod 9663676416), clock 30, endpoint 344110601 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨2861123410, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2861123410 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 2483858 (mod 8388608): B = 2861404498 (mod 9663676416), clock 30, endpoint 114714803 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨2861404498, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2861404498 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 2484294 (mod 8388608): B = 2861906770 (mod 9663676416), clock 30, endpoint 344204822 + 1162261467 z. -/
def route712 : Chain :=
  ⟨⟨2861906770, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2861906770 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 2484774 (mod 8388608): B = 2862459730 (mod 9663676416), clock 30, endpoint 344271323 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨2862459730, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2862459730 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 2484846 (mod 8388608): B = 2862542674 (mod 9663676416), clock 30, endpoint 114760433 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨2862542674, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2862542674 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 2485336 (mod 8388608): B = 2863107154 (mod 9663676416), clock 30, endpoint 344349188 + 1162261467 z. -/
def route715 : Chain :=
  ⟨⟨2863107154, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2863107154 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 2485935 (mod 8388608): B = 2863797202 (mod 9663676416), clock 30, endpoint 38270243 + 129140163 z. -/
def route716 : Chain :=
  ⟨⟨2863797202, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2863797202 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 2486079 (mod 8388608): B = 2863963090 (mod 9663676416), clock 30, endpoint 344452133 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨2863963090, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2863963090 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 2486104 (mod 8388608): B = 2863991890 (mod 9663676416), clock 30, endpoint 344455598 + 1162261467 z. -/
def route718 : Chain :=
  ⟨⟨2863991890, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2863991890 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 2486214 (mod 8388608): B = 2864118610 (mod 9663676416), clock 30, endpoint 114823613 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨2864118610, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2864118610 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 2486382 (mod 8388608): B = 2864312146 (mod 9663676416), clock 30, endpoint 9301341071 + 31381059609 z. -/
def route720 : Chain :=
  ⟨⟨2864312146, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2864312146 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 2486949 (mod 8388608): B = 2864965330 (mod 9663676416), clock 30, endpoint 114857558 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨2864965330, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2864965330 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 2486994 (mod 8388608): B = 2865017170 (mod 9663676416), clock 30, endpoint 1033736723 + 3486784401 z. -/
def route722 : Chain :=
  ⟨⟨2865017170, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2865017170 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 2487090 (mod 8388608): B = 2865127762 (mod 9663676416), clock 30, endpoint 344592209 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨2865127762, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2865127762 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 2487719 (mod 8388608): B = 2865852370 (mod 9663676416), clock 30, endpoint 114893120 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨2865852370, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2865852370 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 2487941 (mod 8388608): B = 2866108114 (mod 9663676416), clock 30, endpoint 344710118 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨2866108114, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2866108114 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 2488469 (mod 8388608): B = 2866716370 (mod 9663676416), clock 30, endpoint 114927761 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨2866716370, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2866716370 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 2488725 (mod 8388608): B = 2867011282 (mod 9663676416), clock 30, endpoint 12771065 + 43046721 z. -/
def route727 : Chain :=
  ⟨⟨2867011282, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2867011282 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 2489346 (mod 8388608): B = 2867726674 (mod 9663676416), clock 30, endpoint 1034714351 + 3486784401 z. -/
def route728 : Chain :=
  ⟨⟨2867726674, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2867726674 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 2489576 (mod 8388608): B = 2867991634 (mod 9663676416), clock 30, endpoint 38326295 + 129140163 z. -/
def route729 : Chain :=
  ⟨⟨2867991634, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2867991634 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 2489688 (mod 8388608): B = 2868120658 (mod 9663676416), clock 30, endpoint 1034856506 + 3486784401 z. -/
def route730 : Chain :=
  ⟨⟨2868120658, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2868120658 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 2489923 (mod 8388608): B = 2868391378 (mod 9663676416), clock 30, endpoint 114994910 + 387420489 z. -/
def route731 : Chain :=
  ⟨⟨2868391378, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2868391378 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 2490419 (mod 8388608): B = 2868962770 (mod 9663676416), clock 30, endpoint 345053450 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨2868962770, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2868962770 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 2490457 (mod 8388608): B = 2869006546 (mod 9663676416), clock 30, endpoint 38339858 + 129140163 z. -/
def route733 : Chain :=
  ⟨⟨2869006546, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869006546 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 2490607 (mod 8388608): B = 2869179346 (mod 9663676416), clock 30, endpoint 115026500 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨2869179346, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869179346 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 2490859 (mod 8388608): B = 2869469650 (mod 9663676416), clock 30, endpoint 345114413 + 1162261467 z. -/
def route735 : Chain :=
  ⟨⟨2869469650, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869469650 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 2490911 (mod 8388608): B = 2869529554 (mod 9663676416), clock 30, endpoint 115040540 + 387420489 z. -/
def route736 : Chain :=
  ⟨⟨2869529554, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869529554 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 2490963 (mod 8388608): B = 2869589458 (mod 9663676416), clock 30, endpoint 115042943 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨2869589458, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869589458 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 2490974 (mod 8388608): B = 2869602130 (mod 9663676416), clock 30, endpoint 3106173116 + 10460353203 z. -/
def route738 : Chain :=
  ⟨⟨2869602130, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869602130 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 2491315 (mod 8388608): B = 2869994962 (mod 9663676416), clock 30, endpoint 345177593 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨2869994962, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869994962 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 2491478 (mod 8388608): B = 2870182738 (mod 9663676416), clock 30, endpoint 345200177 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨2870182738, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2870182738 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 2491592 (mod 8388608): B = 2870314066 (mod 9663676416), clock 30, endpoint 345215972 + 1162261467 z. -/
def route741 : Chain :=
  ⟨⟨2870314066, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2870314066 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 2491983 (mod 8388608): B = 2870764498 (mod 9663676416), clock 30, endpoint 115090049 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨2870764498, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2870764498 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 2492031 (mod 8388608): B = 2870819794 (mod 9663676416), clock 30, endpoint 12788030 + 43046721 z. -/
def route743 : Chain :=
  ⟨⟨2870819794, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2870819794 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 2492071 (mod 8388608): B = 2870865874 (mod 9663676416), clock 30, endpoint 3107541044 + 10460353203 z. -/
def route744 : Chain :=
  ⟨⟨2870865874, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2870865874 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 2492215 (mod 8388608): B = 2871031762 (mod 9663676416), clock 30, endpoint 345302291 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨2871031762, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871031762 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 2492325 (mod 8388608): B = 2871158482 (mod 9663676416), clock 30, endpoint 115105844 + 387420489 z. -/
def route746 : Chain :=
  ⟨⟨2871158482, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871158482 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 2492466 (mod 8388608): B = 2871320914 (mod 9663676416), clock 30, endpoint 345337067 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨2871320914, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871320914 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 2492623 (mod 8388608): B = 2871501778 (mod 9663676416), clock 30, endpoint 38373203 + 129140163 z. -/
def route748 : Chain :=
  ⟨⟨2871501778, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871501778 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 2492689 (mod 8388608): B = 2871577810 (mod 9663676416), clock 30, endpoint 345367964 + 1162261467 z. -/
def route749 : Chain :=
  ⟨⟨2871577810, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871577810 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 2492842 (mod 8388608): B = 2871754066 (mod 9663676416), clock 30, endpoint 115129721 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨2871754066, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871754066 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 2492846 (mod 8388608): B = 2871758674 (mod 9663676416), clock 30, endpoint 345389717 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨2871758674, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871758674 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 2492998 (mod 8388608): B = 2871933778 (mod 9663676416), clock 30, endpoint 345410777 + 1162261467 z. -/
def route752 : Chain :=
  ⟨⟨2871933778, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2871933778 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 2493458 (mod 8388608): B = 2872463698 (mod 9663676416), clock 30, endpoint 1036423532 + 3486784401 z. -/
def route753 : Chain :=
  ⟨⟨2872463698, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2872463698 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 2494868 (mod 8388608): B = 2874088018 (mod 9663676416), clock 30, endpoint 3111028823 + 10460353203 z. -/
def route754 : Chain :=
  ⟨⟨2874088018, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2874088018 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 2494894 (mod 8388608): B = 2874117970 (mod 9663676416), clock 30, endpoint 115224491 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨2874117970, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2874117970 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 2495103 (mod 8388608): B = 2874358738 (mod 9663676416), clock 30, endpoint 345702431 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨2874358738, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2874358738 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 2495281 (mod 8388608): B = 2874563794 (mod 9663676416), clock 30, endpoint 115242365 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨2874563794, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2874563794 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 2495289 (mod 8388608): B = 2874573010 (mod 9663676416), clock 30, endpoint 115242734 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨2874573010, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2874573010 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 2495415 (mod 8388608): B = 2874718162 (mod 9663676416), clock 30, endpoint 345745658 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨2874718162, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2874718162 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 2495701 (mod 8388608): B = 2875047634 (mod 9663676416), clock 30, endpoint 38420588 + 129140163 z. -/
def route760 : Chain :=
  ⟨⟨2875047634, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2875047634 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 2495731 (mod 8388608): B = 2875082194 (mod 9663676416), clock 30, endpoint 345789440 + 1162261467 z. -/
def route761 : Chain :=
  ⟨⟨2875082194, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2875082194 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 2495747 (mod 8388608): B = 2875100626 (mod 9663676416), clock 30, endpoint 345791657 + 1162261467 z. -/
def route762 : Chain :=
  ⟨⟨2875100626, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2875100626 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 2497639 (mod 8388608): B = 2877280210 (mod 9663676416), clock 30, endpoint 38450423 + 129140163 z. -/
def route763 : Chain :=
  ⟨⟨2877280210, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2877280210 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 2497957 (mod 8388608): B = 2877646546 (mod 9663676416), clock 30, endpoint 115365953 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨2877646546, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2877646546 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 2498366 (mod 8388608): B = 2878117714 (mod 9663676416), clock 30, endpoint 115384844 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨2878117714, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2878117714 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 2498592 (mod 8388608): B = 2878378066 (mod 9663676416), clock 30, endpoint 346185839 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨2878378066, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2878378066 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 2498750 (mod 8388608): B = 2878560082 (mod 9663676416), clock 30, endpoint 12822509 + 43046721 z. -/
def route767 : Chain :=
  ⟨⟨2878560082, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2878560082 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 2498782 (mod 8388608): B = 2878596946 (mod 9663676416), clock 30, endpoint 346212164 + 1162261467 z. -/
def route768 : Chain :=
  ⟨⟨2878596946, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2878596946 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 2498885 (mod 8388608): B = 2878715602 (mod 9663676416), clock 30, endpoint 12823202 + 43046721 z. -/
def route769 : Chain :=
  ⟨⟨2878715602, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2878715602 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 2498998 (mod 8388608): B = 2878845778 (mod 9663676416), clock 30, endpoint 115414031 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨2878845778, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2878845778 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 2499031 (mod 8388608): B = 2878883794 (mod 9663676416), clock 30, endpoint 38471852 + 129140163 z. -/
def route771 : Chain :=
  ⟨⟨2878883794, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2878883794 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 2499124 (mod 8388608): B = 2878990930 (mod 9663676416), clock 30, endpoint 346259549 + 1162261467 z. -/
def route772 : Chain :=
  ⟨⟨2878990930, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2878990930 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 2499196 (mod 8388608): B = 2879073874 (mod 9663676416), clock 30, endpoint 115423175 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨2879073874, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2879073874 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 2499310 (mod 8388608): B = 2879205202 (mod 9663676416), clock 30, endpoint 115428440 + 387420489 z. -/
def route774 : Chain :=
  ⟨⟨2879205202, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2879205202 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 2499538 (mod 8388608): B = 2879467858 (mod 9663676416), clock 30, endpoint 115438970 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨2879467858, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2879467858 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 2500135 (mod 8388608): B = 2880155602 (mod 9663676416), clock 30, endpoint 346399625 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨2880155602, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2880155602 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 2500222 (mod 8388608): B = 2880255826 (mod 9663676416), clock 30, endpoint 115470560 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨2880255826, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2880255826 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 2500226 (mod 8388608): B = 2880260434 (mod 9663676416), clock 30, endpoint 346412234 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨2880260434, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2880260434 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 2500777 (mod 8388608): B = 2880895186 (mod 9663676416), clock 30, endpoint 115496192 + 387420489 z. -/
def route779 : Chain :=
  ⟨⟨2880895186, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2880895186 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 2501037 (mod 8388608): B = 2881194706 (mod 9663676416), clock 30, endpoint 12834245 + 43046721 z. -/
def route780 : Chain :=
  ⟨⟨2881194706, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2881194706 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 2501047 (mod 8388608): B = 2881206226 (mod 9663676416), clock 30, endpoint 346525985 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨2881206226, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2881206226 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 2501062 (mod 8388608): B = 2881223506 (mod 9663676416), clock 30, endpoint 346528064 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨2881223506, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2881223506 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 2501303 (mod 8388608): B = 2881501138 (mod 9663676416), clock 30, endpoint 346561454 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨2881501138, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2881501138 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 2501754 (mod 8388608): B = 2882020690 (mod 9663676416), clock 30, endpoint 346623941 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨2882020690, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2882020690 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 2501957 (mod 8388608): B = 2882254546 (mod 9663676416), clock 30, endpoint 346652075 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨2882254546, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2882254546 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 2502291 (mod 8388608): B = 2882639314 (mod 9663676416), clock 30, endpoint 346698344 + 1162261467 z. -/
def route786 : Chain :=
  ⟨⟨2882639314, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2882639314 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 2502405 (mod 8388608): B = 2882770642 (mod 9663676416), clock 30, endpoint 12841265 + 43046721 z. -/
def route787 : Chain :=
  ⟨⟨2882770642, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2882770642 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 2503590 (mod 8388608): B = 2884135762 (mod 9663676416), clock 30, endpoint 346878323 + 1162261467 z. -/
def route788 : Chain :=
  ⟨⟨2884135762, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2884135762 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 2503774 (mod 8388608): B = 2884347730 (mod 9663676416), clock 30, endpoint 38544869 + 129140163 z. -/
def route789 : Chain :=
  ⟨⟨2884347730, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2884347730 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 2503796 (mod 8388608): B = 2884373074 (mod 9663676416), clock 30, endpoint 346906865 + 1162261467 z. -/
def route790 : Chain :=
  ⟨⟨2884373074, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2884373074 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 2504456 (mod 8388608): B = 2885133394 (mod 9663676416), clock 30, endpoint 1040994929 + 3486784401 z. -/
def route791 : Chain :=
  ⟨⟨2885133394, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2885133394 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 2504950 (mod 8388608): B = 2885702482 (mod 9663676416), clock 30, endpoint 1041200264 + 3486784401 z. -/
def route792 : Chain :=
  ⟨⟨2885702482, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2885702482 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 2505142 (mod 8388608): B = 2885923666 (mod 9663676416), clock 30, endpoint 38565929 + 129140163 z. -/
def route793 : Chain :=
  ⟨⟨2885923666, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2885923666 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 2505704 (mod 8388608): B = 2886571090 (mod 9663676416), clock 30, endpoint 12858194 + 43046721 z. -/
def route794 : Chain :=
  ⟨⟨2886571090, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2886571090 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 2506289 (mod 8388608): B = 2887245010 (mod 9663676416), clock 30, endpoint 38583587 + 129140163 z. -/
def route795 : Chain :=
  ⟨⟨2887245010, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2887245010 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 2506629 (mod 8388608): B = 2887636690 (mod 9663676416), clock 30, endpoint 115766462 + 387420489 z. -/
def route796 : Chain :=
  ⟨⟨2887636690, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2887636690 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 2507315 (mod 8388608): B = 2888426962 (mod 9663676416), clock 30, endpoint 347394431 + 1162261467 z. -/
def route797 : Chain :=
  ⟨⟨2888426962, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2888426962 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 2507479 (mod 8388608): B = 2888615890 (mod 9663676416), clock 30, endpoint 115805720 + 387420489 z. -/
def route798 : Chain :=
  ⟨⟨2888615890, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2888615890 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 2507541 (mod 8388608): B = 2888687314 (mod 9663676416), clock 30, endpoint 115808582 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨2888687314, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2888687314 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 2507667 (mod 8388608): B = 2888832466 (mod 9663676416), clock 30, endpoint 347443202 + 1162261467 z. -/
def route800 : Chain :=
  ⟨⟨2888832466, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2888832466 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 2507883 (mod 8388608): B = 2889081298 (mod 9663676416), clock 30, endpoint 115824377 + 387420489 z. -/
def route801 : Chain :=
  ⟨⟨2889081298, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2889081298 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 2507891 (mod 8388608): B = 2889090514 (mod 9663676416), clock 30, endpoint 115824746 + 387420489 z. -/
def route802 : Chain :=
  ⟨⟨2889090514, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2889090514 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 2508174 (mod 8388608): B = 2889416530 (mod 9663676416), clock 30, endpoint 347513447 + 1162261467 z. -/
def route803 : Chain :=
  ⟨⟨2889416530, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2889416530 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 2508222 (mod 8388608): B = 2889471826 (mod 9663676416), clock 30, endpoint 347520098 + 1162261467 z. -/
def route804 : Chain :=
  ⟨⟨2889471826, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2889471826 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 2509130 (mod 8388608): B = 2890517842 (mod 9663676416), clock 30, endpoint 115881968 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨2890517842, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2890517842 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 2509206 (mod 8388608): B = 2890605394 (mod 9663676416), clock 30, endpoint 115885478 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨2890605394, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2890605394 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 2509338 (mod 8388608): B = 2890757458 (mod 9663676416), clock 30, endpoint 1043024165 + 3486784401 z. -/
def route807 : Chain :=
  ⟨⟨2890757458, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2890757458 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 2509567 (mod 8388608): B = 2891021266 (mod 9663676416), clock 30, endpoint 347706452 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨2891021266, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2891021266 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 2509719 (mod 8388608): B = 2891196370 (mod 9663676416), clock 30, endpoint 347727512 + 1162261467 z. -/
def route809 : Chain :=
  ⟨⟨2891196370, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2891196370 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 2510203 (mod 8388608): B = 2891753938 (mod 9663676416), clock 30, endpoint 38643842 + 129140163 z. -/
def route810 : Chain :=
  ⟨⟨2891753938, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2891753938 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 2510531 (mod 8388608): B = 2892131794 (mod 9663676416), clock 30, endpoint 38648891 + 129140163 z. -/
def route811 : Chain :=
  ⟨⟨2892131794, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2892131794 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 2510643 (mod 8388608): B = 2892260818 (mod 9663676416), clock 30, endpoint 9392099384 + 31381059609 z. -/
def route812 : Chain :=
  ⟨⟨2892260818, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2892260818 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 2510776 (mod 8388608): B = 2892414034 (mod 9663676416), clock 30, endpoint 3130865642 + 10460353203 z. -/
def route813 : Chain :=
  ⟨⟨2892414034, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2892414034 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 2510840 (mod 8388608): B = 2892487762 (mod 9663676416), clock 30, endpoint 115960943 + 387420489 z. -/
def route814 : Chain :=
  ⟨⟨2892487762, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2892487762 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 2511761 (mod 8388608): B = 2893548754 (mod 9663676416), clock 30, endpoint 38667827 + 129140163 z. -/
def route815 : Chain :=
  ⟨⟨2893548754, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2893548754 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 2511797 (mod 8388608): B = 2893590226 (mod 9663676416), clock 30, endpoint 116005142 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨2893590226, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2893590226 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 2512013 (mod 8388608): B = 2893839058 (mod 9663676416), clock 30, endpoint 38671706 + 129140163 z. -/
def route817 : Chain :=
  ⟨⟨2893839058, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2893839058 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 2512019 (mod 8388608): B = 2893845970 (mod 9663676416), clock 30, endpoint 348046181 + 1162261467 z. -/
def route818 : Chain :=
  ⟨⟨2893845970, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2893845970 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 2512543 (mod 8388608): B = 2894449618 (mod 9663676416), clock 30, endpoint 1044356348 + 3486784401 z. -/
def route819 : Chain :=
  ⟨⟨2894449618, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894449618 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 2512638 (mod 8388608): B = 2894559058 (mod 9663676416), clock 30, endpoint 3133187507 + 10460353203 z. -/
def route820 : Chain :=
  ⟨⟨2894559058, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894559058 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 2512649 (mod 8388608): B = 2894571730 (mod 9663676416), clock 30, endpoint 116044490 + 387420489 z. -/
def route821 : Chain :=
  ⟨⟨2894571730, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894571730 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 2512697 (mod 8388608): B = 2894627026 (mod 9663676416), clock 30, endpoint 38682236 + 129140163 z. -/
def route822 : Chain :=
  ⟨⟨2894627026, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894627026 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 2512830 (mod 8388608): B = 2894780242 (mod 9663676416), clock 30, endpoint 116052851 + 387420489 z. -/
def route823 : Chain :=
  ⟨⟨2894780242, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894780242 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 2513001 (mod 8388608): B = 2894977234 (mod 9663676416), clock 30, endpoint 38686916 + 129140163 z. -/
def route824 : Chain :=
  ⟨⟨2894977234, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894977234 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 2513039 (mod 8388608): B = 2895021010 (mod 9663676416), clock 30, endpoint 38687501 + 129140163 z. -/
def route825 : Chain :=
  ⟨⟨2895021010, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2895021010 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 2513265 (mod 8388608): B = 2895281362 (mod 9663676416), clock 30, endpoint 1044656453 + 3486784401 z. -/
def route826 : Chain :=
  ⟨⟨2895281362, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2895281362 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 2513600 (mod 8388608): B = 2895667282 (mod 9663676416), clock 30, endpoint 348265232 + 1162261467 z. -/
def route827 : Chain :=
  ⟨⟨2895667282, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2895667282 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 2513958 (mod 8388608): B = 2896079698 (mod 9663676416), clock 30, endpoint 348314834 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨2896079698, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2896079698 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 2514386 (mod 8388608): B = 2896572754 (mod 9663676416), clock 30, endpoint 348374135 + 1162261467 z. -/
def route829 : Chain :=
  ⟨⟨2896572754, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2896572754 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 2514664 (mod 8388608): B = 2896893010 (mod 9663676416), clock 30, endpoint 348412652 + 1162261467 z. -/
def route830 : Chain :=
  ⟨⟨2896893010, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2896893010 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 2514690 (mod 8388608): B = 2896922962 (mod 9663676416), clock 30, endpoint 348416255 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨2896922962, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2896922962 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 2515256 (mod 8388608): B = 2897574994 (mod 9663676416), clock 30, endpoint 116164892 + 387420489 z. -/
def route832 : Chain :=
  ⟨⟨2897574994, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2897574994 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 2515278 (mod 8388608): B = 2897600338 (mod 9663676416), clock 30, endpoint 348497723 + 1162261467 z. -/
def route833 : Chain :=
  ⟨⟨2897600338, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2897600338 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 2515332 (mod 8388608): B = 2897662546 (mod 9663676416), clock 30, endpoint 116168402 + 387420489 z. -/
def route834 : Chain :=
  ⟨⟨2897662546, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2897662546 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 2515547 (mod 8388608): B = 2897910226 (mod 9663676416), clock 30, endpoint 38726111 + 129140163 z. -/
def route835 : Chain :=
  ⟨⟨2897910226, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2897910226 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 2515598 (mod 8388608): B = 2897968978 (mod 9663676416), clock 30, endpoint 116180687 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨2897968978, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2897968978 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 2515754 (mod 8388608): B = 2898148690 (mod 9663676416), clock 30, endpoint 1045691021 + 3486784401 z. -/
def route837 : Chain :=
  ⟨⟨2898148690, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898148690 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 2516206 (mod 8388608): B = 2898669394 (mod 9663676416), clock 30, endpoint 116208767 + 387420489 z. -/
def route838 : Chain :=
  ⟨⟨2898669394, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898669394 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 2516243 (mod 8388608): B = 2898712018 (mod 9663676416), clock 30, endpoint 116210477 + 387420489 z. -/
def route839 : Chain :=
  ⟨⟨2898712018, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898712018 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 2516272 (mod 8388608): B = 2898745426 (mod 9663676416), clock 30, endpoint 116211815 + 387420489 z. -/
def route840 : Chain :=
  ⟨⟨2898745426, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898745426 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 2516510 (mod 8388608): B = 2899019602 (mod 9663676416), clock 30, endpoint 116222807 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨2899019602, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2899019602 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 2517269 (mod 8388608): B = 2899893970 (mod 9663676416), clock 30, endpoint 116257862 + 387420489 z. -/
def route842 : Chain :=
  ⟨⟨2899893970, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2899893970 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 2517574 (mod 8388608): B = 2900245330 (mod 9663676416), clock 30, endpoint 116271947 + 387420489 z. -/
def route843 : Chain :=
  ⟨⟨2900245330, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2900245330 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 2517738 (mod 8388608): B = 2900434258 (mod 9663676416), clock 30, endpoint 348838562 + 1162261467 z. -/
def route844 : Chain :=
  ⟨⟨2900434258, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2900434258 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 2517768 (mod 8388608): B = 2900468818 (mod 9663676416), clock 30, endpoint 348842720 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨2900468818, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2900468818 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 2518276 (mod 8388608): B = 2901054034 (mod 9663676416), clock 30, endpoint 38768123 + 129140163 z. -/
def route846 : Chain :=
  ⟨⟨2901054034, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2901054034 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 2518450 (mod 8388608): B = 2901254482 (mod 9663676416), clock 30, endpoint 348937211 + 1162261467 z. -/
def route847 : Chain :=
  ⟨⟨2901254482, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2901254482 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 2518511 (mod 8388608): B = 2901324754 (mod 9663676416), clock 30, endpoint 38771741 + 129140163 z. -/
def route848 : Chain :=
  ⟨⟨2901324754, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2901324754 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 2518792 (mod 8388608): B = 2901648466 (mod 9663676416), clock 30, endpoint 348984596 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨2901648466, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2901648466 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 2519096 (mod 8388608): B = 2901998674 (mod 9663676416), clock 30, endpoint 349026716 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨2901998674, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2901998674 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 2519428 (mod 8388608): B = 2902381138 (mod 9663676416), clock 30, endpoint 116357573 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨2902381138, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2902381138 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 2519642 (mod 8388608): B = 2902627666 (mod 9663676416), clock 30, endpoint 1047307097 + 3486784401 z. -/
def route852 : Chain :=
  ⟨⟨2902627666, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2902627666 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 2519675 (mod 8388608): B = 2902665682 (mod 9663676416), clock 30, endpoint 12929888 + 43046721 z. -/
def route853 : Chain :=
  ⟨⟨2902665682, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2902665682 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 2520143 (mod 8388608): B = 2903204818 (mod 9663676416), clock 30, endpoint 116390594 + 387420489 z. -/
def route854 : Chain :=
  ⟨⟨2903204818, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2903204818 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 2520430 (mod 8388608): B = 2903535442 (mod 9663676416), clock 30, endpoint 1047634634 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨2903535442, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2903535442 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 2521272 (mod 8388608): B = 2904505426 (mod 9663676416), clock 30, endpoint 1047984617 + 3486784401 z. -/
def route856 : Chain :=
  ⟨⟨2904505426, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2904505426 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 2521719 (mod 8388608): B = 2905020370 (mod 9663676416), clock 30, endpoint 4313459 + 14348907 z. -/
def route857 : Chain :=
  ⟨⟨2905020370, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2905020370 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 2522494 (mod 8388608): B = 2905913170 (mod 9663676416), clock 30, endpoint 38833058 + 129140163 z. -/
def route858 : Chain :=
  ⟨⟨2905913170, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2905913170 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 2522575 (mod 8388608): B = 2906006482 (mod 9663676416), clock 30, endpoint 116502914 + 387420489 z. -/
def route859 : Chain :=
  ⟨⟨2906006482, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2906006482 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 2522705 (mod 8388608): B = 2906156242 (mod 9663676416), clock 30, endpoint 1048580255 + 3486784401 z. -/
def route860 : Chain :=
  ⟨⟨2906156242, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2906156242 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 2522950 (mod 8388608): B = 2906438482 (mod 9663676416), clock 30, endpoint 38840078 + 129140163 z. -/
def route861 : Chain :=
  ⟨⟨2906438482, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2906438482 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 2523487 (mod 8388608): B = 2907057106 (mod 9663676416), clock 30, endpoint 116545034 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨2907057106, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2907057106 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 2523598 (mod 8388608): B = 2907184978 (mod 9663676416), clock 30, endpoint 349650479 + 1162261467 z. -/
def route863 : Chain :=
  ⟨⟨2907184978, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2907184978 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 2523974 (mod 8388608): B = 2907618130 (mod 9663676416), clock 30, endpoint 1049107727 + 3486784401 z. -/
def route864 : Chain :=
  ⟨⟨2907618130, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2907618130 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 2524037 (mod 8388608): B = 2907690706 (mod 9663676416), clock 30, endpoint 12952271 + 43046721 z. -/
def route865 : Chain :=
  ⟨⟨2907690706, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2907690706 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 2524069 (mod 8388608): B = 2907727570 (mod 9663676416), clock 30, endpoint 349715738 + 1162261467 z. -/
def route866 : Chain :=
  ⟨⟨2907727570, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2907727570 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 2524183 (mod 8388608): B = 2907858898 (mod 9663676416), clock 30, endpoint 349731533 + 1162261467 z. -/
def route867 : Chain :=
  ⟨⟨2907858898, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2907858898 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 2524229 (mod 8388608): B = 2907911890 (mod 9663676416), clock 30, endpoint 38859770 + 129140163 z. -/
def route868 : Chain :=
  ⟨⟨2907911890, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2907911890 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 2524353 (mod 8388608): B = 2908054738 (mod 9663676416), clock 30, endpoint 349755086 + 1162261467 z. -/
def route869 : Chain :=
  ⟨⟨2908054738, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908054738 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 2524472 (mod 8388608): B = 2908191826 (mod 9663676416), clock 30, endpoint 349771574 + 1162261467 z. -/
def route870 : Chain :=
  ⟨⟨2908191826, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908191826 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 2524548 (mod 8388608): B = 2908279378 (mod 9663676416), clock 30, endpoint 349782104 + 1162261467 z. -/
def route871 : Chain :=
  ⟨⟨2908279378, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908279378 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 2524781 (mod 8388608): B = 2908547794 (mod 9663676416), clock 30, endpoint 4318697 + 14348907 z. -/
def route872 : Chain :=
  ⟨⟨2908547794, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908547794 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 2524886 (mod 8388608): B = 2908668754 (mod 9663676416), clock 30, endpoint 116609645 + 387420489 z. -/
def route873 : Chain :=
  ⟨⟨2908668754, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908668754 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 2525019 (mod 8388608): B = 2908821970 (mod 9663676416), clock 30, endpoint 349847363 + 1162261467 z. -/
def route874 : Chain :=
  ⟨⟨2908821970, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2908821970 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 2525541 (mod 8388608): B = 2909423314 (mod 9663676416), clock 30, endpoint 38879966 + 129140163 z. -/
def route875 : Chain :=
  ⟨⟨2909423314, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2909423314 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 2525907 (mod 8388608): B = 2909844946 (mod 9663676416), clock 30, endpoint 38885600 + 129140163 z. -/
def route876 : Chain :=
  ⟨⟨2909844946, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2909844946 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 2526254 (mod 8388608): B = 2910244690 (mod 9663676416), clock 30, endpoint 116672825 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨2910244690, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2910244690 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 2526363 (mod 8388608): B = 2910370258 (mod 9663676416), clock 30, endpoint 38892620 + 129140163 z. -/
def route878 : Chain :=
  ⟨⟨2910370258, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2910370258 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 2526819 (mod 8388608): B = 2910895570 (mod 9663676416), clock 30, endpoint 38899640 + 129140163 z. -/
def route879 : Chain :=
  ⟨⟨2910895570, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2910895570 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 2527102 (mod 8388608): B = 2911221586 (mod 9663676416), clock 30, endpoint 28361013266 + 94143178827 z. -/
def route880 : Chain :=
  ⟨⟨2911221586, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2911221586 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 2527579 (mod 8388608): B = 2911771090 (mod 9663676416), clock 30, endpoint 38911340 + 129140163 z. -/
def route881 : Chain :=
  ⟨⟨2911771090, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2911771090 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 2527693 (mod 8388608): B = 2911902418 (mod 9663676416), clock 30, endpoint 38913095 + 129140163 z. -/
def route882 : Chain :=
  ⟨⟨2911902418, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2911902418 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 2527845 (mod 8388608): B = 2912077522 (mod 9663676416), clock 30, endpoint 38915435 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨2912077522, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2912077522 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 2528021 (mod 8388608): B = 2912280274 (mod 9663676416), clock 30, endpoint 350263298 + 1162261467 z. -/
def route884 : Chain :=
  ⟨⟨2912280274, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2912280274 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 2528277 (mod 8388608): B = 2912575186 (mod 9663676416), clock 30, endpoint 38922086 + 129140163 z. -/
def route885 : Chain :=
  ⟨⟨2912575186, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2912575186 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 2528753 (mod 8388608): B = 2913123538 (mod 9663676416), clock 30, endpoint 350364716 + 1162261467 z. -/
def route886 : Chain :=
  ⟨⟨2913123538, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2913123538 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 2528838 (mod 8388608): B = 2913221458 (mod 9663676416), clock 30, endpoint 116792165 + 387420489 z. -/
def route887 : Chain :=
  ⟨⟨2913221458, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2913221458 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 2528997 (mod 8388608): B = 2913404626 (mod 9663676416), clock 30, endpoint 116799509 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨2913404626, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2913404626 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 2529332 (mod 8388608): B = 2913790546 (mod 9663676416), clock 30, endpoint 116814980 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨2913790546, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2913790546 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 2530023 (mod 8388608): B = 2914586578 (mod 9663676416), clock 30, endpoint 116846894 + 387420489 z. -/
def route890 : Chain :=
  ⟨⟨2914586578, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2914586578 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 2530213 (mod 8388608): B = 2914805458 (mod 9663676416), clock 30, endpoint 350567003 + 1162261467 z. -/
def route891 : Chain :=
  ⟨⟨2914805458, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2914805458 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 2530336 (mod 8388608): B = 2914947154 (mod 9663676416), clock 30, endpoint 1051752134 + 3486784401 z. -/
def route892 : Chain :=
  ⟨⟨2914947154, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2914947154 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 2530446 (mod 8388608): B = 2915073874 (mod 9663676416), clock 30, endpoint 350599286 + 1162261467 z. -/
def route893 : Chain :=
  ⟨⟨2915073874, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915073874 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 2530457 (mod 8388608): B = 2915086546 (mod 9663676416), clock 30, endpoint 116866937 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨2915086546, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915086546 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 2530581 (mod 8388608): B = 2915229394 (mod 9663676416), clock 30, endpoint 38957555 + 129140163 z. -/
def route895 : Chain :=
  ⟨⟨2915229394, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915229394 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 2530662 (mod 8388608): B = 2915322706 (mod 9663676416), clock 30, endpoint 116876405 + 387420489 z. -/
def route896 : Chain :=
  ⟨⟨2915322706, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915322706 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 2530671 (mod 8388608): B = 2915333074 (mod 9663676416), clock 30, endpoint 38958941 + 129140163 z. -/
def route897 : Chain :=
  ⟨⟨2915333074, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915333074 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 2530974 (mod 8388608): B = 2915682130 (mod 9663676416), clock 30, endpoint 116890814 + 387420489 z. -/
def route898 : Chain :=
  ⟨⟨2915682130, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915682130 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 2531088 (mod 8388608): B = 2915813458 (mod 9663676416), clock 30, endpoint 116896079 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨2915813458, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915813458 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 2531582 (mod 8388608): B = 2916382546 (mod 9663676416), clock 30, endpoint 116918894 + 387420489 z. -/
def route900 : Chain :=
  ⟨⟨2916382546, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2916382546 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 2531586 (mod 8388608): B = 2916387154 (mod 9663676416), clock 30, endpoint 350757236 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨2916387154, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2916387154 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 2531607 (mod 8388608): B = 2916411346 (mod 9663676416), clock 30, endpoint 38973350 + 129140163 z. -/
def route902 : Chain :=
  ⟨⟨2916411346, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2916411346 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 2532103 (mod 8388608): B = 2916982738 (mod 9663676416), clock 30, endpoint 350828867 + 1162261467 z. -/
def route903 : Chain :=
  ⟨⟨2916982738, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2916982738 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 2532291 (mod 8388608): B = 2917199314 (mod 9663676416), clock 30, endpoint 38983880 + 129140163 z. -/
def route904 : Chain :=
  ⟨⟨2917199314, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2917199314 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 2532498 (mod 8388608): B = 2917437778 (mod 9663676416), clock 30, endpoint 350883596 + 1162261467 z. -/
def route905 : Chain :=
  ⟨⟨2917437778, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2917437778 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 2532600 (mod 8388608): B = 2917555282 (mod 9663676416), clock 30, endpoint 116965910 + 387420489 z. -/
def route906 : Chain :=
  ⟨⟨2917555282, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2917555282 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 2532946 (mod 8388608): B = 2917953874 (mod 9663676416), clock 30, endpoint 350945666 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨2917953874, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2917953874 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 2533727 (mod 8388608): B = 2918853586 (mod 9663676416), clock 30, endpoint 351053876 + 1162261467 z. -/
def route908 : Chain :=
  ⟨⟨2918853586, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2918853586 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 2533942 (mod 8388608): B = 2919101266 (mod 9663676416), clock 30, endpoint 351083666 + 1162261467 z. -/
def route909 : Chain :=
  ⟨⟨2919101266, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2919101266 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 2534759 (mod 8388608): B = 2920042450 (mod 9663676416), clock 30, endpoint 117065621 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨2920042450, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2920042450 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 2534900 (mod 8388608): B = 2920204882 (mod 9663676416), clock 30, endpoint 351216398 + 1162261467 z. -/
def route911 : Chain :=
  ⟨⟨2920204882, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2920204882 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 2535042 (mod 8388608): B = 2920368466 (mod 9663676416), clock 30, endpoint 351236072 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨2920368466, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2920368466 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 2535480 (mod 8388608): B = 2920873042 (mod 9663676416), clock 30, endpoint 1053890273 + 3486784401 z. -/
def route913 : Chain :=
  ⟨⟨2920873042, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2920873042 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 2535590 (mod 8388608): B = 2920999762 (mod 9663676416), clock 30, endpoint 39034667 + 129140163 z. -/
def route914 : Chain :=
  ⟨⟨2920999762, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2920999762 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 2535626 (mod 8388608): B = 2921041234 (mod 9663676416), clock 30, endpoint 1053950960 + 3486784401 z. -/
def route915 : Chain :=
  ⟨⟨2921041234, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2921041234 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 2536274 (mod 8388608): B = 2921787730 (mod 9663676416), clock 30, endpoint 39045197 + 129140163 z. -/
def route916 : Chain :=
  ⟨⟨2921787730, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2921787730 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 2536286 (mod 8388608): B = 2921801554 (mod 9663676416), clock 30, endpoint 117136145 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨2921801554, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2921801554 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 2536338 (mod 8388608): B = 2921861458 (mod 9663676416), clock 30, endpoint 1054246907 + 3486784401 z. -/
def route918 : Chain :=
  ⟨⟨2921861458, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2921861458 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 2536749 (mod 8388608): B = 2922334930 (mod 9663676416), clock 30, endpoint 117157529 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨2922334930, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2922334930 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 2537433 (mod 8388608): B = 2923122898 (mod 9663676416), clock 30, endpoint 117189119 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨2923122898, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2923122898 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 2537526 (mod 8388608): B = 2923230034 (mod 9663676416), clock 30, endpoint 1054740710 + 3486784401 z. -/
def route921 : Chain :=
  ⟨⟨2923230034, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2923230034 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 2538117 (mod 8388608): B = 2923910866 (mod 9663676416), clock 30, endpoint 117220709 + 387420489 z. -/
def route922 : Chain :=
  ⟨⟨2923910866, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2923910866 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 2538675 (mod 8388608): B = 2924553682 (mod 9663676416), clock 30, endpoint 351739433 + 1162261467 z. -/
def route923 : Chain :=
  ⟨⟨2924553682, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2924553682 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 2539010 (mod 8388608): B = 2924939602 (mod 9663676416), clock 30, endpoint 39087317 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨2924939602, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2924939602 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 2539175 (mod 8388608): B = 2925129682 (mod 9663676416), clock 30, endpoint 117269570 + 387420489 z. -/
def route925 : Chain :=
  ⟨⟨2925129682, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925129682 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 2539506 (mod 8388608): B = 2925510994 (mod 9663676416), clock 30, endpoint 351854570 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨2925510994, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925510994 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 2539544 (mod 8388608): B = 2925554770 (mod 9663676416), clock 30, endpoint 351859835 + 1162261467 z. -/
def route927 : Chain :=
  ⟨⟨2925554770, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925554770 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 2539699 (mod 8388608): B = 2925733330 (mod 9663676416), clock 30, endpoint 117293771 + 387420489 z. -/
def route928 : Chain :=
  ⟨⟨2925733330, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925733330 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 2539775 (mod 8388608): B = 2925820882 (mod 9663676416), clock 30, endpoint 117297281 + 387420489 z. -/
def route929 : Chain :=
  ⟨⟨2925820882, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925820882 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 2540005 (mod 8388608): B = 2926085842 (mod 9663676416), clock 30, endpoint 351923708 + 1162261467 z. -/
def route930 : Chain :=
  ⟨⟨2926085842, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2926085842 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 2540345 (mod 8388608): B = 2926477522 (mod 9663676416), clock 30, endpoint 117323606 + 387420489 z. -/
def route931 : Chain :=
  ⟨⟨2926477522, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2926477522 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 2540461 (mod 8388608): B = 2926611154 (mod 9663676416), clock 30, endpoint 39109655 + 129140163 z. -/
def route932 : Chain :=
  ⟨⟨2926611154, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2926611154 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 2540467 (mod 8388608): B = 2926618066 (mod 9663676416), clock 30, endpoint 117329240 + 387420489 z. -/
def route933 : Chain :=
  ⟨⟨2926618066, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2926618066 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 2540695 (mod 8388608): B = 2926880722 (mod 9663676416), clock 30, endpoint 117339770 + 387420489 z. -/
def route934 : Chain :=
  ⟨⟨2926880722, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2926880722 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 2540756 (mod 8388608): B = 2926950994 (mod 9663676416), clock 30, endpoint 117342587 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨2926950994, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2926950994 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 2540808 (mod 8388608): B = 2927010898 (mod 9663676416), clock 30, endpoint 1056104894 + 3486784401 z. -/
def route936 : Chain :=
  ⟨⟨2927010898, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2927010898 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 2541368 (mod 8388608): B = 2927656018 (mod 9663676416), clock 30, endpoint 352112555 + 1162261467 z. -/
def route937 : Chain :=
  ⟨⟨2927656018, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2927656018 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 2541477 (mod 8388608): B = 2927781586 (mod 9663676416), clock 30, endpoint 352127657 + 1162261467 z. -/
def route938 : Chain :=
  ⟨⟨2927781586, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2927781586 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 2542162 (mod 8388608): B = 2928570706 (mod 9663676416), clock 30, endpoint 117407522 + 387420489 z. -/
def route939 : Chain :=
  ⟨⟨2928570706, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2928570706 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 2542277 (mod 8388608): B = 2928703186 (mod 9663676416), clock 30, endpoint 13045871 + 43046721 z. -/
def route940 : Chain :=
  ⟨⟨2928703186, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2928703186 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 2542303 (mod 8388608): B = 2928733138 (mod 9663676416), clock 30, endpoint 352242101 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨2928733138, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2928733138 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 2542947 (mod 8388608): B = 2929475026 (mod 9663676416), clock 30, endpoint 13049309 + 43046721 z. -/
def route942 : Chain :=
  ⟨⟨2929475026, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2929475026 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 2543157 (mod 8388608): B = 2929716946 (mod 9663676416), clock 30, endpoint 117453476 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨2929716946, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2929716946 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 2543347 (mod 8388608): B = 2929935826 (mod 9663676416), clock 30, endpoint 117462251 + 387420489 z. -/
def route944 : Chain :=
  ⟨⟨2929935826, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2929935826 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 2543447 (mod 8388608): B = 2930051026 (mod 9663676416), clock 30, endpoint 9514816328 + 31381059609 z. -/
def route945 : Chain :=
  ⟨⟨2930051026, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2930051026 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 2543611 (mod 8388608): B = 2930239954 (mod 9663676416), clock 30, endpoint 117474443 + 387420489 z. -/
def route946 : Chain :=
  ⟨⟨2930239954, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2930239954 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 2544589 (mod 8388608): B = 2931366610 (mod 9663676416), clock 30, endpoint 39173204 + 129140163 z. -/
def route947 : Chain :=
  ⟨⟨2931366610, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2931366610 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 2544663 (mod 8388608): B = 2931451858 (mod 9663676416), clock 30, endpoint 1057707254 + 3486784401 z. -/
def route948 : Chain :=
  ⟨⟨2931451858, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2931451858 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 2544881 (mod 8388608): B = 2931702994 (mod 9663676416), clock 30, endpoint 1057797866 + 3486784401 z. -/
def route949 : Chain :=
  ⟨⟨2931702994, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2931702994 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 2545323 (mod 8388608): B = 2932212178 (mod 9663676416), clock 30, endpoint 352660529 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨2932212178, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2932212178 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 2545893 (mod 8388608): B = 2932868818 (mod 9663676416), clock 30, endpoint 352739504 + 1162261467 z. -/
def route951 : Chain :=
  ⟨⟨2932868818, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2932868818 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 2546479 (mod 8388608): B = 2933543890 (mod 9663676416), clock 30, endpoint 117606899 + 387420489 z. -/
def route952 : Chain :=
  ⟨⟨2933543890, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933543890 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 2546494 (mod 8388608): B = 2933561170 (mod 9663676416), clock 30, endpoint 117607592 + 387420489 z. -/
def route953 : Chain :=
  ⟨⟨2933561170, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933561170 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 2546503 (mod 8388608): B = 2933571538 (mod 9663676416), clock 30, endpoint 39202670 + 129140163 z. -/
def route954 : Chain :=
  ⟨⟨2933571538, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933571538 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 2546506 (mod 8388608): B = 2933574994 (mod 9663676416), clock 30, endpoint 352824437 + 1162261467 z. -/
def route955 : Chain :=
  ⟨⟨2933574994, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933574994 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 2546639 (mod 8388608): B = 2933728210 (mod 9663676416), clock 30, endpoint 1058528594 + 3486784401 z. -/
def route956 : Chain :=
  ⟨⟨2933728210, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933728210 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 2546646 (mod 8388608): B = 2933736274 (mod 9663676416), clock 30, endpoint 117614612 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨2933736274, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933736274 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 2546767 (mod 8388608): B = 2933875666 (mod 9663676416), clock 30, endpoint 117620201 + 387420489 z. -/
def route958 : Chain :=
  ⟨⟨2933875666, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933875666 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 2546904 (mod 8388608): B = 2934033490 (mod 9663676416), clock 30, endpoint 352879580 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨2934033490, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934033490 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 2546920 (mod 8388608): B = 2934051922 (mod 9663676416), clock 30, endpoint 117627266 + 387420489 z. -/
def route960 : Chain :=
  ⟨⟨2934051922, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934051922 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 2547186 (mod 8388608): B = 2934358354 (mod 9663676416), clock 30, endpoint 117639551 + 387420489 z. -/
def route961 : Chain :=
  ⟨⟨2934358354, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934358354 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 2547439 (mod 8388608): B = 2934649810 (mod 9663676416), clock 30, endpoint 39217079 + 129140163 z. -/
def route962 : Chain :=
  ⟨⟨2934649810, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934649810 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 2547870 (mod 8388608): B = 2935146322 (mod 9663676416), clock 30, endpoint 117671141 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨2935146322, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2935146322 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 2548391 (mod 8388608): B = 2935746514 (mod 9663676416), clock 30, endpoint 353085608 + 1162261467 z. -/
def route964 : Chain :=
  ⟨⟨2935746514, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2935746514 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 2548775 (mod 8388608): B = 2936188882 (mod 9663676416), clock 30, endpoint 1059416435 + 3486784401 z. -/
def route965 : Chain :=
  ⟨⟨2936188882, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2936188882 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 2548778 (mod 8388608): B = 2936192338 (mod 9663676416), clock 30, endpoint 353139227 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨2936192338, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2936192338 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 2548819 (mod 8388608): B = 2936239570 (mod 9663676416), clock 30, endpoint 117714971 + 387420489 z. -/
def route967 : Chain :=
  ⟨⟨2936239570, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2936239570 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 2549378 (mod 8388608): B = 2936883538 (mod 9663676416), clock 30, endpoint 1059667076 + 3486784401 z. -/
def route968 : Chain :=
  ⟨⟨2936883538, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2936883538 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 2549574 (mod 8388608): B = 2937109330 (mod 9663676416), clock 30, endpoint 39249947 + 129140163 z. -/
def route969 : Chain :=
  ⟨⟨2937109330, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2937109330 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 2549901 (mod 8388608): B = 2937486034 (mod 9663676416), clock 30, endpoint 13084994 + 43046721 z. -/
def route970 : Chain :=
  ⟨⟨2937486034, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2937486034 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 2550591 (mod 8388608): B = 2938280914 (mod 9663676416), clock 30, endpoint 117796808 + 387420489 z. -/
def route971 : Chain :=
  ⟨⟨2938280914, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2938280914 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 2551422 (mod 8388608): B = 2939238226 (mod 9663676416), clock 30, endpoint 39278396 + 129140163 z. -/
def route972 : Chain :=
  ⟨⟨2939238226, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2939238226 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 2551838 (mod 8388608): B = 2939717458 (mod 9663676416), clock 30, endpoint 1060689593 + 3486784401 z. -/
def route973 : Chain :=
  ⟨⟨2939717458, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2939717458 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 2552066 (mod 8388608): B = 2939980114 (mod 9663676416), clock 30, endpoint 1060784363 + 3486784401 z. -/
def route974 : Chain :=
  ⟨⟨2939980114, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2939980114 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 2552626 (mod 8388608): B = 2940625234 (mod 9663676416), clock 30, endpoint 1061017130 + 3486784401 z. -/
def route975 : Chain :=
  ⟨⟨2940625234, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2940625234 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 2552726 (mod 8388608): B = 2940740434 (mod 9663676416), clock 30, endpoint 353686232 + 1162261467 z. -/
def route976 : Chain :=
  ⟨⟨2940740434, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2940740434 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 2553358 (mod 8388608): B = 2941468498 (mod 9663676416), clock 30, endpoint 1061321393 + 3486784401 z. -/
def route977 : Chain :=
  ⟨⟨2941468498, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2941468498 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 2553514 (mod 8388608): B = 2941648210 (mod 9663676416), clock 30, endpoint 353795411 + 1162261467 z. -/
def route978 : Chain :=
  ⟨⟨2941648210, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2941648210 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 2554005 (mod 8388608): B = 2942213842 (mod 9663676416), clock 30, endpoint 13106054 + 43046721 z. -/
def route979 : Chain :=
  ⟨⟨2942213842, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2942213842 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 2554627 (mod 8388608): B = 2942930386 (mod 9663676416), clock 30, endpoint 117983207 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨2942930386, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2942930386 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 2554665 (mod 8388608): B = 2942974162 (mod 9663676416), clock 30, endpoint 117984962 + 387420489 z. -/
def route981 : Chain :=
  ⟨⟨2942974162, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2942974162 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 2555007 (mod 8388608): B = 2943368146 (mod 9663676416), clock 30, endpoint 118000757 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨2943368146, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2943368146 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 2555186 (mod 8388608): B = 2943574354 (mod 9663676416), clock 30, endpoint 354027071 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨2943574354, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2943574354 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 2555201 (mod 8388608): B = 2943591634 (mod 9663676416), clock 30, endpoint 354029150 + 1162261467 z. -/
def route984 : Chain :=
  ⟨⟨2943591634, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2943591634 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 2555338 (mod 8388608): B = 2943749458 (mod 9663676416), clock 30, endpoint 354048131 + 1162261467 z. -/
def route985 : Chain :=
  ⟨⟨2943749458, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2943749458 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 2556136 (mod 8388608): B = 2944668754 (mod 9663676416), clock 30, endpoint 354158696 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨2944668754, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2944668754 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 2556212 (mod 8388608): B = 2944756306 (mod 9663676416), clock 30, endpoint 354169226 + 1162261467 z. -/
def route987 : Chain :=
  ⟨⟨2944756306, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2944756306 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 2556499 (mod 8388608): B = 2945086930 (mod 9663676416), clock 30, endpoint 13118852 + 43046721 z. -/
def route988 : Chain :=
  ⟨⟨2945086930, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2945086930 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 2557086 (mod 8388608): B = 2945763154 (mod 9663676416), clock 30, endpoint 354290321 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨2945763154, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2945763154 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 2557203 (mod 8388608): B = 2945897938 (mod 9663676416), clock 30, endpoint 118102178 + 387420489 z. -/
def route990 : Chain :=
  ⟨⟨2945897938, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2945897938 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 2557205 (mod 8388608): B = 2945900242 (mod 9663676416), clock 30, endpoint 39367424 + 129140163 z. -/
def route991 : Chain :=
  ⟨⟨2945900242, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2945900242 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 2557317 (mod 8388608): B = 2946029266 (mod 9663676416), clock 30, endpoint 118107443 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨2946029266, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2946029266 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 2557994 (mod 8388608): B = 2946809170 (mod 9663676416), clock 30, endpoint 118138709 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨2946809170, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2946809170 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 2558217 (mod 8388608): B = 2947066066 (mod 9663676416), clock 30, endpoint 39383003 + 129140163 z. -/
def route994 : Chain :=
  ⟨⟨2947066066, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2947066066 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 2558771 (mod 8388608): B = 2947704274 (mod 9663676416), clock 30, endpoint 354523781 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨2947704274, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2947704274 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 2558994 (mod 8388608): B = 2947961170 (mod 9663676416), clock 30, endpoint 3190992104 + 10460353203 z. -/
def route996 : Chain :=
  ⟨⟨2947961170, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2947961170 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 2559463 (mod 8388608): B = 2948501458 (mod 9663676416), clock 30, endpoint 13134062 + 43046721 z. -/
def route997 : Chain :=
  ⟨⟨2948501458, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2948501458 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 2560601 (mod 8388608): B = 2949812434 (mod 9663676416), clock 30, endpoint 118259111 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨2949812434, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2949812434 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 2560710 (mod 8388608): B = 2949938002 (mod 9663676416), clock 30, endpoint 13140461 + 43046721 z. -/
def route999 : Chain :=
  ⟨⟨2949938002, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2949938002 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 2560728 (mod 8388608): B = 2949958738 (mod 9663676416), clock 30, endpoint 1064384783 + 3486784401 z. -/
def route1000 : Chain :=
  ⟨⟨2949958738, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2949958738 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 2560825 (mod 8388608): B = 2950070482 (mod 9663676416), clock 30, endpoint 354808370 + 1162261467 z. -/
def route1001 : Chain :=
  ⟨⟨2950070482, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2950070482 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 2561155 (mod 8388608): B = 2950450642 (mod 9663676416), clock 30, endpoint 354854090 + 1162261467 z. -/
def route1002 : Chain :=
  ⟨⟨2950450642, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2950450642 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 2561217 (mod 8388608): B = 2950522066 (mod 9663676416), clock 30, endpoint 1064588042 + 3486784401 z. -/
def route1003 : Chain :=
  ⟨⟨2950522066, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2950522066 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 2561283 (mod 8388608): B = 2950598098 (mod 9663676416), clock 30, endpoint 1064615474 + 3486784401 z. -/
def route1004 : Chain :=
  ⟨⟨2950598098, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2950598098 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 2561509 (mod 8388608): B = 2950858450 (mod 9663676416), clock 30, endpoint 354903140 + 1162261467 z. -/
def route1005 : Chain :=
  ⟨⟨2950858450, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2950858450 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 2562181 (mod 8388608): B = 2951632594 (mod 9663676416), clock 30, endpoint 354996245 + 1162261467 z. -/
def route1006 : Chain :=
  ⟨⟨2951632594, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2951632594 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 2562452 (mod 8388608): B = 2951944786 (mod 9663676416), clock 30, endpoint 355033793 + 1162261467 z. -/
def route1007 : Chain :=
  ⟨⟨2951944786, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2951944786 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 2562649 (mod 8388608): B = 2952171730 (mod 9663676416), clock 30, endpoint 355061090 + 1162261467 z. -/
def route1008 : Chain :=
  ⟨⟨2952171730, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2952171730 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 2563018 (mod 8388608): B = 2952596818 (mod 9663676416), clock 30, endpoint 118370738 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨2952596818, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2952596818 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 2563055 (mod 8388608): B = 2952639442 (mod 9663676416), clock 30, endpoint 118372448 + 387420489 z. -/
def route1010 : Chain :=
  ⟨⟨2952639442, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2952639442 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 2563337 (mod 8388608): B = 2952964306 (mod 9663676416), clock 30, endpoint 118385471 + 387420489 z. -/
def route1011 : Chain :=
  ⟨⟨2952964306, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2952964306 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 2563385 (mod 8388608): B = 2953019602 (mod 9663676416), clock 30, endpoint 39462563 + 129140163 z. -/
def route1012 : Chain :=
  ⟨⟨2953019602, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2953019602 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 2563461 (mod 8388608): B = 2953107154 (mod 9663676416), clock 30, endpoint 39463733 + 129140163 z. -/
def route1013 : Chain :=
  ⟨⟨2953107154, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2953107154 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 2563592 (mod 8388608): B = 2953258066 (mod 9663676416), clock 30, endpoint 355191743 + 1162261467 z. -/
def route1014 : Chain :=
  ⟨⟨2953258066, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2953258066 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 2563694 (mod 8388608): B = 2953375570 (mod 9663676416), clock 30, endpoint 118401959 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨2953375570, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2953375570 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 2563902 (mod 8388608): B = 2953615186 (mod 9663676416), clock 30, endpoint 13156841 + 43046721 z. -/
def route1016 : Chain :=
  ⟨⟨2953615186, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2953615186 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 2563960 (mod 8388608): B = 2953682002 (mod 9663676416), clock 30, endpoint 118414244 + 387420489 z. -/
def route1017 : Chain :=
  ⟨⟨2953682002, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2953682002 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 2564280 (mod 8388608): B = 2954050642 (mod 9663676416), clock 30, endpoint 1065861197 + 3486784401 z. -/
def route1018 : Chain :=
  ⟨⟨2954050642, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2954050642 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 2564525 (mod 8388608): B = 2954332882 (mod 9663676416), clock 30, endpoint 39480113 + 129140163 z. -/
def route1019 : Chain :=
  ⟨⟨2954332882, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2954332882 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 2564653 (mod 8388608): B = 2954480338 (mod 9663676416), clock 30, endpoint 4386899 + 14348907 z. -/
def route1020 : Chain :=
  ⟨⟨2954480338, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2954480338 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 2565287 (mod 8388608): B = 2955210706 (mod 9663676416), clock 30, endpoint 355426589 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨2955210706, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2955210706 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 2565392 (mod 8388608): B = 2955331666 (mod 9663676416), clock 30, endpoint 39493460 + 129140163 z. -/
def route1022 : Chain :=
  ⟨⟨2955331666, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2955331666 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 2565462 (mod 8388608): B = 2955412306 (mod 9663676416), clock 30, endpoint 355450835 + 1162261467 z. -/
def route1023 : Chain :=
  ⟨⟨2955412306, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2955412306 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 2565477 (mod 8388608): B = 2955429586 (mod 9663676416), clock 30, endpoint 355452914 + 1162261467 z. -/
def route1024 : Chain :=
  ⟨⟨2955429586, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2955429586 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 2565587 (mod 8388608): B = 2955556306 (mod 9663676416), clock 30, endpoint 118489385 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨2955556306, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2955556306 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 2565734 (mod 8388608): B = 2955725650 (mod 9663676416), clock 30, endpoint 39498725 + 129140163 z. -/
def route1026 : Chain :=
  ⟨⟨2955725650, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2955725650 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 2565745 (mod 8388608): B = 2955738322 (mod 9663676416), clock 30, endpoint 355490045 + 1162261467 z. -/
def route1027 : Chain :=
  ⟨⟨2955738322, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2955738322 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 2566706 (mod 8388608): B = 2956845394 (mod 9663676416), clock 30, endpoint 355623194 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨2956845394, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2956845394 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 2566804 (mod 8388608): B = 2956958290 (mod 9663676416), clock 30, endpoint 355636772 + 1162261467 z. -/
def route1029 : Chain :=
  ⟨⟨2956958290, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2956958290 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 2566872 (mod 8388608): B = 2957036626 (mod 9663676416), clock 30, endpoint 1066938581 + 3486784401 z. -/
def route1030 : Chain :=
  ⟨⟨2957036626, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2957036626 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 2567686 (mod 8388608): B = 2957974354 (mod 9663676416), clock 30, endpoint 39528776 + 129140163 z. -/
def route1031 : Chain :=
  ⟨⟨2957974354, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2957974354 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 2567710 (mod 8388608): B = 2958002002 (mod 9663676416), clock 30, endpoint 39529145 + 129140163 z. -/
def route1032 : Chain :=
  ⟨⟨2958002002, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2958002002 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 2567784 (mod 8388608): B = 2958087250 (mod 9663676416), clock 30, endpoint 1067317661 + 3486784401 z. -/
def route1033 : Chain :=
  ⟨⟨2958087250, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2958087250 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 2568227 (mod 8388608): B = 2958597586 (mod 9663676416), clock 30, endpoint 13179035 + 43046721 z. -/
def route1034 : Chain :=
  ⟨⟨2958597586, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2958597586 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 2569030 (mod 8388608): B = 2959522642 (mod 9663676416), clock 30, endpoint 118648397 + 387420489 z. -/
def route1035 : Chain :=
  ⟨⟨2959522642, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2959522642 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 2569837 (mod 8388608): B = 2960452306 (mod 9663676416), clock 30, endpoint 13187297 + 43046721 z. -/
def route1036 : Chain :=
  ⟨⟨2960452306, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2960452306 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 2570200 (mod 8388608): B = 2960870482 (mod 9663676416), clock 30, endpoint 1068321887 + 3486784401 z. -/
def route1037 : Chain :=
  ⟨⟨2960870482, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2960870482 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 2570263 (mod 8388608): B = 2960943058 (mod 9663676416), clock 30, endpoint 356116025 + 1162261467 z. -/
def route1038 : Chain :=
  ⟨⟨2960943058, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2960943058 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 2571078 (mod 8388608): B = 2961881938 (mod 9663676416), clock 30, endpoint 356228948 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨2961881938, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2961881938 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 2571094 (mod 8388608): B = 2961900370 (mod 9663676416), clock 30, endpoint 356231162 + 1162261467 z. -/
def route1040 : Chain :=
  ⟨⟨2961900370, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2961900370 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 2571599 (mod 8388608): B = 2962482130 (mod 9663676416), clock 30, endpoint 118767044 + 387420489 z. -/
def route1041 : Chain :=
  ⟨⟨2962482130, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2962482130 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 2571626 (mod 8388608): B = 2962513234 (mod 9663676416), clock 30, endpoint 356304872 + 1162261467 z. -/
def route1042 : Chain :=
  ⟨⟨2962513234, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2962513234 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 2571679 (mod 8388608): B = 2962574290 (mod 9663676416), clock 30, endpoint 356312216 + 1162261467 z. -/
def route1043 : Chain :=
  ⟨⟨2962574290, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2962574290 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 2571814 (mod 8388608): B = 2962729810 (mod 9663676416), clock 30, endpoint 39592325 + 129140163 z. -/
def route1044 : Chain :=
  ⟨⟨2962729810, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2962729810 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 2572245 (mod 8388608): B = 2963226322 (mod 9663676416), clock 30, endpoint 118796879 + 387420489 z. -/
def route1045 : Chain :=
  ⟨⟨2963226322, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2963226322 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 2573015 (mod 8388608): B = 2964113362 (mod 9663676416), clock 30, endpoint 13203605 + 43046721 z. -/
def route1046 : Chain :=
  ⟨⟨2964113362, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2964113362 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 2573289 (mod 8388608): B = 2964429010 (mod 9663676416), clock 30, endpoint 39615032 + 129140163 z. -/
def route1047 : Chain :=
  ⟨⟨2964429010, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2964429010 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 2574035 (mod 8388608): B = 2965288402 (mod 9663676416), clock 30, endpoint 356638646 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨2965288402, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2965288402 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 2574249 (mod 8388608): B = 2965534930 (mod 9663676416), clock 30, endpoint 118889432 + 387420489 z. -/
def route1049 : Chain :=
  ⟨⟨2965534930, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2965534930 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 2574815 (mod 8388608): B = 2966186962 (mod 9663676416), clock 30, endpoint 356746715 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨2966186962, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2966186962 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 2575111 (mod 8388608): B = 2966527954 (mod 9663676416), clock 30, endpoint 9633268622 + 31381059609 z. -/
def route1051 : Chain :=
  ⟨⟨2966527954, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2966527954 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 2575855 (mod 8388608): B = 2967385042 (mod 9663676416), clock 30, endpoint 118963604 + 387420489 z. -/
def route1052 : Chain :=
  ⟨⟨2967385042, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2967385042 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 2575966 (mod 8388608): B = 2967512914 (mod 9663676416), clock 30, endpoint 3212155703 + 10460353203 z. -/
def route1053 : Chain :=
  ⟨⟨2967512914, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2967512914 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 2576935 (mod 8388608): B = 2968629202 (mod 9663676416), clock 30, endpoint 1071121340 + 3486784401 z. -/
def route1054 : Chain :=
  ⟨⟨2968629202, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2968629202 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 2577051 (mod 8388608): B = 2968762834 (mod 9663676416), clock 30, endpoint 39672947 + 129140163 z. -/
def route1055 : Chain :=
  ⟨⟨2968762834, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2968762834 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 2577262 (mod 8388608): B = 2969005906 (mod 9663676416), clock 30, endpoint 1071257258 + 3486784401 z. -/
def route1056 : Chain :=
  ⟨⟨2969005906, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2969005906 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 2577461 (mod 8388608): B = 2969235154 (mod 9663676416), clock 30, endpoint 13226420 + 43046721 z. -/
def route1057 : Chain :=
  ⟨⟨2969235154, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2969235154 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 2577583 (mod 8388608): B = 2969375698 (mod 9663676416), clock 30, endpoint 39681137 + 129140163 z. -/
def route1058 : Chain :=
  ⟨⟨2969375698, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2969375698 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 2577666 (mod 8388608): B = 2969471314 (mod 9663676416), clock 30, endpoint 357141728 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨2969471314, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2969471314 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 2577797 (mod 8388608): B = 2969622226 (mod 9663676416), clock 30, endpoint 357159881 + 1162261467 z. -/
def route1060 : Chain :=
  ⟨⟨2969622226, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2969622226 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 2577989 (mod 8388608): B = 2969843410 (mod 9663676416), clock 30, endpoint 119062163 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨2969843410, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2969843410 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 2578008 (mod 8388608): B = 2969865298 (mod 9663676416), clock 30, endpoint 357189113 + 1162261467 z. -/
def route1062 : Chain :=
  ⟨⟨2969865298, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2969865298 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 2578356 (mod 8388608): B = 2970266194 (mod 9663676416), clock 30, endpoint 119079110 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨2970266194, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2970266194 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 2578360 (mod 8388608): B = 2970270802 (mod 9663676416), clock 30, endpoint 357237884 + 1162261467 z. -/
def route1064 : Chain :=
  ⟨⟨2970270802, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2970270802 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 2578366 (mod 8388608): B = 2970277714 (mod 9663676416), clock 30, endpoint 13231064 + 43046721 z. -/
def route1065 : Chain :=
  ⟨⟨2970277714, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2970277714 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 2578392 (mod 8388608): B = 2970307666 (mod 9663676416), clock 30, endpoint 1071726950 + 3486784401 z. -/
def route1066 : Chain :=
  ⟨⟨2970307666, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2970307666 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 2578424 (mod 8388608): B = 2970344530 (mod 9663676416), clock 30, endpoint 119082251 + 387420489 z. -/
def route1067 : Chain :=
  ⟨⟨2970344530, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2970344530 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 2578470 (mod 8388608): B = 2970397522 (mod 9663676416), clock 30, endpoint 119084375 + 387420489 z. -/
def route1068 : Chain :=
  ⟨⟨2970397522, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2970397522 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 2579070 (mod 8388608): B = 2971088722 (mod 9663676416), clock 30, endpoint 119112086 + 387420489 z. -/
def route1069 : Chain :=
  ⟨⟨2971088722, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2971088722 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 2579310 (mod 8388608): B = 2971365202 (mod 9663676416), clock 30, endpoint 357369509 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨2971365202, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2971365202 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 2579412 (mod 8388608): B = 2971482706 (mod 9663676416), clock 30, endpoint 119127881 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨2971482706, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2971482706 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 2579494 (mod 8388608): B = 2971577170 (mod 9663676416), clock 30, endpoint 1072185005 + 3486784401 z. -/
def route1072 : Chain :=
  ⟨⟨2971577170, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2971577170 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 2579766 (mod 8388608): B = 2971890514 (mod 9663676416), clock 30, endpoint 357432689 + 1162261467 z. -/
def route1073 : Chain :=
  ⟨⟨2971890514, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2971890514 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 2579903 (mod 8388608): B = 2972048338 (mod 9663676416), clock 30, endpoint 357451670 + 1162261467 z. -/
def route1074 : Chain :=
  ⟨⟨2972048338, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2972048338 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 2580091 (mod 8388608): B = 2972264914 (mod 9663676416), clock 30, endpoint 357477725 + 1162261467 z. -/
def route1075 : Chain :=
  ⟨⟨2972264914, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2972264914 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 2580523 (mod 8388608): B = 2972762578 (mod 9663676416), clock 30, endpoint 357537572 + 1162261467 z. -/
def route1076 : Chain :=
  ⟨⟨2972762578, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2972762578 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 2580537 (mod 8388608): B = 2972778706 (mod 9663676416), clock 30, endpoint 119179838 + 387420489 z. -/
def route1077 : Chain :=
  ⟨⟨2972778706, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2972778706 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 2580787 (mod 8388608): B = 2973066706 (mod 9663676416), clock 30, endpoint 1072722449 + 3486784401 z. -/
def route1078 : Chain :=
  ⟨⟨2973066706, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2973066706 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 2580919 (mod 8388608): B = 2973218770 (mod 9663676416), clock 30, endpoint 357592439 + 1162261467 z. -/
def route1079 : Chain :=
  ⟨⟨2973218770, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2973218770 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 2581269 (mod 8388608): B = 2973621970 (mod 9663676416), clock 30, endpoint 39737882 + 129140163 z. -/
def route1080 : Chain :=
  ⟨⟨2973621970, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2973621970 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 2582492 (mod 8388608): B = 2975030866 (mod 9663676416), clock 30, endpoint 39756710 + 129140163 z. -/
def route1081 : Chain :=
  ⟨⟨2975030866, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2975030866 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 2582728 (mod 8388608): B = 2975302738 (mod 9663676416), clock 30, endpoint 357843080 + 1162261467 z. -/
def route1082 : Chain :=
  ⟨⟨2975302738, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2975302738 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 2582766 (mod 8388608): B = 2975346514 (mod 9663676416), clock 30, endpoint 357848345 + 1162261467 z. -/
def route1083 : Chain :=
  ⟨⟨2975346514, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2975346514 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 2583319 (mod 8388608): B = 2975983570 (mod 9663676416), clock 30, endpoint 1073774900 + 3486784401 z. -/
def route1084 : Chain :=
  ⟨⟨2975983570, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2975983570 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 2583440 (mod 8388608): B = 2976122962 (mod 9663676416), clock 30, endpoint 119313911 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨2976122962, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2976122962 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 2583502 (mod 8388608): B = 2976194386 (mod 9663676416), clock 30, endpoint 1073850959 + 3486784401 z. -/
def route1086 : Chain :=
  ⟨⟨2976194386, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2976194386 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 2583616 (mod 8388608): B = 2976325714 (mod 9663676416), clock 30, endpoint 1073898344 + 3486784401 z. -/
def route1087 : Chain :=
  ⟨⟨2976325714, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2976325714 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 2584328 (mod 8388608): B = 2977145938 (mod 9663676416), clock 30, endpoint 1074194291 + 3486784401 z. -/
def route1088 : Chain :=
  ⟨⟨2977145938, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2977145938 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 2584942 (mod 8388608): B = 2977853266 (mod 9663676416), clock 30, endpoint 1074449504 + 3486784401 z. -/
def route1089 : Chain :=
  ⟨⟨2977853266, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2977853266 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 2585022 (mod 8388608): B = 2977945426 (mod 9663676416), clock 30, endpoint 1074482759 + 3486784401 z. -/
def route1090 : Chain :=
  ⟨⟨2977945426, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2977945426 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 2585079 (mod 8388608): B = 2978011090 (mod 9663676416), clock 30, endpoint 3223519355 + 10460353203 z. -/
def route1091 : Chain :=
  ⟨⟨2978011090, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2978011090 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 2585599 (mod 8388608): B = 2978610130 (mod 9663676416), clock 30, endpoint 119413622 + 387420489 z. -/
def route1092 : Chain :=
  ⟨⟨2978610130, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2978610130 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 2585606 (mod 8388608): B = 2978618194 (mod 9663676416), clock 30, endpoint 119413946 + 387420489 z. -/
def route1093 : Chain :=
  ⟨⟨2978618194, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2978618194 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 2585955 (mod 8388608): B = 2979020242 (mod 9663676416), clock 30, endpoint 119430065 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨2979020242, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2979020242 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 2585987 (mod 8388608): B = 2979057106 (mod 9663676416), clock 30, endpoint 119431541 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨2979057106, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2979057106 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 2586142 (mod 8388608): B = 2979235666 (mod 9663676416), clock 30, endpoint 1074948293 + 3486784401 z. -/
def route1096 : Chain :=
  ⟨⟨2979235666, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2979235666 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 2586725 (mod 8388608): B = 2979907282 (mod 9663676416), clock 30, endpoint 358396874 + 1162261467 z. -/
def route1097 : Chain :=
  ⟨⟨2979907282, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2979907282 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 2586739 (mod 8388608): B = 2979923410 (mod 9663676416), clock 30, endpoint 119466272 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨2979923410, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2979923410 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 2586926 (mod 8388608): B = 2980138834 (mod 9663676416), clock 30, endpoint 358424723 + 1162261467 z. -/
def route1099 : Chain :=
  ⟨⟨2980138834, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2980138834 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 2586991 (mod 8388608): B = 2980213714 (mod 9663676416), clock 30, endpoint 358433729 + 1162261467 z. -/
def route1100 : Chain :=
  ⟨⟨2980213714, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2980213714 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 2587192 (mod 8388608): B = 2980445266 (mod 9663676416), clock 30, endpoint 358461578 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨2980445266, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2980445266 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 2587507 (mod 8388608): B = 2980808146 (mod 9663676416), clock 30, endpoint 119501741 + 387420489 z. -/
def route1102 : Chain :=
  ⟨⟨2980808146, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2980808146 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 2587818 (mod 8388608): B = 2981166418 (mod 9663676416), clock 30, endpoint 3226934801 + 10460353203 z. -/
def route1103 : Chain :=
  ⟨⟨2981166418, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2981166418 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 2587947 (mod 8388608): B = 2981315026 (mod 9663676416), clock 30, endpoint 358566185 + 1162261467 z. -/
def route1104 : Chain :=
  ⟨⟨2981315026, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2981315026 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 2588423 (mod 8388608): B = 2981863378 (mod 9663676416), clock 30, endpoint 358632137 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨2981863378, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2981863378 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 2588560 (mod 8388608): B = 2982021202 (mod 9663676416), clock 30, endpoint 358651118 + 1162261467 z. -/
def route1106 : Chain :=
  ⟨⟨2982021202, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2982021202 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 2588594 (mod 8388608): B = 2982060370 (mod 9663676416), clock 30, endpoint 119551943 + 387420489 z. -/
def route1107 : Chain :=
  ⟨⟨2982060370, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2982060370 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 2588870 (mod 8388608): B = 2982378322 (mod 9663676416), clock 30, endpoint 39854897 + 129140163 z. -/
def route1108 : Chain :=
  ⟨⟨2982378322, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2982378322 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 2589107 (mod 8388608): B = 2982651346 (mod 9663676416), clock 30, endpoint 358726907 + 1162261467 z. -/
def route1109 : Chain :=
  ⟨⟨2982651346, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2982651346 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 2589310 (mod 8388608): B = 2982885202 (mod 9663676416), clock 30, endpoint 358755032 + 1162261467 z. -/
def route1110 : Chain :=
  ⟨⟨2982885202, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2982885202 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 2589331 (mod 8388608): B = 2982909394 (mod 9663676416), clock 30, endpoint 119585981 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨2982909394, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2982909394 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 2589635 (mod 8388608): B = 2983259602 (mod 9663676416), clock 30, endpoint 119600021 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨2983259602, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2983259602 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 2589652 (mod 8388608): B = 2983279186 (mod 9663676416), clock 30, endpoint 358802417 + 1162261467 z. -/
def route1113 : Chain :=
  ⟨⟨2983279186, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2983279186 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 2589879 (mod 8388608): B = 2983540690 (mod 9663676416), clock 30, endpoint 9688514429 + 31381059609 z. -/
def route1114 : Chain :=
  ⟨⟨2983540690, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2983540690 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 2590065 (mod 8388608): B = 2983754962 (mod 9663676416), clock 30, endpoint 358859639 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨2983754962, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2983754962 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 2590370 (mod 8388608): B = 2984106322 (mod 9663676416), clock 30, endpoint 119633966 + 387420489 z. -/
def route1116 : Chain :=
  ⟨⟨2984106322, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2984106322 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 2590437 (mod 8388608): B = 2984183506 (mod 9663676416), clock 30, endpoint 358911182 + 1162261467 z. -/
def route1117 : Chain :=
  ⟨⟨2984183506, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2984183506 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 2590456 (mod 8388608): B = 2984205394 (mod 9663676416), clock 30, endpoint 119637938 + 387420489 z. -/
def route1118 : Chain :=
  ⟨⟨2984205394, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2984205394 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 2591798 (mod 8388608): B = 2985751378 (mod 9663676416), clock 30, endpoint 3231897752 + 10460353203 z. -/
def route1119 : Chain :=
  ⟨⟨2985751378, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2985751378 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 2591949 (mod 8388608): B = 2985925330 (mod 9663676416), clock 30, endpoint 359120672 + 1162261467 z. -/
def route1120 : Chain :=
  ⟨⟨2985925330, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2985925330 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 2592007 (mod 8388608): B = 2985992146 (mod 9663676416), clock 30, endpoint 1077386123 + 3486784401 z. -/
def route1121 : Chain :=
  ⟨⟨2985992146, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2985992146 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 2592275 (mod 8388608): B = 2986300882 (mod 9663676416), clock 30, endpoint 39907316 + 129140163 z. -/
def route1122 : Chain :=
  ⟨⟨2986300882, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2986300882 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 2592335 (mod 8388608): B = 2986370002 (mod 9663676416), clock 30, endpoint 359174153 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨2986370002, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2986370002 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 2592389 (mod 8388608): B = 2986432210 (mod 9663676416), clock 30, endpoint 39909071 + 129140163 z. -/
def route1124 : Chain :=
  ⟨⟨2986432210, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2986432210 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 2593330 (mod 8388608): B = 2987516242 (mod 9663676416), clock 30, endpoint 359312012 + 1162261467 z. -/
def route1125 : Chain :=
  ⟨⟨2987516242, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2987516242 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 2593415 (mod 8388608): B = 2987614162 (mod 9663676416), clock 30, endpoint 39924866 + 129140163 z. -/
def route1126 : Chain :=
  ⟨⟨2987614162, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2987614162 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 2593681 (mod 8388608): B = 2987920594 (mod 9663676416), clock 30, endpoint 39928961 + 129140163 z. -/
def route1127 : Chain :=
  ⟨⟨2987920594, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2987920594 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 2593774 (mod 8388608): B = 2988027730 (mod 9663676416), clock 30, endpoint 359373530 + 1162261467 z. -/
def route1128 : Chain :=
  ⟨⟨2988027730, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2988027730 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 2593824 (mod 8388608): B = 2988085330 (mod 9663676416), clock 30, endpoint 359380457 + 1162261467 z. -/
def route1129 : Chain :=
  ⟨⟨2988085330, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2988085330 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 2594648 (mod 8388608): B = 2989034578 (mod 9663676416), clock 30, endpoint 359494625 + 1162261467 z. -/
def route1130 : Chain :=
  ⟨⟨2989034578, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989034578 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 2594975 (mod 8388608): B = 2989411282 (mod 9663676416), clock 30, endpoint 359539931 + 1162261467 z. -/
def route1131 : Chain :=
  ⟨⟨2989411282, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989411282 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 2595049 (mod 8388608): B = 2989496530 (mod 9663676416), clock 30, endpoint 39950021 + 129140163 z. -/
def route1132 : Chain :=
  ⟨⟨2989496530, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989496530 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 2595138 (mod 8388608): B = 2989599058 (mod 9663676416), clock 30, endpoint 119854172 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨2989599058, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989599058 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 2595142 (mod 8388608): B = 2989603666 (mod 9663676416), clock 30, endpoint 359563070 + 1162261467 z. -/
def route1134 : Chain :=
  ⟨⟨2989603666, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989603666 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 2595214 (mod 8388608): B = 2989686610 (mod 9663676416), clock 30, endpoint 119857682 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨2989686610, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989686610 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 2595256 (mod 8388608): B = 2989734994 (mod 9663676416), clock 30, endpoint 359578865 + 1162261467 z. -/
def route1136 : Chain :=
  ⟨⟨2989734994, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989734994 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 2595378 (mod 8388608): B = 2989875538 (mod 9663676416), clock 30, endpoint 3236361905 + 10460353203 z. -/
def route1137 : Chain :=
  ⟨⟨2989875538, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989875538 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 2595636 (mod 8388608): B = 2990172754 (mod 9663676416), clock 30, endpoint 359631515 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨2990172754, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2990172754 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 2596419 (mod 8388608): B = 2991074770 (mod 9663676416), clock 30, endpoint 359740001 + 1162261467 z. -/
def route1139 : Chain :=
  ⟨⟨2991074770, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2991074770 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 2596457 (mod 8388608): B = 2991118546 (mod 9663676416), clock 30, endpoint 359745266 + 1162261467 z. -/
def route1140 : Chain :=
  ⟨⟨2991118546, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2991118546 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 2596735 (mod 8388608): B = 2991438802 (mod 9663676416), clock 30, endpoint 39975977 + 129140163 z. -/
def route1141 : Chain :=
  ⟨⟨2991438802, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2991438802 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 2596848 (mod 8388608): B = 2991568978 (mod 9663676416), clock 30, endpoint 119933147 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨2991568978, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2991568978 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 2596903 (mod 8388608): B = 2991632338 (mod 9663676416), clock 30, endpoint 359807060 + 1162261467 z. -/
def route1143 : Chain :=
  ⟨⟨2991632338, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2991632338 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 2597094 (mod 8388608): B = 2991852370 (mod 9663676416), clock 30, endpoint 39981503 + 129140163 z. -/
def route1144 : Chain :=
  ⟨⟨2991852370, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2991852370 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 2597586 (mod 8388608): B = 2992419154 (mod 9663676416), clock 30, endpoint 9717345650 + 31381059609 z. -/
def route1145 : Chain :=
  ⟨⟨2992419154, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2992419154 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 2597935 (mod 8388608): B = 2992821202 (mod 9663676416), clock 30, endpoint 119983349 + 387420489 z. -/
def route1146 : Chain :=
  ⟨⟨2992821202, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2992821202 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 2598066 (mod 8388608): B = 2992972114 (mod 9663676416), clock 30, endpoint 359968196 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨2992972114, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2992972114 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 2598127 (mod 8388608): B = 2993042386 (mod 9663676416), clock 30, endpoint 39997406 + 129140163 z. -/
def route1148 : Chain :=
  ⟨⟨2993042386, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2993042386 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 2598294 (mod 8388608): B = 2993234770 (mod 9663676416), clock 30, endpoint 359999786 + 1162261467 z. -/
def route1149 : Chain :=
  ⟨⟨2993234770, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2993234770 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 2599016 (mod 8388608): B = 2994066514 (mod 9663676416), clock 30, endpoint 360099821 + 1162261467 z. -/
def route1150 : Chain :=
  ⟨⟨2994066514, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2994066514 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 2599054 (mod 8388608): B = 2994110290 (mod 9663676416), clock 30, endpoint 360105086 + 1162261467 z. -/
def route1151 : Chain :=
  ⟨⟨2994110290, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2994110290 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 2599151 (mod 8388608): B = 2994222034 (mod 9663676416), clock 30, endpoint 1080355583 + 3486784401 z. -/
def route1152 : Chain :=
  ⟨⟨2994222034, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2994222034 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 2599410 (mod 8388608): B = 2994520402 (mod 9663676416), clock 30, endpoint 1080463232 + 3486784401 z. -/
def route1153 : Chain :=
  ⟨⟨2994520402, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2994520402 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 2599550 (mod 8388608): B = 2994681682 (mod 9663676416), clock 30, endpoint 360173810 + 1162261467 z. -/
def route1154 : Chain :=
  ⟨⟨2994681682, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2994681682 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 2599683 (mod 8388608): B = 2994834898 (mod 9663676416), clock 30, endpoint 120064079 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨2994834898, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2994834898 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 2599790 (mod 8388608): B = 2994958162 (mod 9663676416), clock 30, endpoint 1080621182 + 3486784401 z. -/
def route1156 : Chain :=
  ⟨⟨2994958162, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2994958162 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 2600006 (mod 8388608): B = 2995206994 (mod 9663676416), clock 30, endpoint 360236990 + 1162261467 z. -/
def route1157 : Chain :=
  ⟨⟨2995206994, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2995206994 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 2600319 (mod 8388608): B = 2995567570 (mod 9663676416), clock 30, endpoint 120093455 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨2995567570, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2995567570 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 2600436 (mod 8388608): B = 2995702354 (mod 9663676416), clock 30, endpoint 1080889697 + 3486784401 z. -/
def route1159 : Chain :=
  ⟨⟨2995702354, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2995702354 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 2600564 (mod 8388608): B = 2995849810 (mod 9663676416), clock 30, endpoint 360314300 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨2995849810, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2995849810 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 2600803 (mod 8388608): B = 2996125138 (mod 9663676416), clock 30, endpoint 13346201 + 43046721 z. -/
def route1161 : Chain :=
  ⟨⟨2996125138, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2996125138 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 2600937 (mod 8388608): B = 2996279506 (mod 9663676416), clock 30, endpoint 120121994 + 387420489 z. -/
def route1162 : Chain :=
  ⟨⟨2996279506, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2996279506 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 2601507 (mod 8388608): B = 2996936146 (mod 9663676416), clock 30, endpoint 120148319 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨2996936146, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2996936146 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 2601735 (mod 8388608): B = 2997198802 (mod 9663676416), clock 30, endpoint 120158849 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨2997198802, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2997198802 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 2601780 (mod 8388608): B = 2997250642 (mod 9663676416), clock 30, endpoint 120160928 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨2997250642, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2997250642 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 2602110 (mod 8388608): B = 2997630802 (mod 9663676416), clock 30, endpoint 40058723 + 129140163 z. -/
def route1166 : Chain :=
  ⟨⟨2997630802, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2997630802 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 2602414 (mod 8388608): B = 2997981010 (mod 9663676416), clock 30, endpoint 1081711865 + 3486784401 z. -/
def route1167 : Chain :=
  ⟨⟨2997981010, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2997981010 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 2602419 (mod 8388608): B = 2997986770 (mod 9663676416), clock 30, endpoint 120190439 + 387420489 z. -/
def route1168 : Chain :=
  ⟨⟨2997986770, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2997986770 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 2602545 (mod 8388608): B = 2998131922 (mod 9663676416), clock 30, endpoint 360588773 + 1162261467 z. -/
def route1169 : Chain :=
  ⟨⟨2998131922, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2998131922 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 2602969 (mod 8388608): B = 2998620370 (mod 9663676416), clock 30, endpoint 13357316 + 43046721 z. -/
def route1170 : Chain :=
  ⟨⟨2998620370, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2998620370 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 2603589 (mod 8388608): B = 2999334610 (mod 9663676416), clock 30, endpoint 40081493 + 129140163 z. -/
def route1171 : Chain :=
  ⟨⟨2999334610, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2999334610 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 2603653 (mod 8388608): B = 2999408338 (mod 9663676416), clock 30, endpoint 13360826 + 43046721 z. -/
def route1172 : Chain :=
  ⟨⟨2999408338, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2999408338 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 2603720 (mod 8388608): B = 2999485522 (mod 9663676416), clock 30, endpoint 360751571 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨2999485522, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2999485522 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 2603768 (mod 8388608): B = 2999540818 (mod 9663676416), clock 30, endpoint 360758225 + 1162261467 z. -/
def route1174 : Chain :=
  ⟨⟨2999540818, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2999540818 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 2603789 (mod 8388608): B = 2999565010 (mod 9663676416), clock 30, endpoint 40084571 + 129140163 z. -/
def route1175 : Chain :=
  ⟨⟨2999565010, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2999565010 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 2604088 (mod 8388608): B = 2999909458 (mod 9663676416), clock 30, endpoint 360802559 + 1162261467 z. -/
def route1176 : Chain :=
  ⟨⟨2999909458, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2999909458 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 2604327 (mod 8388608): B = 3000184786 (mod 9663676416), clock 30, endpoint 120278558 + 387420489 z. -/
def route1177 : Chain :=
  ⟨⟨3000184786, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000184786 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 2604479 (mod 8388608): B = 3000359890 (mod 9663676416), clock 30, endpoint 120285578 + 387420489 z. -/
def route1178 : Chain :=
  ⟨⟨3000359890, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000359890 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 2604483 (mod 8388608): B = 3000364498 (mod 9663676416), clock 30, endpoint 360857288 + 1162261467 z. -/
def route1179 : Chain :=
  ⟨⟨3000364498, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000364498 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 2604697 (mod 8388608): B = 3000611026 (mod 9663676416), clock 30, endpoint 120295646 + 387420489 z. -/
def route1180 : Chain :=
  ⟨⟨3000611026, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000611026 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 2604882 (mod 8388608): B = 3000824146 (mod 9663676416), clock 30, endpoint 120304190 + 387420489 z. -/
def route1181 : Chain :=
  ⟨⟨3000824146, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000824146 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 2604921 (mod 8388608): B = 3000869074 (mod 9663676416), clock 30, endpoint 13367333 + 43046721 z. -/
def route1182 : Chain :=
  ⟨⟨3000869074, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000869074 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 2605067 (mod 8388608): B = 3001037266 (mod 9663676416), clock 30, endpoint 40104245 + 129140163 z. -/
def route1183 : Chain :=
  ⟨⟨3001037266, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3001037266 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 2605075 (mod 8388608): B = 3001046482 (mod 9663676416), clock 30, endpoint 1082817929 + 3486784401 z. -/
def route1184 : Chain :=
  ⟨⟨3001046482, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3001046482 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 2605509 (mod 8388608): B = 3001546450 (mod 9663676416), clock 30, endpoint 360999443 + 1162261467 z. -/
def route1185 : Chain :=
  ⟨⟨3001546450, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3001546450 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 2605870 (mod 8388608): B = 3001962322 (mod 9663676416), clock 30, endpoint 120349820 + 387420489 z. -/
def route1186 : Chain :=
  ⟨⟨3001962322, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3001962322 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 2606239 (mod 8388608): B = 3002387410 (mod 9663676416), clock 30, endpoint 361100585 + 1162261467 z. -/
def route1187 : Chain :=
  ⟨⟨3002387410, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3002387410 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 2606495 (mod 8388608): B = 3002682322 (mod 9663676416), clock 30, endpoint 361136054 + 1162261467 z. -/
def route1188 : Chain :=
  ⟨⟨3002682322, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3002682322 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 2606575 (mod 8388608): B = 3002774482 (mod 9663676416), clock 30, endpoint 120382382 + 387420489 z. -/
def route1189 : Chain :=
  ⟨⟨3002774482, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3002774482 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 2607027 (mod 8388608): B = 3003295186 (mod 9663676416), clock 30, endpoint 361209764 + 1162261467 z. -/
def route1190 : Chain :=
  ⟨⟨3003295186, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3003295186 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 2607082 (mod 8388608): B = 3003358546 (mod 9663676416), clock 30, endpoint 361217384 + 1162261467 z. -/
def route1191 : Chain :=
  ⟨⟨3003358546, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3003358546 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 2607217 (mod 8388608): B = 3003514066 (mod 9663676416), clock 30, endpoint 361236089 + 1162261467 z. -/
def route1192 : Chain :=
  ⟨⟨3003514066, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3003514066 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 2607301 (mod 8388608): B = 3003610834 (mod 9663676416), clock 30, endpoint 13379546 + 43046721 z. -/
def route1193 : Chain :=
  ⟨⟨3003610834, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3003610834 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 2607347 (mod 8388608): B = 3003663826 (mod 9663676416), clock 30, endpoint 40139345 + 129140163 z. -/
def route1194 : Chain :=
  ⟨⟨3003663826, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3003663826 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 2607473 (mod 8388608): B = 3003808978 (mod 9663676416), clock 30, endpoint 120423854 + 387420489 z. -/
def route1195 : Chain :=
  ⟨⟨3003808978, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3003808978 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 2607559 (mod 8388608): B = 3003908050 (mod 9663676416), clock 30, endpoint 361283474 + 1162261467 z. -/
def route1196 : Chain :=
  ⟨⟨3003908050, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3003908050 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 2608145 (mod 8388608): B = 3004583122 (mod 9663676416), clock 30, endpoint 40151630 + 129140163 z. -/
def route1197 : Chain :=
  ⟨⟨3004583122, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3004583122 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 2608162 (mod 8388608): B = 3004602706 (mod 9663676416), clock 30, endpoint 361367021 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨3004602706, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3004602706 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 2608599 (mod 8388608): B = 3005106130 (mod 9663676416), clock 30, endpoint 1084282706 + 3486784401 z. -/
def route1199 : Chain :=
  ⟨⟨3005106130, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3005106130 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 2608606 (mod 8388608): B = 3005114194 (mod 9663676416), clock 30, endpoint 1084285622 + 3486784401 z. -/
def route1200 : Chain :=
  ⟨⟨3005114194, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3005114194 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 2609138 (mod 8388608): B = 3005727058 (mod 9663676416), clock 30, endpoint 120500750 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨3005727058, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3005727058 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 2609203 (mod 8388608): B = 3005801938 (mod 9663676416), clock 30, endpoint 1084533761 + 3486784401 z. -/
def route1202 : Chain :=
  ⟨⟨3005801938, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3005801938 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 2609252 (mod 8388608): B = 3005858386 (mod 9663676416), clock 30, endpoint 120506015 + 387420489 z. -/
def route1203 : Chain :=
  ⟨⟨3005858386, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3005858386 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 2609467 (mod 8388608): B = 3006106066 (mod 9663676416), clock 30, endpoint 13390661 + 43046721 z. -/
def route1204 : Chain :=
  ⟨⟨3006106066, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006106066 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 2609511 (mod 8388608): B = 3006156754 (mod 9663676416), clock 30, endpoint 1084661786 + 3486784401 z. -/
def route1205 : Chain :=
  ⟨⟨3006156754, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006156754 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 2609720 (mod 8388608): B = 3006397522 (mod 9663676416), clock 30, endpoint 361582886 + 1162261467 z. -/
def route1206 : Chain :=
  ⟨⟨3006397522, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006397522 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 2609837 (mod 8388608): B = 3006532306 (mod 9663676416), clock 30, endpoint 13392560 + 43046721 z. -/
def route1207 : Chain :=
  ⟨⟨3006532306, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006532306 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 2610096 (mod 8388608): B = 3006830674 (mod 9663676416), clock 30, endpoint 120544994 + 387420489 z. -/
def route1208 : Chain :=
  ⟨⟨3006830674, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006830674 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 2610197 (mod 8388608): B = 3006947026 (mod 9663676416), clock 30, endpoint 40183220 + 129140163 z. -/
def route1209 : Chain :=
  ⟨⟨3006947026, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006947026 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 2610210 (mod 8388608): B = 3006962002 (mod 9663676416), clock 30, endpoint 120550259 + 387420489 z. -/
def route1210 : Chain :=
  ⟨⟨3006962002, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006962002 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 2610474 (mod 8388608): B = 3007266130 (mod 9663676416), clock 30, endpoint 1085062061 + 3486784401 z. -/
def route1211 : Chain :=
  ⟨⟨3007266130, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3007266130 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 2610936 (mod 8388608): B = 3007798354 (mod 9663676416), clock 30, endpoint 361751366 + 1162261467 z. -/
def route1212 : Chain :=
  ⟨⟨3007798354, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3007798354 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 2611719 (mod 8388608): B = 3008700370 (mod 9663676416), clock 30, endpoint 361859852 + 1162261467 z. -/
def route1213 : Chain :=
  ⟨⟨3008700370, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3008700370 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 2612403 (mod 8388608): B = 3009488338 (mod 9663676416), clock 30, endpoint 361954622 + 1162261467 z. -/
def route1214 : Chain :=
  ⟨⟨3009488338, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3009488338 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 2612591 (mod 8388608): B = 3009704914 (mod 9663676416), clock 30, endpoint 40220075 + 129140163 z. -/
def route1215 : Chain :=
  ⟨⟨3009704914, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3009704914 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 2613731 (mod 8388608): B = 3011018194 (mod 9663676416), clock 30, endpoint 40237625 + 129140163 z. -/
def route1216 : Chain :=
  ⟨⟨3011018194, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3011018194 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 2614126 (mod 8388608): B = 3011473234 (mod 9663676416), clock 30, endpoint 362193347 + 1162261467 z. -/
def route1217 : Chain :=
  ⟨⟨3011473234, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3011473234 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 2614255 (mod 8388608): B = 3011621842 (mod 9663676416), clock 30, endpoint 13415231 + 43046721 z. -/
def route1218 : Chain :=
  ⟨⟨3011621842, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3011621842 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 2614326 (mod 8388608): B = 3011703634 (mod 9663676416), clock 30, endpoint 362221058 + 1162261467 z. -/
def route1219 : Chain :=
  ⟨⟨3011703634, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3011703634 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 2614734 (mod 8388608): B = 3012173650 (mod 9663676416), clock 30, endpoint 362277587 + 1162261467 z. -/
def route1220 : Chain :=
  ⟨⟨3012173650, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3012173650 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 2615242 (mod 8388608): B = 3012758866 (mod 9663676416), clock 30, endpoint 1087043915 + 3486784401 z. -/
def route1221 : Chain :=
  ⟨⟨3012758866, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3012758866 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 2615723 (mod 8388608): B = 3013312978 (mod 9663676416), clock 30, endpoint 13422764 + 43046721 z. -/
def route1222 : Chain :=
  ⟨⟨3013312978, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3013312978 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 2615731 (mod 8388608): B = 3013322194 (mod 9663676416), clock 30, endpoint 1087247171 + 3486784401 z. -/
def route1223 : Chain :=
  ⟨⟨3013322194, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3013322194 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 2615736 (mod 8388608): B = 3013327954 (mod 9663676416), clock 30, endpoint 1087249250 + 3486784401 z. -/
def route1224 : Chain :=
  ⟨⟨3013327954, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3013327954 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 2616080 (mod 8388608): B = 3013724242 (mod 9663676416), clock 30, endpoint 40273787 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨3013724242, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3013724242 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 2616354 (mod 8388608): B = 3014039890 (mod 9663676416), clock 30, endpoint 1087506125 + 3486784401 z. -/
def route1226 : Chain :=
  ⟨⟨3014039890, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3014039890 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 2616686 (mod 8388608): B = 3014422354 (mod 9663676416), clock 30, endpoint 1087644125 + 3486784401 z. -/
def route1227 : Chain :=
  ⟨⟨3014422354, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3014422354 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 2617491 (mod 8388608): B = 3015349714 (mod 9663676416), clock 30, endpoint 120886526 + 387420489 z. -/
def route1228 : Chain :=
  ⟨⟨3015349714, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3015349714 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 2618335 (mod 8388608): B = 3016322002 (mod 9663676416), clock 30, endpoint 120925505 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨3016322002, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3016322002 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 2618947 (mod 8388608): B = 3017027026 (mod 9663676416), clock 30, endpoint 362861309 + 1162261467 z. -/
def route1230 : Chain :=
  ⟨⟨3017027026, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3017027026 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 2618981 (mod 8388608): B = 3017066194 (mod 9663676416), clock 30, endpoint 120955340 + 387420489 z. -/
def route1231 : Chain :=
  ⟨⟨3017066194, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3017066194 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 2619049 (mod 8388608): B = 3017144530 (mod 9663676416), clock 30, endpoint 120958481 + 387420489 z. -/
def route1232 : Chain :=
  ⟨⟨3017144530, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3017144530 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 2619209 (mod 8388608): B = 3017328850 (mod 9663676416), clock 30, endpoint 120965870 + 387420489 z. -/
def route1233 : Chain :=
  ⟨⟨3017328850, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3017328850 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 2619274 (mod 8388608): B = 3017403730 (mod 9663676416), clock 30, endpoint 362906615 + 1162261467 z. -/
def route1234 : Chain :=
  ⟨⟨3017403730, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3017403730 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 2619354 (mod 8388608): B = 3017495890 (mod 9663676416), clock 30, endpoint 1088753096 + 3486784401 z. -/
def route1235 : Chain :=
  ⟨⟨3017495890, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3017495890 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 2619806 (mod 8388608): B = 3018016594 (mod 9663676416), clock 30, endpoint 362980325 + 1162261467 z. -/
def route1236 : Chain :=
  ⟨⟨3018016594, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3018016594 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 2620645 (mod 8388608): B = 3018983122 (mod 9663676416), clock 30, endpoint 121032191 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨3018983122, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3018983122 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 2620714 (mod 8388608): B = 3019062610 (mod 9663676416), clock 30, endpoint 121035377 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨3019062610, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3019062610 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 2620974 (mod 8388608): B = 3019362130 (mod 9663676416), clock 30, endpoint 363142154 + 1162261467 z. -/
def route1239 : Chain :=
  ⟨⟨3019362130, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3019362130 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 2621101 (mod 8388608): B = 3019508434 (mod 9663676416), clock 30, endpoint 121053251 + 387420489 z. -/
def route1240 : Chain :=
  ⟨⟨3019508434, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3019508434 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 2621170 (mod 8388608): B = 3019587922 (mod 9663676416), clock 30, endpoint 121056437 + 387420489 z. -/
def route1241 : Chain :=
  ⟨⟨3019587922, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3019587922 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 2621331 (mod 8388608): B = 3019773394 (mod 9663676416), clock 30, endpoint 40354625 + 129140163 z. -/
def route1242 : Chain :=
  ⟨⟨3019773394, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3019773394 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 2621697 (mod 8388608): B = 3020195026 (mod 9663676416), clock 30, endpoint 40360259 + 129140163 z. -/
def route1243 : Chain :=
  ⟨⟨3020195026, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3020195026 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 2622149 (mod 8388608): B = 3020715730 (mod 9663676416), clock 30, endpoint 13455740 + 43046721 z. -/
def route1244 : Chain :=
  ⟨⟨3020715730, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3020715730 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 2622571 (mod 8388608): B = 3021201874 (mod 9663676416), clock 30, endpoint 40373714 + 129140163 z. -/
def route1245 : Chain :=
  ⟨⟨3021201874, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3021201874 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 2623006 (mod 8388608): B = 3021702994 (mod 9663676416), clock 30, endpoint 3270813230 + 10460353203 z. -/
def route1246 : Chain :=
  ⟨⟨3021702994, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3021702994 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 2623134 (mod 8388608): B = 3021850450 (mod 9663676416), clock 30, endpoint 1090324280 + 3486784401 z. -/
def route1247 : Chain :=
  ⟨⟨3021850450, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3021850450 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 2623337 (mod 8388608): B = 3022084306 (mod 9663676416), clock 30, endpoint 363469553 + 1162261467 z. -/
def route1248 : Chain :=
  ⟨⟨3022084306, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3022084306 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 2623611 (mod 8388608): B = 3022399954 (mod 9663676416), clock 30, endpoint 40389725 + 129140163 z. -/
def route1249 : Chain :=
  ⟨⟨3022399954, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3022399954 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 2624547 (mod 8388608): B = 3023478226 (mod 9663676416), clock 30, endpoint 40404134 + 129140163 z. -/
def route1250 : Chain :=
  ⟨⟨3023478226, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3023478226 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 2624695 (mod 8388608): B = 3023648722 (mod 9663676416), clock 30, endpoint 9818758082 + 31381059609 z. -/
def route1251 : Chain :=
  ⟨⟨3023648722, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3023648722 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 2624851 (mod 8388608): B = 3023828434 (mod 9663676416), clock 30, endpoint 40408814 + 129140163 z. -/
def route1252 : Chain :=
  ⟨⟨3023828434, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3023828434 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 2624970 (mod 8388608): B = 3023965522 (mod 9663676416), clock 30, endpoint 121231937 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨3023965522, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3023965522 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 2625015 (mod 8388608): B = 3024017362 (mod 9663676416), clock 30, endpoint 121234016 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨3024017362, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3024017362 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 2625403 (mod 8388608): B = 3024464338 (mod 9663676416), clock 30, endpoint 4490813 + 14348907 z. -/
def route1255 : Chain :=
  ⟨⟨3024464338, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3024464338 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 2625654 (mod 8388608): B = 3024753490 (mod 9663676416), clock 30, endpoint 121263527 + 387420489 z. -/
def route1256 : Chain :=
  ⟨⟨3024753490, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3024753490 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 2625846 (mod 8388608): B = 3024974674 (mod 9663676416), clock 30, endpoint 363817181 + 1162261467 z. -/
def route1257 : Chain :=
  ⟨⟨3024974674, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3024974674 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 2625970 (mod 8388608): B = 3025117522 (mod 9663676416), clock 30, endpoint 363834362 + 1162261467 z. -/
def route1258 : Chain :=
  ⟨⟨3025117522, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3025117522 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 2626058 (mod 8388608): B = 3025218898 (mod 9663676416), clock 30, endpoint 363846554 + 1162261467 z. -/
def route1259 : Chain :=
  ⟨⟨3025218898, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3025218898 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 2626312 (mod 8388608): B = 3025511506 (mod 9663676416), clock 30, endpoint 363881747 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨3025511506, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3025511506 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 2626599 (mod 8388608): B = 3025842130 (mod 9663676416), clock 30, endpoint 1091764532 + 3486784401 z. -/
def route1261 : Chain :=
  ⟨⟨3025842130, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3025842130 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 2626648 (mod 8388608): B = 3025898578 (mod 9663676416), clock 30, endpoint 1091784899 + 3486784401 z. -/
def route1262 : Chain :=
  ⟨⟨3025898578, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3025898578 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 2626680 (mod 8388608): B = 3025935442 (mod 9663676416), clock 30, endpoint 121310912 + 387420489 z. -/
def route1263 : Chain :=
  ⟨⟨3025935442, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3025935442 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 2626692 (mod 8388608): B = 3025949266 (mod 9663676416), clock 30, endpoint 363934397 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨3025949266, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3025949266 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 2626920 (mod 8388608): B = 3026211922 (mod 9663676416), clock 30, endpoint 363965987 + 1162261467 z. -/
def route1265 : Chain :=
  ⟨⟨3026211922, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3026211922 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 2626998 (mod 8388608): B = 3026301778 (mod 9663676416), clock 30, endpoint 363976793 + 1162261467 z. -/
def route1266 : Chain :=
  ⟨⟨3026301778, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3026301778 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 2627551 (mod 8388608): B = 3026938834 (mod 9663676416), clock 30, endpoint 364053413 + 1162261467 z. -/
def route1267 : Chain :=
  ⟨⟨3026938834, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3026938834 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 2627698 (mod 8388608): B = 3027108178 (mod 9663676416), clock 30, endpoint 364073780 + 1162261467 z. -/
def route1268 : Chain :=
  ⟨⟨3027108178, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3027108178 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 2628371 (mod 8388608): B = 3027883474 (mod 9663676416), clock 30, endpoint 364167029 + 1162261467 z. -/
def route1269 : Chain :=
  ⟨⟨3027883474, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3027883474 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 2628435 (mod 8388608): B = 3027957202 (mod 9663676416), clock 30, endpoint 121391966 + 387420489 z. -/
def route1270 : Chain :=
  ⟨⟨3027957202, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3027957202 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 2628615 (mod 8388608): B = 3028164562 (mod 9663676416), clock 30, endpoint 364200833 + 1162261467 z. -/
def route1271 : Chain :=
  ⟨⟨3028164562, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028164562 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 2628626 (mod 8388608): B = 3028177234 (mod 9663676416), clock 30, endpoint 121400786 + 387420489 z. -/
def route1272 : Chain :=
  ⟨⟨3028177234, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028177234 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 2628721 (mod 8388608): B = 3028286674 (mod 9663676416), clock 30, endpoint 1092646556 + 3486784401 z. -/
def route1273 : Chain :=
  ⟨⟨3028286674, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028286674 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 2628930 (mod 8388608): B = 3028527442 (mod 9663676416), clock 30, endpoint 121414826 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨3028527442, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028527442 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 2629143 (mod 8388608): B = 3028772818 (mod 9663676416), clock 30, endpoint 121424663 + 387420489 z. -/
def route1275 : Chain :=
  ⟨⟨3028772818, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028772818 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 2631214 (mod 8388608): B = 3031158610 (mod 9663676416), clock 30, endpoint 364560932 + 1162261467 z. -/
def route1276 : Chain :=
  ⟨⟨3031158610, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3031158610 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 2631796 (mod 8388608): B = 3031829074 (mod 9663676416), clock 30, endpoint 1093924703 + 3486784401 z. -/
def route1277 : Chain :=
  ⟨⟨3031829074, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3031829074 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 2632062 (mod 8388608): B = 3032135506 (mod 9663676416), clock 30, endpoint 9846317414 + 31381059609 z. -/
def route1278 : Chain :=
  ⟨⟨3032135506, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3032135506 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 2632367 (mod 8388608): B = 3032486866 (mod 9663676416), clock 30, endpoint 13508174 + 43046721 z. -/
def route1279 : Chain :=
  ⟨⟨3032486866, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3032486866 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 2632753 (mod 8388608): B = 3032931538 (mod 9663676416), clock 30, endpoint 121591388 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨3032931538, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3032931538 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 2634019 (mod 8388608): B = 3034389970 (mod 9663676416), clock 30, endpoint 364949570 + 1162261467 z. -/
def route1281 : Chain :=
  ⟨⟨3034389970, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3034389970 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 2634083 (mod 8388608): B = 3034463698 (mod 9663676416), clock 30, endpoint 121652813 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨3034463698, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3034463698 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 2634197 (mod 8388608): B = 3034595026 (mod 9663676416), clock 30, endpoint 121658078 + 387420489 z. -/
def route1283 : Chain :=
  ⟨⟨3034595026, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3034595026 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 2634800 (mod 8388608): B = 3035289682 (mod 9663676416), clock 30, endpoint 40561976 + 129140163 z. -/
def route1284 : Chain :=
  ⟨⟨3035289682, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3035289682 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 2634840 (mod 8388608): B = 3035335762 (mod 9663676416), clock 30, endpoint 365063321 + 1162261467 z. -/
def route1285 : Chain :=
  ⟨⟨3035335762, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3035335762 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 2635079 (mod 8388608): B = 3035611090 (mod 9663676416), clock 30, endpoint 121698812 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨3035611090, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3035611090 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 2635497 (mod 8388608): B = 3036092626 (mod 9663676416), clock 30, endpoint 121718117 + 387420489 z. -/
def route1287 : Chain :=
  ⟨⟨3036092626, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3036092626 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 2635566 (mod 8388608): B = 3036172114 (mod 9663676416), clock 30, endpoint 1095491729 + 3486784401 z. -/
def route1288 : Chain :=
  ⟨⟨3036172114, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3036172114 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 2635611 (mod 8388608): B = 3036223954 (mod 9663676416), clock 30, endpoint 121723382 + 387420489 z. -/
def route1289 : Chain :=
  ⟨⟨3036223954, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3036223954 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 2636143 (mod 8388608): B = 3036836818 (mod 9663676416), clock 30, endpoint 121747952 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨3036836818, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3036836818 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 2636432 (mod 8388608): B = 3037169746 (mod 9663676416), clock 30, endpoint 121761299 + 387420489 z. -/
def route1291 : Chain :=
  ⟨⟨3037169746, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3037169746 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 2636506 (mod 8388608): B = 3037254994 (mod 9663676416), clock 30, endpoint 1095882446 + 3486784401 z. -/
def route1292 : Chain :=
  ⟨⟨3037254994, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3037254994 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 2636546 (mod 8388608): B = 3037301074 (mod 9663676416), clock 30, endpoint 121766564 + 387420489 z. -/
def route1293 : Chain :=
  ⟨⟨3037301074, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3037301074 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 2637225 (mod 8388608): B = 3038083282 (mod 9663676416), clock 30, endpoint 40599308 + 129140163 z. -/
def route1294 : Chain :=
  ⟨⟨3038083282, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3038083282 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 2637366 (mod 8388608): B = 3038245714 (mod 9663676416), clock 30, endpoint 365413304 + 1162261467 z. -/
def route1295 : Chain :=
  ⟨⟨3038245714, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3038245714 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 2637393 (mod 8388608): B = 3038276818 (mod 9663676416), clock 30, endpoint 365417045 + 1162261467 z. -/
def route1296 : Chain :=
  ⟨⟨3038276818, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3038276818 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 2637643 (mod 8388608): B = 3038564818 (mod 9663676416), clock 30, endpoint 40605743 + 129140163 z. -/
def route1297 : Chain :=
  ⟨⟨3038564818, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3038564818 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 2638175 (mod 8388608): B = 3039177682 (mod 9663676416), clock 30, endpoint 40613933 + 129140163 z. -/
def route1298 : Chain :=
  ⟨⟨3039177682, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3039177682 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 2638403 (mod 8388608): B = 3039440338 (mod 9663676416), clock 30, endpoint 40617443 + 129140163 z. -/
def route1299 : Chain :=
  ⟨⟨3039440338, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3039440338 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 2638603 (mod 8388608): B = 3039670738 (mod 9663676416), clock 30, endpoint 121861565 + 387420489 z. -/
def route1300 : Chain :=
  ⟨⟨3039670738, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3039670738 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 2639215 (mod 8388608): B = 3040375762 (mod 9663676416), clock 30, endpoint 40629944 + 129140163 z. -/
def route1301 : Chain :=
  ⟨⟨3040375762, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3040375762 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 2639465 (mod 8388608): B = 3040663762 (mod 9663676416), clock 30, endpoint 9874011395 + 31381059609 z. -/
def route1302 : Chain :=
  ⟨⟨3040663762, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3040663762 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 2639695 (mod 8388608): B = 3040928722 (mod 9663676416), clock 30, endpoint 40637333 + 129140163 z. -/
def route1303 : Chain :=
  ⟨⟨3040928722, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3040928722 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 2640847 (mod 8388608): B = 3042255826 (mod 9663676416), clock 30, endpoint 121965203 + 387420489 z. -/
def route1304 : Chain :=
  ⟨⟨3042255826, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3042255826 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 2640947 (mod 8388608): B = 3042371026 (mod 9663676416), clock 30, endpoint 1097728382 + 3486784401 z. -/
def route1305 : Chain :=
  ⟨⟨3042371026, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3042371026 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 2640978 (mod 8388608): B = 3042406738 (mod 9663676416), clock 30, endpoint 365913755 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨3042406738, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3042406738 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 2641253 (mod 8388608): B = 3042723538 (mod 9663676416), clock 30, endpoint 40661318 + 129140163 z. -/
def route1307 : Chain :=
  ⟨⟨3042723538, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3042723538 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 2641336 (mod 8388608): B = 3042819154 (mod 9663676416), clock 30, endpoint 365963357 + 1162261467 z. -/
def route1308 : Chain :=
  ⟨⟨3042819154, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3042819154 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 2641608 (mod 8388608): B = 3043132498 (mod 9663676416), clock 30, endpoint 122000348 + 387420489 z. -/
def route1309 : Chain :=
  ⟨⟨3043132498, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3043132498 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 2641747 (mod 8388608): B = 3043292626 (mod 9663676416), clock 30, endpoint 40668923 + 129140163 z. -/
def route1310 : Chain :=
  ⟨⟨3043292626, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3043292626 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 2642232 (mod 8388608): B = 3043851346 (mod 9663676416), clock 30, endpoint 366087500 + 1162261467 z. -/
def route1311 : Chain :=
  ⟨⟨3043851346, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3043851346 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 2642328 (mod 8388608): B = 3043961938 (mod 9663676416), clock 30, endpoint 1098302402 + 3486784401 z. -/
def route1312 : Chain :=
  ⟨⟨3043961938, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3043961938 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 2642390 (mod 8388608): B = 3044033362 (mod 9663676416), clock 30, endpoint 366109391 + 1162261467 z. -/
def route1313 : Chain :=
  ⟨⟨3044033362, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3044033362 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 2642482 (mod 8388608): B = 3044139346 (mod 9663676416), clock 30, endpoint 122040713 + 387420489 z. -/
def route1314 : Chain :=
  ⟨⟨3044139346, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3044139346 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 2642740 (mod 8388608): B = 3044436562 (mod 9663676416), clock 30, endpoint 122052629 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨3044436562, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3044436562 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 2642752 (mod 8388608): B = 3044450386 (mod 9663676416), clock 30, endpoint 366159548 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨3044450386, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3044450386 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 2642775 (mod 8388608): B = 3044476882 (mod 9663676416), clock 30, endpoint 366162734 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨3044476882, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3044476882 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 2642846 (mod 8388608): B = 3044558674 (mod 9663676416), clock 30, endpoint 366172571 + 1162261467 z. -/
def route1318 : Chain :=
  ⟨⟨3044558674, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3044558674 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 2642899 (mod 8388608): B = 3044619730 (mod 9663676416), clock 30, endpoint 122059973 + 387420489 z. -/
def route1319 : Chain :=
  ⟨⟨3044619730, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3044619730 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 2643525 (mod 8388608): B = 3045340882 (mod 9663676416), clock 30, endpoint 13565432 + 43046721 z. -/
def route1320 : Chain :=
  ⟨⟨3045340882, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3045340882 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 2643786 (mod 8388608): B = 3045641554 (mod 9663676416), clock 30, endpoint 366302810 + 1162261467 z. -/
def route1321 : Chain :=
  ⟨⟨3045641554, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3045641554 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 2645078 (mod 8388608): B = 3047129938 (mod 9663676416), clock 30, endpoint 366481820 + 1162261467 z. -/
def route1322 : Chain :=
  ⟨⟨3047129938, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3047129938 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 2645165 (mod 8388608): B = 3047230162 (mod 9663676416), clock 30, endpoint 1099481627 + 3486784401 z. -/
def route1323 : Chain :=
  ⟨⟨3047230162, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3047230162 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 2645648 (mod 8388608): B = 3047786578 (mod 9663676416), clock 30, endpoint 366560795 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨3047786578, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3047786578 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 2646148 (mod 8388608): B = 3048362578 (mod 9663676416), clock 30, endpoint 40736675 + 129140163 z. -/
def route1325 : Chain :=
  ⟨⟨3048362578, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3048362578 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 2646800 (mod 8388608): B = 3049113682 (mod 9663676416), clock 30, endpoint 366720407 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨3049113682, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3049113682 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 2647288 (mod 8388608): B = 3049675858 (mod 9663676416), clock 30, endpoint 40754225 + 129140163 z. -/
def route1327 : Chain :=
  ⟨⟨3049675858, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3049675858 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 2647466 (mod 8388608): B = 3049880914 (mod 9663676416), clock 30, endpoint 1100438048 + 3486784401 z. -/
def route1328 : Chain :=
  ⟨⟨3049880914, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3049880914 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 2647523 (mod 8388608): B = 3049946578 (mod 9663676416), clock 30, endpoint 366820589 + 1162261467 z. -/
def route1329 : Chain :=
  ⟨⟨3049946578, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3049946578 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 2648302 (mod 8388608): B = 3050843986 (mod 9663676416), clock 30, endpoint 1100785538 + 3486784401 z. -/
def route1330 : Chain :=
  ⟨⟨3050843986, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3050843986 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 2648350 (mod 8388608): B = 3050899282 (mod 9663676416), clock 30, endpoint 1100805491 + 3486784401 z. -/
def route1331 : Chain :=
  ⟨⟨3050899282, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3050899282 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 2648585 (mod 8388608): B = 3051170002 (mod 9663676416), clock 30, endpoint 122322575 + 387420489 z. -/
def route1332 : Chain :=
  ⟨⟨3051170002, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3051170002 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 2649150 (mod 8388608): B = 3051820882 (mod 9663676416), clock 30, endpoint 40782890 + 129140163 z. -/
def route1333 : Chain :=
  ⟨⟨3051820882, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3051820882 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 2649521 (mod 8388608): B = 3052248274 (mod 9663676416), clock 30, endpoint 367097408 + 1162261467 z. -/
def route1334 : Chain :=
  ⟨⟨3052248274, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3052248274 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 2649839 (mod 8388608): B = 3052614610 (mod 9663676416), clock 30, endpoint 122380490 + 387420489 z. -/
def route1335 : Chain :=
  ⟨⟨3052614610, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3052614610 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 2650309 (mod 8388608): B = 3053156050 (mod 9663676416), clock 30, endpoint 122402198 + 387420489 z. -/
def route1336 : Chain :=
  ⟨⟨3053156050, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3053156050 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 2650591 (mod 8388608): B = 3053480914 (mod 9663676416), clock 30, endpoint 367245659 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨3053480914, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3053480914 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 2650862 (mod 8388608): B = 3053793106 (mod 9663676416), clock 30, endpoint 367283207 + 1162261467 z. -/
def route1338 : Chain :=
  ⟨⟨3053793106, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3053793106 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 2650865 (mod 8388608): B = 3053796562 (mod 9663676416), clock 30, endpoint 122427875 + 387420489 z. -/
def route1339 : Chain :=
  ⟨⟨3053796562, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3053796562 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 2651090 (mod 8388608): B = 3054055762 (mod 9663676416), clock 30, endpoint 367314797 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨3054055762, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3054055762 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 2651171 (mod 8388608): B = 3054149074 (mod 9663676416), clock 30, endpoint 40814003 + 129140163 z. -/
def route1341 : Chain :=
  ⟨⟨3054149074, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3054149074 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 2651491 (mod 8388608): B = 3054517714 (mod 9663676416), clock 30, endpoint 13606310 + 43046721 z. -/
def route1342 : Chain :=
  ⟨⟨3054517714, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3054517714 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 2651558 (mod 8388608): B = 3054594898 (mod 9663676416), clock 30, endpoint 367379639 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨3054594898, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3054594898 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 2651774 (mod 8388608): B = 3054843730 (mod 9663676416), clock 30, endpoint 367409567 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨3054843730, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3054843730 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 2652887 (mod 8388608): B = 3056125906 (mod 9663676416), clock 30, endpoint 122521259 + 387420489 z. -/
def route1345 : Chain :=
  ⟨⟨3056125906, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3056125906 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 2652905 (mod 8388608): B = 3056146642 (mod 9663676416), clock 30, endpoint 40840697 + 129140163 z. -/
def route1346 : Chain :=
  ⟨⟨3056146642, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3056146642 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 2653784 (mod 8388608): B = 3057159250 (mod 9663676416), clock 30, endpoint 122562686 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨3057159250, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3057159250 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 2654164 (mod 8388608): B = 3057597010 (mod 9663676416), clock 30, endpoint 122580236 + 387420489 z. -/
def route1348 : Chain :=
  ⟨⟨3057597010, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3057597010 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 2654449 (mod 8388608): B = 3057925330 (mod 9663676416), clock 30, endpoint 367780196 + 1162261467 z. -/
def route1349 : Chain :=
  ⟨⟨3057925330, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3057925330 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 2655527 (mod 8388608): B = 3059167186 (mod 9663676416), clock 30, endpoint 40881062 + 129140163 z. -/
def route1350 : Chain :=
  ⟨⟨3059167186, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3059167186 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 2656810 (mod 8388608): B = 3060645202 (mod 9663676416), clock 30, endpoint 368107316 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨3060645202, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3060645202 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 2656895 (mod 8388608): B = 3060743122 (mod 9663676416), clock 30, endpoint 40902122 + 129140163 z. -/
def route1352 : Chain :=
  ⟨⟨3060743122, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3060743122 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 2657009 (mod 8388608): B = 3060874450 (mod 9663676416), clock 30, endpoint 40903877 + 129140163 z. -/
def route1353 : Chain :=
  ⟨⟨3060874450, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3060874450 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 2657494 (mod 8388608): B = 3061433170 (mod 9663676416), clock 30, endpoint 368202086 + 1162261467 z. -/
def route1354 : Chain :=
  ⟨⟨3061433170, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3061433170 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 2657624 (mod 8388608): B = 3061582930 (mod 9663676416), clock 30, endpoint 368220098 + 1162261467 z. -/
def route1355 : Chain :=
  ⟨⟨3061582930, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3061582930 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 2657693 (mod 8388608): B = 3061662418 (mod 9663676416), clock 30, endpoint 40914407 + 129140163 z. -/
def route1356 : Chain :=
  ⟨⟨3061662418, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3061662418 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 2657862 (mod 8388608): B = 3061857106 (mod 9663676416), clock 30, endpoint 3314277668 + 10460353203 z. -/
def route1357 : Chain :=
  ⟨⟨3061857106, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3061857106 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 2658047 (mod 8388608): B = 3062070226 (mod 9663676416), clock 30, endpoint 122759570 + 387420489 z. -/
def route1358 : Chain :=
  ⟨⟨3062070226, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3062070226 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 2658356 (mod 8388608): B = 3062426194 (mod 9663676416), clock 30, endpoint 368321519 + 1162261467 z. -/
def route1359 : Chain :=
  ⟨⟨3062426194, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3062426194 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 2658470 (mod 8388608): B = 3062557522 (mod 9663676416), clock 30, endpoint 368337314 + 1162261467 z. -/
def route1360 : Chain :=
  ⟨⟨3062557522, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3062557522 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 2658686 (mod 8388608): B = 3062806354 (mod 9663676416), clock 30, endpoint 122789081 + 387420489 z. -/
def route1361 : Chain :=
  ⟨⟨3062806354, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3062806354 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 2658770 (mod 8388608): B = 3062903122 (mod 9663676416), clock 30, endpoint 122792960 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨3062903122, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3062903122 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 2658911 (mod 8388608): B = 3063065554 (mod 9663676416), clock 30, endpoint 368398415 + 1162261467 z. -/
def route1363 : Chain :=
  ⟨⟨3063065554, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3063065554 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 2659026 (mod 8388608): B = 3063198034 (mod 9663676416), clock 30, endpoint 3315729131 + 10460353203 z. -/
def route1364 : Chain :=
  ⟨⟨3063198034, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3063198034 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 2659177 (mod 8388608): B = 3063371986 (mod 9663676416), clock 30, endpoint 368435270 + 1162261467 z. -/
def route1365 : Chain :=
  ⟨⟨3063371986, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3063371986 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 2659378 (mod 8388608): B = 3063603538 (mod 9663676416), clock 30, endpoint 122821040 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨3063603538, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3063603538 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 2659973 (mod 8388608): B = 3064288978 (mod 9663676416), clock 30, endpoint 40949507 + 129140163 z. -/
def route1367 : Chain :=
  ⟨⟨3064288978, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3064288978 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 2660087 (mod 8388608): B = 3064420306 (mod 9663676416), clock 30, endpoint 40951262 + 129140163 z. -/
def route1368 : Chain :=
  ⟨⟨3064420306, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3064420306 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 2660148 (mod 8388608): B = 3064490578 (mod 9663676416), clock 30, endpoint 13650734 + 43046721 z. -/
def route1369 : Chain :=
  ⟨⟨3064490578, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3064490578 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 2660294 (mod 8388608): B = 3064658770 (mod 9663676416), clock 30, endpoint 368590034 + 1162261467 z. -/
def route1370 : Chain :=
  ⟨⟨3064658770, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3064658770 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 2661008 (mod 8388608): B = 3065481298 (mod 9663676416), clock 30, endpoint 368688959 + 1162261467 z. -/
def route1371 : Chain :=
  ⟨⟨3065481298, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3065481298 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 2661455 (mod 8388608): B = 3065996242 (mod 9663676416), clock 30, endpoint 40972322 + 129140163 z. -/
def route1372 : Chain :=
  ⟨⟨3065996242, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3065996242 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 2661624 (mod 8388608): B = 3066190930 (mod 9663676416), clock 30, endpoint 368774309 + 1162261467 z. -/
def route1373 : Chain :=
  ⟨⟨3066190930, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3066190930 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 2661822 (mod 8388608): B = 3066419026 (mod 9663676416), clock 30, endpoint 368801741 + 1162261467 z. -/
def route1374 : Chain :=
  ⟨⟨3066419026, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3066419026 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 2662106 (mod 8388608): B = 3066746194 (mod 9663676416), clock 30, endpoint 3319569803 + 10460353203 z. -/
def route1375 : Chain :=
  ⟨⟨3066746194, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3066746194 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 2662342 (mod 8388608): B = 3067018066 (mod 9663676416), clock 30, endpoint 122957930 + 387420489 z. -/
def route1376 : Chain :=
  ⟨⟨3067018066, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3067018066 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 2662631 (mod 8388608): B = 3067350994 (mod 9663676416), clock 30, endpoint 122971277 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨3067350994, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3067350994 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 2663602 (mod 8388608): B = 3068469586 (mod 9663676416), clock 30, endpoint 1107145091 + 3486784401 z. -/
def route1378 : Chain :=
  ⟨⟨3068469586, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3068469586 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 2663830 (mod 8388608): B = 3068732242 (mod 9663676416), clock 30, endpoint 1107239861 + 3486784401 z. -/
def route1379 : Chain :=
  ⟨⟨3068732242, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3068732242 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 2664089 (mod 8388608): B = 3069030610 (mod 9663676416), clock 30, endpoint 123038615 + 387420489 z. -/
def route1380 : Chain :=
  ⟨⟨3069030610, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3069030610 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 2664131 (mod 8388608): B = 3069078994 (mod 9663676416), clock 30, endpoint 13671173 + 43046721 z. -/
def route1381 : Chain :=
  ⟨⟨3069078994, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3069078994 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 2664531 (mod 8388608): B = 3069539794 (mod 9663676416), clock 30, endpoint 1107531245 + 3486784401 z. -/
def route1382 : Chain :=
  ⟨⟨3069539794, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3069539794 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 2665133 (mod 8388608): B = 3070233298 (mod 9663676416), clock 30, endpoint 4558772 + 14348907 z. -/
def route1383 : Chain :=
  ⟨⟨3070233298, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3070233298 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 2665278 (mod 8388608): B = 3070400338 (mod 9663676416), clock 30, endpoint 13677059 + 43046721 z. -/
def route1384 : Chain :=
  ⟨⟨3070400338, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3070400338 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 2665575 (mod 8388608): B = 3070742482 (mod 9663676416), clock 30, endpoint 4559528 + 14348907 z. -/
def route1385 : Chain :=
  ⟨⟨3070742482, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3070742482 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 2665809 (mod 8388608): B = 3071012050 (mod 9663676416), clock 30, endpoint 369354149 + 1162261467 z. -/
def route1386 : Chain :=
  ⟨⟨3071012050, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071012050 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 2665855 (mod 8388608): B = 3071065042 (mod 9663676416), clock 30, endpoint 13680020 + 43046721 z. -/
def route1387 : Chain :=
  ⟨⟨3071065042, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071065042 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 2666089 (mod 8388608): B = 3071334610 (mod 9663676416), clock 30, endpoint 123130982 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨3071334610, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071334610 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 2666297 (mod 8388608): B = 3071574226 (mod 9663676416), clock 30, endpoint 13682288 + 43046721 z. -/
def route1389 : Chain :=
  ⟨⟨3071574226, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071574226 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 2666350 (mod 8388608): B = 3071635282 (mod 9663676416), clock 30, endpoint 41047679 + 129140163 z. -/
def route1390 : Chain :=
  ⟨⟨3071635282, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071635282 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 2666390 (mod 8388608): B = 3071681362 (mod 9663676416), clock 30, endpoint 369434648 + 1162261467 z. -/
def route1391 : Chain :=
  ⟨⟨3071681362, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071681362 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 2666542 (mod 8388608): B = 3071856466 (mod 9663676416), clock 30, endpoint 369455708 + 1162261467 z. -/
def route1392 : Chain :=
  ⟨⟨3071856466, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071856466 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 2666775 (mod 8388608): B = 3072124882 (mod 9663676416), clock 30, endpoint 41054222 + 129140163 z. -/
def route1393 : Chain :=
  ⟨⟨3072124882, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3072124882 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 2666846 (mod 8388608): B = 3072206674 (mod 9663676416), clock 30, endpoint 369497828 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨3072206674, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3072206674 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 2667150 (mod 8388608): B = 3072556882 (mod 9663676416), clock 30, endpoint 369539948 + 1162261467 z. -/
def route1395 : Chain :=
  ⟨⟨3072556882, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3072556882 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 2667161 (mod 8388608): B = 3072569554 (mod 9663676416), clock 30, endpoint 123180491 + 387420489 z. -/
def route1396 : Chain :=
  ⟨⟨3072569554, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3072569554 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 2667264 (mod 8388608): B = 3072688210 (mod 9663676416), clock 30, endpoint 369555743 + 1162261467 z. -/
def route1397 : Chain :=
  ⟨⟨3072688210, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3072688210 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 2667306 (mod 8388608): B = 3072736594 (mod 9663676416), clock 30, endpoint 1108684685 + 3486784401 z. -/
def route1398 : Chain :=
  ⟨⟨3072736594, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3072736594 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 2667531 (mod 8388608): B = 3072995794 (mod 9663676416), clock 30, endpoint 123197579 + 387420489 z. -/
def route1399 : Chain :=
  ⟨⟨3072995794, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3072995794 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 2668096 (mod 8388608): B = 3073646674 (mod 9663676416), clock 30, endpoint 123223673 + 387420489 z. -/
def route1400 : Chain :=
  ⟨⟨3073646674, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3073646674 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 2668318 (mod 8388608): B = 3073902418 (mod 9663676416), clock 30, endpoint 369701777 + 1162261467 z. -/
def route1401 : Chain :=
  ⟨⟨3073902418, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3073902418 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 2668719 (mod 8388608): B = 3074364370 (mod 9663676416), clock 30, endpoint 123252446 + 387420489 z. -/
def route1402 : Chain :=
  ⟨⟨3074364370, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3074364370 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 2668888 (mod 8388608): B = 3074559058 (mod 9663676416), clock 30, endpoint 369780752 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨3074559058, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3074559058 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 2669051 (mod 8388608): B = 3074746834 (mod 9663676416), clock 30, endpoint 123267779 + 387420489 z. -/
def route1404 : Chain :=
  ⟨⟨3074746834, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3074746834 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 2669303 (mod 8388608): B = 3075037138 (mod 9663676416), clock 30, endpoint 13697714 + 43046721 z. -/
def route1405 : Chain :=
  ⟨⟨3075037138, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3075037138 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 2669717 (mod 8388608): B = 3075514066 (mod 9663676416), clock 30, endpoint 13699838 + 43046721 z. -/
def route1406 : Chain :=
  ⟨⟨3075514066, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3075514066 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 2670431 (mod 8388608): B = 3076336594 (mod 9663676416), clock 30, endpoint 369994538 + 1162261467 z. -/
def route1407 : Chain :=
  ⟨⟨3076336594, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3076336594 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 2670447 (mod 8388608): B = 3076355026 (mod 9663676416), clock 30, endpoint 41110751 + 129140163 z. -/
def route1408 : Chain :=
  ⟨⟨3076355026, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3076355026 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 2671167 (mod 8388608): B = 3077184466 (mod 9663676416), clock 30, endpoint 1110289538 + 3486784401 z. -/
def route1409 : Chain :=
  ⟨⟨3077184466, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3077184466 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 2671359 (mod 8388608): B = 3077405650 (mod 9663676416), clock 30, endpoint 41124791 + 129140163 z. -/
def route1410 : Chain :=
  ⟨⟨3077405650, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3077405650 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 2671619 (mod 8388608): B = 3077705170 (mod 9663676416), clock 30, endpoint 370159139 + 1162261467 z. -/
def route1411 : Chain :=
  ⟨⟨3077705170, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3077705170 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 2671865 (mod 8388608): B = 3077988562 (mod 9663676416), clock 30, endpoint 123397742 + 387420489 z. -/
def route1412 : Chain :=
  ⟨⟨3077988562, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3077988562 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 2671891 (mod 8388608): B = 3078018514 (mod 9663676416), clock 30, endpoint 41132981 + 129140163 z. -/
def route1413 : Chain :=
  ⟨⟨3078018514, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078018514 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 2671898 (mod 8388608): B = 3078026578 (mod 9663676416), clock 30, endpoint 370197794 + 1162261467 z. -/
def route1414 : Chain :=
  ⟨⟨3078026578, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078026578 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 2672031 (mod 8388608): B = 3078179794 (mod 9663676416), clock 30, endpoint 1110648665 + 3486784401 z. -/
def route1415 : Chain :=
  ⟨⟨3078179794, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078179794 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 2672043 (mod 8388608): B = 3078193618 (mod 9663676416), clock 30, endpoint 41135321 + 129140163 z. -/
def route1416 : Chain :=
  ⟨⟨3078193618, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078193618 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 2672111 (mod 8388608): B = 3078271954 (mod 9663676416), clock 30, endpoint 13712123 + 43046721 z. -/
def route1417 : Chain :=
  ⟨⟨3078271954, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078271954 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 2672385 (mod 8388608): B = 3078587602 (mod 9663676416), clock 30, endpoint 41140586 + 129140163 z. -/
def route1418 : Chain :=
  ⟨⟨3078587602, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078587602 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 2672563 (mod 8388608): B = 3078792658 (mod 9663676416), clock 30, endpoint 1110869795 + 3486784401 z. -/
def route1419 : Chain :=
  ⟨⟨3078792658, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078792658 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 2672694 (mod 8388608): B = 3078943570 (mod 9663676416), clock 30, endpoint 123436028 + 387420489 z. -/
def route1420 : Chain :=
  ⟨⟨3078943570, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078943570 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 2672902 (mod 8388608): B = 3079183186 (mod 9663676416), clock 30, endpoint 13716182 + 43046721 z. -/
def route1421 : Chain :=
  ⟨⟨3079183186, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3079183186 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 2673390 (mod 8388608): B = 3079745362 (mod 9663676416), clock 30, endpoint 370404515 + 1162261467 z. -/
def route1422 : Chain :=
  ⟨⟨3079745362, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3079745362 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 2673606 (mod 8388608): B = 3079994194 (mod 9663676416), clock 30, endpoint 123478148 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨3079994194, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3079994194 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 2673614 (mod 8388608): B = 3080003410 (mod 9663676416), clock 30, endpoint 123478517 + 387420489 z. -/
def route1424 : Chain :=
  ⟨⟨3080003410, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3080003410 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 2673637 (mod 8388608): B = 3080029906 (mod 9663676416), clock 30, endpoint 1111316213 + 3486784401 z. -/
def route1425 : Chain :=
  ⟨⟨3080029906, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3080029906 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 2673896 (mod 8388608): B = 3080328274 (mod 9663676416), clock 30, endpoint 370474622 + 1162261467 z. -/
def route1426 : Chain :=
  ⟨⟨3080328274, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3080328274 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 2674178 (mod 8388608): B = 3080653138 (mod 9663676416), clock 30, endpoint 41168189 + 129140163 z. -/
def route1427 : Chain :=
  ⟨⟨3080653138, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3080653138 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 2674264 (mod 8388608): B = 3080752210 (mod 9663676416), clock 30, endpoint 370525610 + 1162261467 z. -/
def route1428 : Chain :=
  ⟨⟨3080752210, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3080752210 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 2674830 (mod 8388608): B = 3081404242 (mod 9663676416), clock 30, endpoint 123534677 + 387420489 z. -/
def route1429 : Chain :=
  ⟨⟨3081404242, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3081404242 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 2675618 (mod 8388608): B = 3082312018 (mod 9663676416), clock 30, endpoint 123571070 + 387420489 z. -/
def route1430 : Chain :=
  ⟨⟨3082312018, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3082312018 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 2676710 (mod 8388608): B = 3083570002 (mod 9663676416), clock 30, endpoint 41207168 + 129140163 z. -/
def route1431 : Chain :=
  ⟨⟨3083570002, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3083570002 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 2676824 (mod 8388608): B = 3083701330 (mod 9663676416), clock 30, endpoint 41208923 + 129140163 z. -/
def route1432 : Chain :=
  ⟨⟨3083701330, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3083701330 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 2677095 (mod 8388608): B = 3084013522 (mod 9663676416), clock 30, endpoint 123639284 + 387420489 z. -/
def route1433 : Chain :=
  ⟨⟨3084013522, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3084013522 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 2677736 (mod 8388608): B = 3084751954 (mod 9663676416), clock 30, endpoint 41222963 + 129140163 z. -/
def route1434 : Chain :=
  ⟨⟨3084751954, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3084751954 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 2677834 (mod 8388608): B = 3084864850 (mod 9663676416), clock 30, endpoint 371020241 + 1162261467 z. -/
def route1435 : Chain :=
  ⟨⟨3084864850, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3084864850 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 2678024 (mod 8388608): B = 3085083730 (mod 9663676416), clock 30, endpoint 371046566 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨3085083730, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3085083730 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 2678085 (mod 8388608): B = 3085154002 (mod 9663676416), clock 30, endpoint 41228336 + 129140163 z. -/
def route1437 : Chain :=
  ⟨⟨3085154002, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3085154002 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 2678486 (mod 8388608): B = 3085615954 (mod 9663676416), clock 30, endpoint 123703526 + 387420489 z. -/
def route1438 : Chain :=
  ⟨⟨3085615954, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3085615954 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 2679178 (mod 8388608): B = 3086413138 (mod 9663676416), clock 30, endpoint 1113619367 + 3486784401 z. -/
def route1439 : Chain :=
  ⟨⟨3086413138, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3086413138 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 2679230 (mod 8388608): B = 3086473042 (mod 9663676416), clock 30, endpoint 123737888 + 387420489 z. -/
def route1440 : Chain :=
  ⟨⟨3086473042, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3086473042 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 2679536 (mod 8388608): B = 3086825554 (mod 9663676416), clock 30, endpoint 41250674 + 129140163 z. -/
def route1441 : Chain :=
  ⟨⟨3086825554, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3086825554 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 2679662 (mod 8388608): B = 3086970706 (mod 9663676416), clock 30, endpoint 1113820544 + 3486784401 z. -/
def route1442 : Chain :=
  ⟨⟨3086970706, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3086970706 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 2679700 (mod 8388608): B = 3087014482 (mod 9663676416), clock 30, endpoint 1113836339 + 3486784401 z. -/
def route1443 : Chain :=
  ⟨⟨3087014482, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3087014482 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 2680553 (mod 8388608): B = 3087997138 (mod 9663676416), clock 30, endpoint 123798989 + 387420489 z. -/
def route1444 : Chain :=
  ⟨⟨3087997138, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3087997138 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 2680586 (mod 8388608): B = 3088035154 (mod 9663676416), clock 30, endpoint 41266838 + 129140163 z. -/
def route1445 : Chain :=
  ⟨⟨3088035154, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3088035154 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 2680708 (mod 8388608): B = 3088175698 (mod 9663676416), clock 30, endpoint 1114255322 + 3486784401 z. -/
def route1446 : Chain :=
  ⟨⟨3088175698, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3088175698 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 2681362 (mod 8388608): B = 3088929106 (mod 9663676416), clock 30, endpoint 1114527161 + 3486784401 z. -/
def route1447 : Chain :=
  ⟨⟨3088929106, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3088929106 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 2681382 (mod 8388608): B = 3088952146 (mod 9663676416), clock 30, endpoint 1114535477 + 3486784401 z. -/
def route1448 : Chain :=
  ⟨⟨3088952146, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3088952146 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 2681688 (mod 8388608): B = 3089304658 (mod 9663676416), clock 30, endpoint 41283803 + 129140163 z. -/
def route1449 : Chain :=
  ⟨⟨3089304658, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3089304658 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 2681787 (mod 8388608): B = 3089418706 (mod 9663676416), clock 30, endpoint 13761776 + 43046721 z. -/
def route1450 : Chain :=
  ⟨⟨3089418706, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3089418706 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 2682151 (mod 8388608): B = 3089838034 (mod 9663676416), clock 30, endpoint 371618372 + 1162261467 z. -/
def route1451 : Chain :=
  ⟨⟨3089838034, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3089838034 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 2682263 (mod 8388608): B = 3089967058 (mod 9663676416), clock 30, endpoint 123877964 + 387420489 z. -/
def route1452 : Chain :=
  ⟨⟨3089967058, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3089967058 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 2682602 (mod 8388608): B = 3090357586 (mod 9663676416), clock 30, endpoint 371680859 + 1162261467 z. -/
def route1453 : Chain :=
  ⟨⟨3090357586, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3090357586 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 2682643 (mod 8388608): B = 3090404818 (mod 9663676416), clock 30, endpoint 123895514 + 387420489 z. -/
def route1454 : Chain :=
  ⟨⟨3090404818, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3090404818 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 2682754 (mod 8388608): B = 3090532690 (mod 9663676416), clock 30, endpoint 371701919 + 1162261467 z. -/
def route1455 : Chain :=
  ⟨⟨3090532690, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3090532690 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 2682907 (mod 8388608): B = 3090708946 (mod 9663676416), clock 30, endpoint 123907706 + 387420489 z. -/
def route1456 : Chain :=
  ⟨⟨3090708946, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3090708946 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 2683031 (mod 8388608): B = 3090851794 (mod 9663676416), clock 30, endpoint 123913433 + 387420489 z. -/
def route1457 : Chain :=
  ⟨⟨3090851794, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3090851794 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 2683187 (mod 8388608): B = 3091031506 (mod 9663676416), clock 30, endpoint 1115285735 + 3486784401 z. -/
def route1458 : Chain :=
  ⟨⟨3091031506, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3091031506 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 2683225 (mod 8388608): B = 3091075282 (mod 9663676416), clock 30, endpoint 371767178 + 1162261467 z. -/
def route1459 : Chain :=
  ⟨⟨3091075282, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3091075282 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 2683301 (mod 8388608): B = 3091162834 (mod 9663676416), clock 30, endpoint 371777708 + 1162261467 z. -/
def route1460 : Chain :=
  ⟨⟨3091162834, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3091162834 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 2683480 (mod 8388608): B = 3091369042 (mod 9663676416), clock 30, endpoint 1115407523 + 3486784401 z. -/
def route1461 : Chain :=
  ⟨⟨3091369042, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3091369042 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 2683487 (mod 8388608): B = 3091377106 (mod 9663676416), clock 30, endpoint 123934493 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨3091377106, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3091377106 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 2683519 (mod 8388608): B = 3091413970 (mod 9663676416), clock 30, endpoint 41311991 + 129140163 z. -/
def route1463 : Chain :=
  ⟨⟨3091413970, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3091413970 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 2683943 (mod 8388608): B = 3091902418 (mod 9663676416), clock 30, endpoint 123955553 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨3091902418, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3091902418 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 2684319 (mod 8388608): B = 3092335570 (mod 9663676416), clock 30, endpoint 371918753 + 1162261467 z. -/
def route1465 : Chain :=
  ⟨⟨3092335570, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3092335570 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 2684551 (mod 8388608): B = 3092602834 (mod 9663676416), clock 30, endpoint 123983633 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨3092602834, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3092602834 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 2684649 (mod 8388608): B = 3092715730 (mod 9663676416), clock 30, endpoint 371964476 + 1162261467 z. -/
def route1467 : Chain :=
  ⟨⟨3092715730, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3092715730 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 2685359 (mod 8388608): B = 3093533650 (mod 9663676416), clock 30, endpoint 1116188543 + 3486784401 z. -/
def route1468 : Chain :=
  ⟨⟨3093533650, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3093533650 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 2685361 (mod 8388608): B = 3093535954 (mod 9663676416), clock 30, endpoint 372063125 + 1162261467 z. -/
def route1469 : Chain :=
  ⟨⟨3093535954, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3093535954 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 2685399 (mod 8388608): B = 3093579730 (mod 9663676416), clock 30, endpoint 372068390 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨3093579730, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3093579730 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 2685832 (mod 8388608): B = 3094078546 (mod 9663676416), clock 30, endpoint 1116385148 + 3486784401 z. -/
def route1471 : Chain :=
  ⟨⟨3094078546, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3094078546 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 2685937 (mod 8388608): B = 3094199506 (mod 9663676416), clock 30, endpoint 41349215 + 129140163 z. -/
def route1472 : Chain :=
  ⟨⟨3094199506, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3094199506 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 2686279 (mod 8388608): B = 3094593490 (mod 9663676416), clock 30, endpoint 41354480 + 129140163 z. -/
def route1473 : Chain :=
  ⟨⟨3094593490, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3094593490 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 2686833 (mod 8388608): B = 3095231698 (mod 9663676416), clock 30, endpoint 372267074 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨3095231698, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3095231698 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 2687971 (mod 8388608): B = 3096542674 (mod 9663676416), clock 30, endpoint 13793510 + 43046721 z. -/
def route1475 : Chain :=
  ⟨⟨3096542674, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3096542674 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 2688526 (mod 8388608): B = 3097182034 (mod 9663676416), clock 30, endpoint 124167215 + 387420489 z. -/
def route1476 : Chain :=
  ⟨⟨3097182034, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3097182034 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 2688685 (mod 8388608): B = 3097365202 (mod 9663676416), clock 30, endpoint 124174559 + 387420489 z. -/
def route1477 : Chain :=
  ⟨⟨3097365202, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3097365202 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 2688946 (mod 8388608): B = 3097665874 (mod 9663676416), clock 30, endpoint 372559835 + 1162261467 z. -/
def route1478 : Chain :=
  ⟨⟨3097665874, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3097665874 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 2688982 (mod 8388608): B = 3097707346 (mod 9663676416), clock 30, endpoint 124188275 + 387420489 z. -/
def route1479 : Chain :=
  ⟨⟨3097707346, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3097707346 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 2689070 (mod 8388608): B = 3097808722 (mod 9663676416), clock 30, endpoint 372577016 + 1162261467 z. -/
def route1480 : Chain :=
  ⟨⟨3097808722, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3097808722 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 2689446 (mod 8388608): B = 3098241874 (mod 9663676416), clock 30, endpoint 124209704 + 387420489 z. -/
def route1481 : Chain :=
  ⟨⟨3098241874, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3098241874 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 2689803 (mod 8388608): B = 3098653138 (mod 9663676416), clock 30, endpoint 124226192 + 387420489 z. -/
def route1482 : Chain :=
  ⟨⟨3098653138, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3098653138 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 2689894 (mod 8388608): B = 3098757970 (mod 9663676416), clock 30, endpoint 124230395 + 387420489 z. -/
def route1483 : Chain :=
  ⟨⟨3098757970, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3098757970 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 2690611 (mod 8388608): B = 3099583954 (mod 9663676416), clock 30, endpoint 41421170 + 129140163 z. -/
def route1484 : Chain :=
  ⟨⟨3099583954, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3099583954 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 2690712 (mod 8388608): B = 3099700306 (mod 9663676416), clock 30, endpoint 3355240664 + 10460353203 z. -/
def route1485 : Chain :=
  ⟨⟨3099700306, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3099700306 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 2690725 (mod 8388608): B = 3099715282 (mod 9663676416), clock 30, endpoint 41422925 + 129140163 z. -/
def route1486 : Chain :=
  ⟨⟨3099715282, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3099715282 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 2690920 (mod 8388608): B = 3099939922 (mod 9663676416), clock 30, endpoint 124277780 + 387420489 z. -/
def route1487 : Chain :=
  ⟨⟨3099939922, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3099939922 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 2690932 (mod 8388608): B = 3099953746 (mod 9663676416), clock 30, endpoint 372835001 + 1162261467 z. -/
def route1488 : Chain :=
  ⟨⟨3099953746, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3099953746 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 2691368 (mod 8388608): B = 3100456018 (mod 9663676416), clock 30, endpoint 372895409 + 1162261467 z. -/
def route1489 : Chain :=
  ⟨⟨3100456018, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3100456018 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 2691384 (mod 8388608): B = 3100474450 (mod 9663676416), clock 30, endpoint 124299209 + 387420489 z. -/
def route1490 : Chain :=
  ⟨⟨3100474450, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3100474450 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 2691502 (mod 8388608): B = 3100610386 (mod 9663676416), clock 30, endpoint 372913976 + 1162261467 z. -/
def route1491 : Chain :=
  ⟨⟨3100610386, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3100610386 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 2691726 (mod 8388608): B = 3100868434 (mod 9663676416), clock 30, endpoint 124315004 + 387420489 z. -/
def route1492 : Chain :=
  ⟨⟨3100868434, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3100868434 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 2692148 (mod 8388608): B = 3101354578 (mod 9663676416), clock 30, endpoint 373003481 + 1162261467 z. -/
def route1493 : Chain :=
  ⟨⟨3101354578, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3101354578 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 2692178 (mod 8388608): B = 3101389138 (mod 9663676416), clock 30, endpoint 373007636 + 1162261467 z. -/
def route1494 : Chain :=
  ⟨⟨3101389138, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3101389138 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 2692291 (mod 8388608): B = 3101519314 (mod 9663676416), clock 30, endpoint 41447033 + 129140163 z. -/
def route1495 : Chain :=
  ⟨⟨3101519314, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3101519314 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 2692503 (mod 8388608): B = 3101763538 (mod 9663676416), clock 30, endpoint 373052666 + 1162261467 z. -/
def route1496 : Chain :=
  ⟨⟨3101763538, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3101763538 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 2692656 (mod 8388608): B = 3101939794 (mod 9663676416), clock 30, endpoint 41452652 + 129140163 z. -/
def route1497 : Chain :=
  ⟨⟨3101939794, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3101939794 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 2692802 (mod 8388608): B = 3102107986 (mod 9663676416), clock 30, endpoint 373094093 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨3102107986, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3102107986 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 2692927 (mod 8388608): B = 3102251986 (mod 9663676416), clock 30, endpoint 124370471 + 387420489 z. -/
def route1499 : Chain :=
  ⟨⟨3102251986, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3102251986 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 2692946 (mod 8388608): B = 3102273874 (mod 9663676416), clock 30, endpoint 373114046 + 1162261467 z. -/
def route1500 : Chain :=
  ⟨⟨3102273874, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3102273874 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 2693174 (mod 8388608): B = 3102536530 (mod 9663676416), clock 30, endpoint 373145636 + 1162261467 z. -/
def route1501 : Chain :=
  ⟨⟨3102536530, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3102536530 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 2693818 (mod 8388608): B = 3103278418 (mod 9663676416), clock 30, endpoint 373234862 + 1162261467 z. -/
def route1502 : Chain :=
  ⟨⟨3103278418, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103278418 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 2694100 (mod 8388608): B = 3103603282 (mod 9663676416), clock 30, endpoint 41474882 + 129140163 z. -/
def route1503 : Chain :=
  ⟨⟨3103603282, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103603282 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 2694122 (mod 8388608): B = 3103628626 (mod 9663676416), clock 30, endpoint 373276982 + 1162261467 z. -/
def route1504 : Chain :=
  ⟨⟨3103628626, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103628626 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 2694143 (mod 8388608): B = 3103652818 (mod 9663676416), clock 30, endpoint 1119839681 + 3486784401 z. -/
def route1505 : Chain :=
  ⟨⟨3103652818, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103652818 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 2694144 (mod 8388608): B = 3103653970 (mod 9663676416), clock 30, endpoint 373280030 + 1162261467 z. -/
def route1506 : Chain :=
  ⟨⟨3103653970, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103653970 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 2694274 (mod 8388608): B = 3103803730 (mod 9663676416), clock 30, endpoint 373298042 + 1162261467 z. -/
def route1507 : Chain :=
  ⟨⟨3103803730, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103803730 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 2694285 (mod 8388608): B = 3103816402 (mod 9663676416), clock 30, endpoint 124433192 + 387420489 z. -/
def route1508 : Chain :=
  ⟨⟨3103816402, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103816402 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 2694342 (mod 8388608): B = 3103882066 (mod 9663676416), clock 30, endpoint 41478608 + 129140163 z. -/
def route1509 : Chain :=
  ⟨⟨3103882066, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103882066 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 2694350 (mod 8388608): B = 3103891282 (mod 9663676416), clock 30, endpoint 373308572 + 1162261467 z. -/
def route1510 : Chain :=
  ⟨⟨3103891282, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103891282 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 2695124 (mod 8388608): B = 3104782930 (mod 9663676416), clock 30, endpoint 1120247435 + 3486784401 z. -/
def route1511 : Chain :=
  ⟨⟨3104782930, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3104782930 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 2695567 (mod 8388608): B = 3105293266 (mod 9663676416), clock 30, endpoint 13832489 + 43046721 z. -/
def route1512 : Chain :=
  ⟨⟨3105293266, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3105293266 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 2695575 (mod 8388608): B = 3105302482 (mod 9663676416), clock 30, endpoint 1120434896 + 3486784401 z. -/
def route1513 : Chain :=
  ⟨⟨3105302482, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3105302482 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 2695909 (mod 8388608): B = 3105687250 (mod 9663676416), clock 30, endpoint 13834244 + 43046721 z. -/
def route1514 : Chain :=
  ⟨⟨3105687250, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3105687250 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 2696450 (mod 8388608): B = 3106310482 (mod 9663676416), clock 30, endpoint 1120798595 + 3486784401 z. -/
def route1515 : Chain :=
  ⟨⟨3106310482, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3106310482 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 2696646 (mod 8388608): B = 3106536274 (mod 9663676416), clock 30, endpoint 41514077 + 129140163 z. -/
def route1516 : Chain :=
  ⟨⟨3106536274, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3106536274 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 2696658 (mod 8388608): B = 3106550098 (mod 9663676416), clock 30, endpoint 124542785 + 387420489 z. -/
def route1517 : Chain :=
  ⟨⟨3106550098, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3106550098 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 2697223 (mod 8388608): B = 3107200978 (mod 9663676416), clock 30, endpoint 373706633 + 1162261467 z. -/
def route1518 : Chain :=
  ⟨⟨3107200978, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3107200978 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 2697587 (mod 8388608): B = 3107620306 (mod 9663676416), clock 30, endpoint 373757066 + 1162261467 z. -/
def route1519 : Chain :=
  ⟨⟨3107620306, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3107620306 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 2697651 (mod 8388608): B = 3107694034 (mod 9663676416), clock 30, endpoint 373765934 + 1162261467 z. -/
def route1520 : Chain :=
  ⟨⟨3107694034, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3107694034 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 2698128 (mod 8388608): B = 3108243538 (mod 9663676416), clock 30, endpoint 41536892 + 129140163 z. -/
def route1521 : Chain :=
  ⟨⟨3108243538, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108243538 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 2698242 (mod 8388608): B = 3108374866 (mod 9663676416), clock 30, endpoint 1121543453 + 3486784401 z. -/
def route1522 : Chain :=
  ⟨⟨3108374866, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108374866 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 2698247 (mod 8388608): B = 3108380626 (mod 9663676416), clock 30, endpoint 124616171 + 387420489 z. -/
def route1523 : Chain :=
  ⟨⟨3108380626, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108380626 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 2698407 (mod 8388608): B = 3108564946 (mod 9663676416), clock 30, endpoint 124623560 + 387420489 z. -/
def route1524 : Chain :=
  ⟨⟨3108564946, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108564946 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 2698434 (mod 8388608): B = 3108596050 (mod 9663676416), clock 30, endpoint 373874420 + 1162261467 z. -/
def route1525 : Chain :=
  ⟨⟨3108596050, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108596050 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 2698437 (mod 8388608): B = 3108599506 (mod 9663676416), clock 30, endpoint 124624946 + 387420489 z. -/
def route1526 : Chain :=
  ⟨⟨3108599506, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108599506 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 2698563 (mod 8388608): B = 3108744658 (mod 9663676416), clock 30, endpoint 373892294 + 1162261467 z. -/
def route1527 : Chain :=
  ⟨⟨3108744658, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108744658 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 2698567 (mod 8388608): B = 3108749266 (mod 9663676416), clock 30, endpoint 1121678543 + 3486784401 z. -/
def route1528 : Chain :=
  ⟨⟨3108749266, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108749266 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 2698575 (mod 8388608): B = 3108758482 (mod 9663676416), clock 30, endpoint 373893956 + 1162261467 z. -/
def route1529 : Chain :=
  ⟨⟨3108758482, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108758482 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 2698586 (mod 8388608): B = 3108771154 (mod 9663676416), clock 30, endpoint 373895480 + 1162261467 z. -/
def route1530 : Chain :=
  ⟨⟨3108771154, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108771154 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 2698645 (mod 8388608): B = 3108839122 (mod 9663676416), clock 30, endpoint 13848284 + 43046721 z. -/
def route1531 : Chain :=
  ⟨⟨3108839122, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108839122 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 2699152 (mod 8388608): B = 3109423186 (mod 9663676416), clock 30, endpoint 1121921705 + 3486784401 z. -/
def route1532 : Chain :=
  ⟨⟨3109423186, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3109423186 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 2699319 (mod 8388608): B = 3109615570 (mod 9663676416), clock 30, endpoint 124665680 + 387420489 z. -/
def route1533 : Chain :=
  ⟨⟨3109615570, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3109615570 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 2699475 (mod 8388608): B = 3109795282 (mod 9663676416), clock 30, endpoint 374018654 + 1162261467 z. -/
def route1534 : Chain :=
  ⟨⟨3109795282, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3109795282 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 2699585 (mod 8388608): B = 3109922002 (mod 9663676416), clock 30, endpoint 124677965 + 387420489 z. -/
def route1535 : Chain :=
  ⟨⟨3109922002, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3109922002 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 2699668 (mod 8388608): B = 3110017618 (mod 9663676416), clock 30, endpoint 3366408539 + 10460353203 z. -/
def route1536 : Chain :=
  ⟨⟨3110017618, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110017618 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 2699693 (mod 8388608): B = 3110046418 (mod 9663676416), clock 30, endpoint 41560985 + 129140163 z. -/
def route1537 : Chain :=
  ⟨⟨3110046418, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110046418 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 2699806 (mod 8388608): B = 3110176594 (mod 9663676416), clock 30, endpoint 1122193541 + 3486784401 z. -/
def route1538 : Chain :=
  ⟨⟨3110176594, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110176594 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 2699988 (mod 8388608): B = 3110386258 (mod 9663676416), clock 30, endpoint 124696577 + 387420489 z. -/
def route1539 : Chain :=
  ⟨⟨3110386258, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110386258 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 2700216 (mod 8388608): B = 3110648914 (mod 9663676416), clock 30, endpoint 124707107 + 387420489 z. -/
def route1540 : Chain :=
  ⟨⟨3110648914, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110648914 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 2700501 (mod 8388608): B = 3110977234 (mod 9663676416), clock 30, endpoint 374160809 + 1162261467 z. -/
def route1541 : Chain :=
  ⟨⟨3110977234, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110977234 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 2700721 (mod 8388608): B = 3111230674 (mod 9663676416), clock 30, endpoint 374191289 + 1162261467 z. -/
def route1542 : Chain :=
  ⟨⟨3111230674, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3111230674 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 2700903 (mod 8388608): B = 3111440338 (mod 9663676416), clock 30, endpoint 1122649517 + 3486784401 z. -/
def route1543 : Chain :=
  ⟨⟨3111440338, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3111440338 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 2700979 (mod 8388608): B = 3111527890 (mod 9663676416), clock 30, endpoint 1122681107 + 3486784401 z. -/
def route1544 : Chain :=
  ⟨⟨3111527890, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3111527890 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 2701160 (mod 8388608): B = 3111736402 (mod 9663676416), clock 30, endpoint 374252114 + 1162261467 z. -/
def route1545 : Chain :=
  ⟨⟨3111736402, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3111736402 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 2701375 (mod 8388608): B = 3111984082 (mod 9663676416), clock 30, endpoint 374281904 + 1162261467 z. -/
def route1546 : Chain :=
  ⟨⟨3111984082, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3111984082 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 2701503 (mod 8388608): B = 3112131538 (mod 9663676416), clock 30, endpoint 41588849 + 129140163 z. -/
def route1547 : Chain :=
  ⟨⟨3112131538, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3112131538 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 2702078 (mod 8388608): B = 3112793938 (mod 9663676416), clock 30, endpoint 124793102 + 387420489 z. -/
def route1548 : Chain :=
  ⟨⟨3112793938, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3112793938 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 2702287 (mod 8388608): B = 3113034706 (mod 9663676416), clock 30, endpoint 374408264 + 1162261467 z. -/
def route1549 : Chain :=
  ⟨⟨3113034706, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3113034706 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 2702681 (mod 8388608): B = 3113488594 (mod 9663676416), clock 30, endpoint 41606984 + 129140163 z. -/
def route1550 : Chain :=
  ⟨⟨3113488594, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3113488594 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 2702757 (mod 8388608): B = 3113576146 (mod 9663676416), clock 30, endpoint 41608154 + 129140163 z. -/
def route1551 : Chain :=
  ⟨⟨3113576146, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3113576146 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 2703250 (mod 8388608): B = 3114144082 (mod 9663676416), clock 30, endpoint 1123625063 + 3486784401 z. -/
def route1552 : Chain :=
  ⟨⟨3114144082, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3114144082 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 2703543 (mod 8388608): B = 3114481618 (mod 9663676416), clock 30, endpoint 1123746851 + 3486784401 z. -/
def route1553 : Chain :=
  ⟨⟨3114481618, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3114481618 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 2704175 (mod 8388608): B = 3115209682 (mod 9663676416), clock 30, endpoint 124889951 + 387420489 z. -/
def route1554 : Chain :=
  ⟨⟨3115209682, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3115209682 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 2704244 (mod 8388608): B = 3115289170 (mod 9663676416), clock 30, endpoint 124893137 + 387420489 z. -/
def route1555 : Chain :=
  ⟨⟨3115289170, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3115289170 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 2704847 (mod 8388608): B = 3115983826 (mod 9663676416), clock 30, endpoint 41640329 + 129140163 z. -/
def route1556 : Chain :=
  ⟨⟨3115983826, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3115983826 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 2705006 (mod 8388608): B = 3116166994 (mod 9663676416), clock 30, endpoint 374784986 + 1162261467 z. -/
def route1557 : Chain :=
  ⟨⟨3116166994, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3116166994 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 2705531 (mod 8388608): B = 3116771794 (mod 9663676416), clock 30, endpoint 41650859 + 129140163 z. -/
def route1558 : Chain :=
  ⟨⟨3116771794, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3116771794 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 2705543 (mod 8388608): B = 3116785618 (mod 9663676416), clock 30, endpoint 124953131 + 387420489 z. -/
def route1559 : Chain :=
  ⟨⟨3116785618, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3116785618 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 2705657 (mod 8388608): B = 3116916946 (mod 9663676416), clock 30, endpoint 124958396 + 387420489 z. -/
def route1560 : Chain :=
  ⟨⟨3116916946, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3116916946 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 2705674 (mod 8388608): B = 3116936530 (mod 9663676416), clock 30, endpoint 374877539 + 1162261467 z. -/
def route1561 : Chain :=
  ⟨⟨3116936530, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3116936530 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 2705738 (mod 8388608): B = 3117010258 (mod 9663676416), clock 30, endpoint 374886407 + 1162261467 z. -/
def route1562 : Chain :=
  ⟨⟨3117010258, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3117010258 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 2705814 (mod 8388608): B = 3117097810 (mod 9663676416), clock 30, endpoint 374896937 + 1162261467 z. -/
def route1563 : Chain :=
  ⟨⟨3117097810, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3117097810 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 2706152 (mod 8388608): B = 3117487186 (mod 9663676416), clock 30, endpoint 124981256 + 387420489 z. -/
def route1564 : Chain :=
  ⟨⟨3117487186, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3117487186 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 2706308 (mod 8388608): B = 3117666898 (mod 9663676416), clock 30, endpoint 374965382 + 1162261467 z. -/
def route1565 : Chain :=
  ⟨⟨3117666898, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3117666898 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 2706327 (mod 8388608): B = 3117688786 (mod 9663676416), clock 30, endpoint 1124904044 + 3486784401 z. -/
def route1566 : Chain :=
  ⟨⟨3117688786, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3117688786 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 2706673 (mod 8388608): B = 3118087378 (mod 9663676416), clock 30, endpoint 375015953 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨3118087378, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118087378 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 2706752 (mod 8388608): B = 3118178386 (mod 9663676416), clock 30, endpoint 125008967 + 387420489 z. -/
def route1568 : Chain :=
  ⟨⟨3118178386, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118178386 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 2706896 (mod 8388608): B = 3118344274 (mod 9663676416), clock 30, endpoint 375046850 + 1162261467 z. -/
def route1569 : Chain :=
  ⟨⟨3118344274, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118344274 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 2707051 (mod 8388608): B = 3118522834 (mod 9663676416), clock 30, endpoint 41674259 + 129140163 z. -/
def route1570 : Chain :=
  ⟨⟨3118522834, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118522834 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 2707064 (mod 8388608): B = 3118537810 (mod 9663676416), clock 30, endpoint 125023376 + 387420489 z. -/
def route1571 : Chain :=
  ⟨⟨3118537810, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118537810 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 2707195 (mod 8388608): B = 3118688722 (mod 9663676416), clock 30, endpoint 13892159 + 43046721 z. -/
def route1572 : Chain :=
  ⟨⟨3118688722, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118688722 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 2707200 (mod 8388608): B = 3118694482 (mod 9663676416), clock 30, endpoint 375088970 + 1162261467 z. -/
def route1573 : Chain :=
  ⟨⟨3118694482, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118694482 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 2707210 (mod 8388608): B = 3118706002 (mod 9663676416), clock 30, endpoint 41676707 + 129140163 z. -/
def route1574 : Chain :=
  ⟨⟨3118706002, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118706002 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 2707314 (mod 8388608): B = 3118825810 (mod 9663676416), clock 30, endpoint 375104765 + 1162261467 z. -/
def route1575 : Chain :=
  ⟨⟨3118825810, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118825810 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 2707550 (mod 8388608): B = 3119097682 (mod 9663676416), clock 30, endpoint 125045822 + 387420489 z. -/
def route1576 : Chain :=
  ⟨⟨3119097682, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3119097682 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 2707551 (mod 8388608): B = 3119098834 (mod 9663676416), clock 30, endpoint 1125412805 + 3486784401 z. -/
def route1577 : Chain :=
  ⟨⟨3119098834, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3119098834 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 2708010 (mod 8388608): B = 3119627602 (mod 9663676416), clock 30, endpoint 375201197 + 1162261467 z. -/
def route1578 : Chain :=
  ⟨⟨3119627602, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3119627602 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 2708337 (mod 8388608): B = 3120004306 (mod 9663676416), clock 30, endpoint 1125739511 + 3486784401 z. -/
def route1579 : Chain :=
  ⟨⟨3120004306, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3120004306 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 2708450 (mod 8388608): B = 3120134482 (mod 9663676416), clock 30, endpoint 41695796 + 129140163 z. -/
def route1580 : Chain :=
  ⟨⟨3120134482, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3120134482 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 2708759 (mod 8388608): B = 3120490450 (mod 9663676416), clock 30, endpoint 125101658 + 387420489 z. -/
def route1581 : Chain :=
  ⟨⟨3120490450, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3120490450 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 2708895 (mod 8388608): B = 3120647122 (mod 9663676416), clock 30, endpoint 375323816 + 1162261467 z. -/
def route1582 : Chain :=
  ⟨⟨3120647122, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3120647122 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 2709006 (mod 8388608): B = 3120774994 (mod 9663676416), clock 30, endpoint 375339197 + 1162261467 z. -/
def route1583 : Chain :=
  ⟨⟨3120774994, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3120774994 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 2709126 (mod 8388608): B = 3120913234 (mod 9663676416), clock 30, endpoint 13902068 + 43046721 z. -/
def route1584 : Chain :=
  ⟨⟨3120913234, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3120913234 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 2709463 (mod 8388608): B = 3121301458 (mod 9663676416), clock 30, endpoint 1126207541 + 3486784401 z. -/
def route1585 : Chain :=
  ⟨⟨3121301458, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3121301458 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 2709683 (mod 8388608): B = 3121554898 (mod 9663676416), clock 30, endpoint 30410072615 + 94143178827 z. -/
def route1586 : Chain :=
  ⟨⟨3121554898, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3121554898 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 2709688 (mod 8388608): B = 3121560658 (mod 9663676416), clock 30, endpoint 375433688 + 1162261467 z. -/
def route1587 : Chain :=
  ⟨⟨3121560658, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3121560658 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 2709854 (mod 8388608): B = 3121751890 (mod 9663676416), clock 30, endpoint 10137330569 + 31381059609 z. -/
def route1588 : Chain :=
  ⟨⟨3121751890, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3121751890 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 2710506 (mod 8388608): B = 3122502994 (mod 9663676416), clock 30, endpoint 1126641071 + 3486784401 z. -/
def route1589 : Chain :=
  ⟨⟨3122502994, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3122502994 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 2710728 (mod 8388608): B = 3122758738 (mod 9663676416), clock 30, endpoint 1126733348 + 3486784401 z. -/
def route1590 : Chain :=
  ⟨⟨3122758738, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3122758738 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 2711070 (mod 8388608): B = 3123152722 (mod 9663676416), clock 30, endpoint 1126875503 + 3486784401 z. -/
def route1591 : Chain :=
  ⟨⟨3123152722, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3123152722 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 2711110 (mod 8388608): B = 3123198802 (mod 9663676416), clock 30, endpoint 41736746 + 129140163 z. -/
def route1592 : Chain :=
  ⟨⟨3123198802, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3123198802 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 2711573 (mod 8388608): B = 3123732178 (mod 9663676416), clock 30, endpoint 41743874 + 129140163 z. -/
def route1593 : Chain :=
  ⟨⟨3123732178, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3123732178 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 2711585 (mod 8388608): B = 3123746002 (mod 9663676416), clock 30, endpoint 125232176 + 387420489 z. -/
def route1594 : Chain :=
  ⟨⟨3123746002, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3123746002 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 2711877 (mod 8388608): B = 3124082386 (mod 9663676416), clock 30, endpoint 375736988 + 1162261467 z. -/
def route1595 : Chain :=
  ⟨⟨3124082386, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3124082386 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 2711981 (mod 8388608): B = 3124202194 (mod 9663676416), clock 30, endpoint 125250464 + 387420489 z. -/
def route1596 : Chain :=
  ⟨⟨3124202194, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3124202194 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 2712774 (mod 8388608): B = 3125115730 (mod 9663676416), clock 30, endpoint 13920788 + 43046721 z. -/
def route1597 : Chain :=
  ⟨⟨3125115730, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3125115730 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 2712974 (mod 8388608): B = 3125346130 (mod 9663676416), clock 30, endpoint 375888971 + 1162261467 z. -/
def route1598 : Chain :=
  ⟨⟨3125346130, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3125346130 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 2713167 (mod 8388608): B = 3125568466 (mod 9663676416), clock 30, endpoint 125305238 + 387420489 z. -/
def route1599 : Chain :=
  ⟨⟨3125568466, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3125568466 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 2713258 (mod 8388608): B = 3125673298 (mod 9663676416), clock 30, endpoint 1127784959 + 3486784401 z. -/
def route1600 : Chain :=
  ⟨⟨3125673298, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3125673298 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 2713471 (mod 8388608): B = 3125918674 (mod 9663676416), clock 30, endpoint 125319278 + 387420489 z. -/
def route1601 : Chain :=
  ⟨⟨3125918674, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3125918674 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 2713521 (mod 8388608): B = 3125976274 (mod 9663676416), clock 30, endpoint 375964760 + 1162261467 z. -/
def route1602 : Chain :=
  ⟨⟨3125976274, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3125976274 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 2713587 (mod 8388608): B = 3126052306 (mod 9663676416), clock 30, endpoint 41774879 + 129140163 z. -/
def route1603 : Chain :=
  ⟨⟨3126052306, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3126052306 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 2713859 (mod 8388608): B = 3126365650 (mod 9663676416), clock 30, endpoint 125337197 + 387420489 z. -/
def route1604 : Chain :=
  ⟨⟨3126365650, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3126365650 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 2714228 (mod 8388608): B = 3126790738 (mod 9663676416), clock 30, endpoint 376062716 + 1162261467 z. -/
def route1605 : Chain :=
  ⟨⟨3126790738, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3126790738 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 2714304 (mod 8388608): B = 3126878290 (mod 9663676416), clock 30, endpoint 376073246 + 1162261467 z. -/
def route1606 : Chain :=
  ⟨⟨3126878290, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3126878290 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 2714353 (mod 8388608): B = 3126934738 (mod 9663676416), clock 30, endpoint 125360012 + 387420489 z. -/
def route1607 : Chain :=
  ⟨⟨3126934738, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3126934738 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 2715059 (mod 8388608): B = 3127748050 (mod 9663676416), clock 30, endpoint 376177853 + 1162261467 z. -/
def route1608 : Chain :=
  ⟨⟨3127748050, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3127748050 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 2715282 (mod 8388608): B = 3128004946 (mod 9663676416), clock 30, endpoint 376208750 + 1162261467 z. -/
def route1609 : Chain :=
  ⟨⟨3128004946, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3128004946 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 2715397 (mod 8388608): B = 3128137426 (mod 9663676416), clock 30, endpoint 376224689 + 1162261467 z. -/
def route1610 : Chain :=
  ⟨⟨3128137426, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3128137426 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 2715592 (mod 8388608): B = 3128362066 (mod 9663676416), clock 30, endpoint 125417234 + 387420489 z. -/
def route1611 : Chain :=
  ⟨⟨3128362066, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3128362066 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 2715731 (mod 8388608): B = 3128522194 (mod 9663676416), clock 30, endpoint 13935962 + 43046721 z. -/
def route1612 : Chain :=
  ⟨⟨3128522194, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3128522194 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 2715759 (mod 8388608): B = 3128554450 (mod 9663676416), clock 30, endpoint 125424947 + 387420489 z. -/
def route1613 : Chain :=
  ⟨⟨3128554450, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3128554450 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 2715845 (mod 8388608): B = 3128653522 (mod 9663676416), clock 30, endpoint 13936547 + 43046721 z. -/
def route1614 : Chain :=
  ⟨⟨3128653522, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3128653522 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 2716162 (mod 8388608): B = 3129018706 (mod 9663676416), clock 30, endpoint 125443559 + 387420489 z. -/
def route1615 : Chain :=
  ⟨⟨3129018706, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3129018706 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 2716207 (mod 8388608): B = 3129070546 (mod 9663676416), clock 30, endpoint 125445638 + 387420489 z. -/
def route1616 : Chain :=
  ⟨⟨3129070546, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3129070546 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 2716215 (mod 8388608): B = 3129079762 (mod 9663676416), clock 30, endpoint 125446007 + 387420489 z. -/
def route1617 : Chain :=
  ⟨⟨3129079762, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3129079762 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 2716504 (mod 8388608): B = 3129412690 (mod 9663676416), clock 30, endpoint 125459354 + 387420489 z. -/
def route1618 : Chain :=
  ⟨⟨3129412690, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3129412690 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 2716519 (mod 8388608): B = 3129429970 (mod 9663676416), clock 30, endpoint 125460047 + 387420489 z. -/
def route1619 : Chain :=
  ⟨⟨3129429970, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3129429970 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 2716751 (mod 8388608): B = 3129697234 (mod 9663676416), clock 30, endpoint 376412285 + 1162261467 z. -/
def route1620 : Chain :=
  ⟨⟨3129697234, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3129697234 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 2716865 (mod 8388608): B = 3129828562 (mod 9663676416), clock 30, endpoint 376428080 + 1162261467 z. -/
def route1621 : Chain :=
  ⟨⟨3129828562, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3129828562 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 2716975 (mod 8388608): B = 3129955282 (mod 9663676416), clock 30, endpoint 125481107 + 387420489 z. -/
def route1622 : Chain :=
  ⟨⟨3129955282, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3129955282 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 2716992 (mod 8388608): B = 3129974866 (mod 9663676416), clock 30, endpoint 376445675 + 1162261467 z. -/
def route1623 : Chain :=
  ⟨⟨3129974866, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3129974866 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 2717317 (mod 8388608): B = 3130349266 (mod 9663676416), clock 30, endpoint 125496902 + 387420489 z. -/
def route1624 : Chain :=
  ⟨⟨3130349266, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3130349266 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 2717618 (mod 8388608): B = 3130696018 (mod 9663676416), clock 30, endpoint 3388791674 + 10460353203 z. -/
def route1625 : Chain :=
  ⟨⟨3130696018, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3130696018 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 2717682 (mod 8388608): B = 3130769746 (mod 9663676416), clock 30, endpoint 125513759 + 387420489 z. -/
def route1626 : Chain :=
  ⟨⟨3130769746, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3130769746 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 2718003 (mod 8388608): B = 3131139538 (mod 9663676416), clock 30, endpoint 376585751 + 1162261467 z. -/
def route1627 : Chain :=
  ⟨⟨3131139538, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3131139538 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 2718193 (mod 8388608): B = 3131358418 (mod 9663676416), clock 30, endpoint 376612076 + 1162261467 z. -/
def route1628 : Chain :=
  ⟨⟨3131358418, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3131358418 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 2718959 (mod 8388608): B = 3132240850 (mod 9663676416), clock 30, endpoint 41857580 + 129140163 z. -/
def route1629 : Chain :=
  ⟨⟨3132240850, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3132240850 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 2719144 (mod 8388608): B = 3132453970 (mod 9663676416), clock 30, endpoint 13953476 + 43046721 z. -/
def route1630 : Chain :=
  ⟨⟨3132453970, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3132453970 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 2719271 (mod 8388608): B = 3132600274 (mod 9663676416), clock 30, endpoint 1130284307 + 3486784401 z. -/
def route1631 : Chain :=
  ⟨⟨3132600274, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3132600274 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 2719480 (mod 8388608): B = 3132841042 (mod 9663676416), clock 30, endpoint 3391113539 + 10460353203 z. -/
def route1632 : Chain :=
  ⟨⟨3132841042, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3132841042 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 2719487 (mod 8388608): B = 3132849106 (mod 9663676416), clock 30, endpoint 376791365 + 1162261467 z. -/
def route1633 : Chain :=
  ⟨⟨3132849106, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3132849106 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 2719775 (mod 8388608): B = 3133180882 (mod 9663676416), clock 30, endpoint 1130493797 + 3486784401 z. -/
def route1634 : Chain :=
  ⟨⟨3133180882, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3133180882 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 2719947 (mod 8388608): B = 3133379026 (mod 9663676416), clock 30, endpoint 125618366 + 387420489 z. -/
def route1635 : Chain :=
  ⟨⟨3133379026, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3133379026 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 2719960 (mod 8388608): B = 3133394002 (mod 9663676416), clock 30, endpoint 1130570693 + 3486784401 z. -/
def route1636 : Chain :=
  ⟨⟨3133394002, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3133394002 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 2720007 (mod 8388608): B = 3133448146 (mod 9663676416), clock 30, endpoint 125621138 + 387420489 z. -/
def route1637 : Chain :=
  ⟨⟨3133448146, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3133448146 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 2720442 (mod 8388608): B = 3133949266 (mod 9663676416), clock 30, endpoint 376923680 + 1162261467 z. -/
def route1638 : Chain :=
  ⟨⟨3133949266, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3133949266 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 2720679 (mod 8388608): B = 3134222290 (mod 9663676416), clock 30, endpoint 41884058 + 129140163 z. -/
def route1639 : Chain :=
  ⟨⟨3134222290, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134222290 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 2720791 (mod 8388608): B = 3134351314 (mod 9663676416), clock 30, endpoint 1130916107 + 3486784401 z. -/
def route1640 : Chain :=
  ⟨⟨3134351314, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134351314 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 2720837 (mod 8388608): B = 3134404306 (mod 9663676416), clock 30, endpoint 4654055 + 14348907 z. -/
def route1641 : Chain :=
  ⟨⟨3134404306, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134404306 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 2720975 (mod 8388608): B = 3134563282 (mod 9663676416), clock 30, endpoint 13962872 + 43046721 z. -/
def route1642 : Chain :=
  ⟨⟨3134563282, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134563282 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 2721118 (mod 8388608): B = 3134728018 (mod 9663676416), clock 30, endpoint 1131052025 + 3486784401 z. -/
def route1643 : Chain :=
  ⟨⟨3134728018, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134728018 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 2721450 (mod 8388608): B = 3135110482 (mod 9663676416), clock 30, endpoint 1131190022 + 3486784401 z. -/
def route1644 : Chain :=
  ⟨⟨3135110482, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3135110482 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 2721453 (mod 8388608): B = 3135113938 (mod 9663676416), clock 30, endpoint 41895974 + 129140163 z. -/
def route1645 : Chain :=
  ⟨⟨3135113938, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3135113938 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 2721659 (mod 8388608): B = 3135351250 (mod 9663676416), clock 30, endpoint 13966382 + 43046721 z. -/
def route1646 : Chain :=
  ⟨⟨3135351250, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3135351250 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 2721938 (mod 8388608): B = 3135672658 (mod 9663676416), clock 30, endpoint 125710319 + 387420489 z. -/
def route1647 : Chain :=
  ⟨⟨3135672658, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3135672658 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 2722462 (mod 8388608): B = 3136276306 (mod 9663676416), clock 30, endpoint 377203556 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨3136276306, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3136276306 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 2722934 (mod 8388608): B = 3136820050 (mod 9663676416), clock 30, endpoint 125756318 + 387420489 z. -/
def route1649 : Chain :=
  ⟨⟨3136820050, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3136820050 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 2723048 (mod 8388608): B = 3136951378 (mod 9663676416), clock 30, endpoint 125761583 + 387420489 z. -/
def route1650 : Chain :=
  ⟨⟨3136951378, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3136951378 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 2723075 (mod 8388608): B = 3136982482 (mod 9663676416), clock 30, endpoint 377288489 + 1162261467 z. -/
def route1651 : Chain :=
  ⟨⟨3136982482, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3136982482 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 2723166 (mod 8388608): B = 3137087314 (mod 9663676416), clock 30, endpoint 377301098 + 1162261467 z. -/
def route1652 : Chain :=
  ⟨⟨3137087314, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137087314 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 2723402 (mod 8388608): B = 3137359186 (mod 9663676416), clock 30, endpoint 377333795 + 1162261467 z. -/
def route1653 : Chain :=
  ⟨⟨3137359186, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137359186 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 2723694 (mod 8388608): B = 3137695570 (mod 9663676416), clock 30, endpoint 125791418 + 387420489 z. -/
def route1654 : Chain :=
  ⟨⟨3137695570, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137695570 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 2723758 (mod 8388608): B = 3137769298 (mod 9663676416), clock 30, endpoint 1132149359 + 3486784401 z. -/
def route1655 : Chain :=
  ⟨⟨3137769298, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137769298 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 2723987 (mod 8388608): B = 3138033106 (mod 9663676416), clock 30, endpoint 377414849 + 1162261467 z. -/
def route1656 : Chain :=
  ⟨⟨3138033106, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3138033106 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 2724694 (mod 8388608): B = 3138847570 (mod 9663676416), clock 30, endpoint 377512805 + 1162261467 z. -/
def route1657 : Chain :=
  ⟨⟨3138847570, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3138847570 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 2725634 (mod 8388608): B = 3139930450 (mod 9663676416), clock 30, endpoint 377643044 + 1162261467 z. -/
def route1658 : Chain :=
  ⟨⟨3139930450, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3139930450 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 2725938 (mod 8388608): B = 3140280658 (mod 9663676416), clock 30, endpoint 377685164 + 1162261467 z. -/
def route1659 : Chain :=
  ⟨⟨3140280658, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3140280658 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 2727909 (mod 8388608): B = 3142551250 (mod 9663676416), clock 30, endpoint 3401624261 + 10460353203 z. -/
def route1660 : Chain :=
  ⟨⟨3142551250, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3142551250 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 2728194 (mod 8388608): B = 3142879570 (mod 9663676416), clock 30, endpoint 1133993216 + 3486784401 z. -/
def route1661 : Chain :=
  ⟨⟨3142879570, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3142879570 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 2729075 (mod 8388608): B = 3143894482 (mod 9663676416), clock 30, endpoint 126039935 + 387420489 z. -/
def route1662 : Chain :=
  ⟨⟨3143894482, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3143894482 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 2729336 (mod 8388608): B = 3144195154 (mod 9663676416), clock 30, endpoint 42017330 + 129140163 z. -/
def route1663 : Chain :=
  ⟨⟨3144195154, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3144195154 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 2729625 (mod 8388608): B = 3144528082 (mod 9663676416), clock 30, endpoint 14007260 + 43046721 z. -/
def route1664 : Chain :=
  ⟨⟨3144528082, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3144528082 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 2730227 (mod 8388608): B = 3145221586 (mod 9663676416), clock 30, endpoint 378279416 + 1162261467 z. -/
def route1665 : Chain :=
  ⟨⟨3145221586, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3145221586 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 2730445 (mod 8388608): B = 3145472722 (mod 9663676416), clock 30, endpoint 42034403 + 129140163 z. -/
def route1666 : Chain :=
  ⟨⟨3145472722, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3145472722 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 2730879 (mod 8388608): B = 3145972690 (mod 9663676416), clock 30, endpoint 14013695 + 43046721 z. -/
def route1667 : Chain :=
  ⟨⟨3145972690, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3145972690 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 2730962 (mod 8388608): B = 3146068306 (mod 9663676416), clock 30, endpoint 378381251 + 1162261467 z. -/
def route1668 : Chain :=
  ⟨⟨3146068306, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3146068306 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 2731439 (mod 8388608): B = 3146617810 (mod 9663676416), clock 30, endpoint 126149114 + 387420489 z. -/
def route1669 : Chain :=
  ⟨⟨3146617810, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3146617810 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 2731470 (mod 8388608): B = 3146653522 (mod 9663676416), clock 30, endpoint 1135354907 + 3486784401 z. -/
def route1670 : Chain :=
  ⟨⟨3146653522, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3146653522 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 2731667 (mod 8388608): B = 3146880466 (mod 9663676416), clock 30, endpoint 126159644 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨3146880466, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3146880466 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 2731861 (mod 8388608): B = 3147103954 (mod 9663676416), clock 30, endpoint 378505811 + 1162261467 z. -/
def route1672 : Chain :=
  ⟨⟨3147103954, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3147103954 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 2731918 (mod 8388608): B = 3147169618 (mod 9663676416), clock 30, endpoint 126171236 + 387420489 z. -/
def route1673 : Chain :=
  ⟨⟨3147169618, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3147169618 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 2732078 (mod 8388608): B = 3147353938 (mod 9663676416), clock 30, endpoint 1135607627 + 3486784401 z. -/
def route1674 : Chain :=
  ⟨⟨3147353938, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3147353938 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 2732205 (mod 8388608): B = 3147500242 (mod 9663676416), clock 30, endpoint 126184493 + 387420489 z. -/
def route1675 : Chain :=
  ⟨⟨3147500242, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3147500242 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 2732379 (mod 8388608): B = 3147700690 (mod 9663676416), clock 30, endpoint 126192527 + 387420489 z. -/
def route1676 : Chain :=
  ⟨⟨3147700690, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3147700690 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 2732503 (mod 8388608): B = 3147843538 (mod 9663676416), clock 30, endpoint 126198254 + 387420489 z. -/
def route1677 : Chain :=
  ⟨⟨3147843538, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3147843538 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 2733514 (mod 8388608): B = 3149008210 (mod 9663676416), clock 30, endpoint 126244946 + 387420489 z. -/
def route1678 : Chain :=
  ⟨⟨3149008210, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3149008210 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 2733737 (mod 8388608): B = 3149265106 (mod 9663676416), clock 30, endpoint 42085082 + 129140163 z. -/
def route1679 : Chain :=
  ⟨⟨3149265106, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3149265106 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 2733944 (mod 8388608): B = 3149503570 (mod 9663676416), clock 30, endpoint 30682347554 + 94143178827 z. -/
def route1680 : Chain :=
  ⟨⟨3149503570, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3149503570 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 2733957 (mod 8388608): B = 3149518546 (mod 9663676416), clock 30, endpoint 14029490 + 43046721 z. -/
def route1681 : Chain :=
  ⟨⟨3149518546, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3149518546 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 2734207 (mod 8388608): B = 3149806546 (mod 9663676416), clock 30, endpoint 42092318 + 129140163 z. -/
def route1682 : Chain :=
  ⟨⟨3149806546, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3149806546 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 2734435 (mod 8388608): B = 3150069202 (mod 9663676416), clock 30, endpoint 42095828 + 129140163 z. -/
def route1683 : Chain :=
  ⟨⟨3150069202, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3150069202 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 2735119 (mod 8388608): B = 3150857170 (mod 9663676416), clock 30, endpoint 42106358 + 129140163 z. -/
def route1684 : Chain :=
  ⟨⟨3150857170, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3150857170 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 2735143 (mod 8388608): B = 3150884818 (mod 9663676416), clock 30, endpoint 42106727 + 129140163 z. -/
def route1685 : Chain :=
  ⟨⟨3150884818, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3150884818 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 2735198 (mod 8388608): B = 3150948178 (mod 9663676416), clock 30, endpoint 3410713433 + 10460353203 z. -/
def route1686 : Chain :=
  ⟨⟨3150948178, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3150948178 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 2735559 (mod 8388608): B = 3151364050 (mod 9663676416), clock 30, endpoint 1137054530 + 3486784401 z. -/
def route1687 : Chain :=
  ⟨⟨3151364050, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3151364050 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 2735680 (mod 8388608): B = 3151503442 (mod 9663676416), clock 30, endpoint 126344981 + 387420489 z. -/
def route1688 : Chain :=
  ⟨⟨3151503442, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3151503442 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 2735789 (mod 8388608): B = 3151629010 (mod 9663676416), clock 30, endpoint 42116672 + 129140163 z. -/
def route1689 : Chain :=
  ⟨⟨3151629010, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3151629010 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 2736463 (mod 8388608): B = 3152405458 (mod 9663676416), clock 30, endpoint 126381143 + 387420489 z. -/
def route1690 : Chain :=
  ⟨⟨3152405458, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3152405458 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 2736516 (mod 8388608): B = 3152466514 (mod 9663676416), clock 30, endpoint 126383591 + 387420489 z. -/
def route1691 : Chain :=
  ⟨⟨3152466514, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3152466514 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 2736739 (mod 8388608): B = 3152723410 (mod 9663676416), clock 30, endpoint 42131297 + 129140163 z. -/
def route1692 : Chain :=
  ⟨⟨3152723410, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3152723410 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 2736934 (mod 8388608): B = 3152948050 (mod 9663676416), clock 30, endpoint 126402896 + 387420489 z. -/
def route1693 : Chain :=
  ⟨⟨3152948050, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3152948050 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 2737474 (mod 8388608): B = 3153570130 (mod 9663676416), clock 30, endpoint 126427835 + 387420489 z. -/
def route1694 : Chain :=
  ⟨⟨3153570130, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3153570130 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 2737816 (mod 8388608): B = 3153964114 (mod 9663676416), clock 30, endpoint 126443630 + 387420489 z. -/
def route1695 : Chain :=
  ⟨⟨3153964114, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3153964114 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 2738124 (mod 8388608): B = 3154318930 (mod 9663676416), clock 30, endpoint 379373564 + 1162261467 z. -/
def route1696 : Chain :=
  ⟨⟨3154318930, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3154318930 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 2738197 (mod 8388608): B = 3154403026 (mod 9663676416), clock 30, endpoint 42153743 + 129140163 z. -/
def route1697 : Chain :=
  ⟨⟨3154403026, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3154403026 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 2738233 (mod 8388608): B = 3154444498 (mod 9663676416), clock 30, endpoint 126462890 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨3154444498, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3154444498 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 2738424 (mod 8388608): B = 3154664530 (mod 9663676416), clock 30, endpoint 126471710 + 387420489 z. -/
def route1699 : Chain :=
  ⟨⟨3154664530, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3154664530 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 2738918 (mod 8388608): B = 3155233618 (mod 9663676416), clock 30, endpoint 126494525 + 387420489 z. -/
def route1700 : Chain :=
  ⟨⟨3155233618, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3155233618 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 2739195 (mod 8388608): B = 3155552722 (mod 9663676416), clock 30, endpoint 379521956 + 1162261467 z. -/
def route1701 : Chain :=
  ⟨⟨3155552722, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3155552722 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 2739442 (mod 8388608): B = 3155837266 (mod 9663676416), clock 30, endpoint 126518726 + 387420489 z. -/
def route1702 : Chain :=
  ⟨⟨3155837266, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3155837266 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 2739541 (mod 8388608): B = 3155951314 (mod 9663676416), clock 30, endpoint 126523298 + 387420489 z. -/
def route1703 : Chain :=
  ⟨⟨3155951314, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3155951314 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 2739830 (mod 8388608): B = 3156284242 (mod 9663676416), clock 30, endpoint 126536645 + 387420489 z. -/
def route1704 : Chain :=
  ⟨⟨3156284242, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3156284242 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 2739885 (mod 8388608): B = 3156347602 (mod 9663676416), clock 30, endpoint 14059910 + 43046721 z. -/
def route1705 : Chain :=
  ⟨⟨3156347602, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3156347602 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 2739975 (mod 8388608): B = 3156451282 (mod 9663676416), clock 30, endpoint 1138890071 + 3486784401 z. -/
def route1706 : Chain :=
  ⟨⟨3156451282, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3156451282 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 2740024 (mod 8388608): B = 3156507730 (mod 9663676416), clock 30, endpoint 379636814 + 1162261467 z. -/
def route1707 : Chain :=
  ⟨⟨3156507730, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3156507730 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 2740279 (mod 8388608): B = 3156801490 (mod 9663676416), clock 30, endpoint 1139016431 + 3486784401 z. -/
def route1708 : Chain :=
  ⟨⟨3156801490, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3156801490 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 2740501 (mod 8388608): B = 3157057234 (mod 9663676416), clock 30, endpoint 42189212 + 129140163 z. -/
def route1709 : Chain :=
  ⟨⟨3157057234, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3157057234 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 2740615 (mod 8388608): B = 3157188562 (mod 9663676416), clock 30, endpoint 42190967 + 129140163 z. -/
def route1710 : Chain :=
  ⟨⟨3157188562, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3157188562 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 2740655 (mod 8388608): B = 3157234642 (mod 9663676416), clock 30, endpoint 379724240 + 1162261467 z. -/
def route1711 : Chain :=
  ⟨⟨3157234642, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3157234642 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 2740673 (mod 8388608): B = 3157255378 (mod 9663676416), clock 30, endpoint 379726733 + 1162261467 z. -/
def route1712 : Chain :=
  ⟨⟨3157255378, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3157255378 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 2741064 (mod 8388608): B = 3157705810 (mod 9663676416), clock 30, endpoint 42197879 + 129140163 z. -/
def route1713 : Chain :=
  ⟨⟨3157705810, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3157705810 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 2741340 (mod 8388608): B = 3158023762 (mod 9663676416), clock 30, endpoint 126606383 + 387420489 z. -/
def route1714 : Chain :=
  ⟨⟨3158023762, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3158023762 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 2741656 (mod 8388608): B = 3158387794 (mod 9663676416), clock 30, endpoint 379862930 + 1162261467 z. -/
def route1715 : Chain :=
  ⟨⟨3158387794, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3158387794 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 2742322 (mod 8388608): B = 3159155026 (mod 9663676416), clock 30, endpoint 1139865617 + 3486784401 z. -/
def route1716 : Chain :=
  ⟨⟨3159155026, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3159155026 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 2743128 (mod 8388608): B = 3160083538 (mod 9663676416), clock 30, endpoint 126688961 + 387420489 z. -/
def route1717 : Chain :=
  ⟨⟨3160083538, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3160083538 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 2743405 (mod 8388608): B = 3160402642 (mod 9663676416), clock 30, endpoint 14077973 + 43046721 z. -/
def route1718 : Chain :=
  ⟨⟨3160402642, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3160402642 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 2743843 (mod 8388608): B = 3160907218 (mod 9663676416), clock 30, endpoint 126721982 + 387420489 z. -/
def route1719 : Chain :=
  ⟨⟨3160907218, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3160907218 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 2744268 (mod 8388608): B = 3161396818 (mod 9663676416), clock 30, endpoint 126741611 + 387420489 z. -/
def route1720 : Chain :=
  ⟨⟨3161396818, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3161396818 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 2744425 (mod 8388608): B = 3161577682 (mod 9663676416), clock 30, endpoint 3422219240 + 10460353203 z. -/
def route1721 : Chain :=
  ⟨⟨3161577682, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3161577682 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 2744438 (mod 8388608): B = 3161592658 (mod 9663676416), clock 30, endpoint 14083274 + 43046721 z. -/
def route1722 : Chain :=
  ⟨⟨3161592658, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3161592658 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 2744600 (mod 8388608): B = 3161779282 (mod 9663676416), clock 30, endpoint 380270828 + 1162261467 z. -/
def route1723 : Chain :=
  ⟨⟨3161779282, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3161779282 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 2744877 (mod 8388608): B = 3162098386 (mod 9663676416), clock 30, endpoint 4695176 + 14348907 z. -/
def route1724 : Chain :=
  ⟨⟨3162098386, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3162098386 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 2744959 (mod 8388608): B = 3162192850 (mod 9663676416), clock 30, endpoint 126773525 + 387420489 z. -/
def route1725 : Chain :=
  ⟨⟨3162192850, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3162192850 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 2745105 (mod 8388608): B = 3162361042 (mod 9663676416), clock 30, endpoint 126780266 + 387420489 z. -/
def route1726 : Chain :=
  ⟨⟨3162361042, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3162361042 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 2745265 (mod 8388608): B = 3162545362 (mod 9663676416), clock 30, endpoint 1141088897 + 3486784401 z. -/
def route1727 : Chain :=
  ⟨⟨3162545362, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3162545362 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 2745311 (mod 8388608): B = 3162598354 (mod 9663676416), clock 30, endpoint 380369339 + 1162261467 z. -/
def route1728 : Chain :=
  ⟨⟨3162598354, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3162598354 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 2745409 (mod 8388608): B = 3162711250 (mod 9663676416), clock 30, endpoint 126794306 + 387420489 z. -/
def route1729 : Chain :=
  ⟨⟨3162711250, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3162711250 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 2745599 (mod 8388608): B = 3162930130 (mod 9663676416), clock 30, endpoint 126803081 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨3162930130, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3162930130 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 2745865 (mod 8388608): B = 3163236562 (mod 9663676416), clock 30, endpoint 126815366 + 387420489 z. -/
def route1731 : Chain :=
  ⟨⟨3163236562, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3163236562 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 2746158 (mod 8388608): B = 3163574098 (mod 9663676416), clock 30, endpoint 380486693 + 1162261467 z. -/
def route1732 : Chain :=
  ⟨⟨3163574098, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3163574098 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 2746691 (mod 8388608): B = 3164188114 (mod 9663676416), clock 30, endpoint 126853514 + 387420489 z. -/
def route1733 : Chain :=
  ⟨⟨3164188114, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3164188114 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 2746766 (mod 8388608): B = 3164274514 (mod 9663676416), clock 30, endpoint 380570933 + 1162261467 z. -/
def route1734 : Chain :=
  ⟨⟨3164274514, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3164274514 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 2747602 (mod 8388608): B = 3165237586 (mod 9663676416), clock 30, endpoint 380686763 + 1162261467 z. -/
def route1735 : Chain :=
  ⟨⟨3165237586, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3165237586 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 2747803 (mod 8388608): B = 3165469138 (mod 9663676416), clock 30, endpoint 126904871 + 387420489 z. -/
def route1736 : Chain :=
  ⟨⟨3165469138, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3165469138 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 2747955 (mod 8388608): B = 3165644242 (mod 9663676416), clock 30, endpoint 126911891 + 387420489 z. -/
def route1737 : Chain :=
  ⟨⟨3165644242, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3165644242 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 2748581 (mod 8388608): B = 3166365394 (mod 9663676416), clock 30, endpoint 42313601 + 129140163 z. -/
def route1738 : Chain :=
  ⟨⟨3166365394, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3166365394 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 2749241 (mod 8388608): B = 3167125714 (mod 9663676416), clock 30, endpoint 42323762 + 129140163 z. -/
def route1739 : Chain :=
  ⟨⟨3167125714, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3167125714 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 2749255 (mod 8388608): B = 3167141842 (mod 9663676416), clock 30, endpoint 42323978 + 129140163 z. -/
def route1740 : Chain :=
  ⟨⟨3167141842, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3167141842 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 2749491 (mod 8388608): B = 3167413714 (mod 9663676416), clock 30, endpoint 10285609169 + 31381059609 z. -/
def route1741 : Chain :=
  ⟨⟨3167413714, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3167413714 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 2750243 (mod 8388608): B = 3168280018 (mod 9663676416), clock 30, endpoint 127017560 + 387420489 z. -/
def route1742 : Chain :=
  ⟨⟨3168280018, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3168280018 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 2750437 (mod 8388608): B = 3168503506 (mod 9663676416), clock 30, endpoint 381079559 + 1162261467 z. -/
def route1743 : Chain :=
  ⟨⟨3168503506, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3168503506 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 2750903 (mod 8388608): B = 3169040338 (mod 9663676416), clock 30, endpoint 1143432371 + 3486784401 z. -/
def route1744 : Chain :=
  ⟨⟨3169040338, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3169040338 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 2750935 (mod 8388608): B = 3169077202 (mod 9663676416), clock 30, endpoint 1143445673 + 3486784401 z. -/
def route1745 : Chain :=
  ⟨⟨3169077202, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3169077202 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 2751215 (mod 8388608): B = 3169399762 (mod 9663676416), clock 30, endpoint 127062452 + 387420489 z. -/
def route1746 : Chain :=
  ⟨⟨3169399762, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3169399762 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 2751279 (mod 8388608): B = 3169473490 (mod 9663676416), clock 30, endpoint 42355136 + 129140163 z. -/
def route1747 : Chain :=
  ⟨⟨3169473490, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3169473490 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 2751497 (mod 8388608): B = 3169724626 (mod 9663676416), clock 30, endpoint 127075475 + 387420489 z. -/
def route1748 : Chain :=
  ⟨⟨3169724626, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3169724626 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 2751738 (mod 8388608): B = 3170002258 (mod 9663676416), clock 30, endpoint 1143779444 + 3486784401 z. -/
def route1749 : Chain :=
  ⟨⟨3170002258, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3170002258 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 2751847 (mod 8388608): B = 3170127826 (mod 9663676416), clock 30, endpoint 1143824753 + 3486784401 z. -/
def route1750 : Chain :=
  ⟨⟨3170127826, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3170127826 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 2752325 (mod 8388608): B = 3170678482 (mod 9663676416), clock 30, endpoint 14123747 + 43046721 z. -/
def route1751 : Chain :=
  ⟨⟨3170678482, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3170678482 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 2752867 (mod 8388608): B = 3171302866 (mod 9663676416), clock 30, endpoint 14126528 + 43046721 z. -/
def route1752 : Chain :=
  ⟨⟨3171302866, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3171302866 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 2753255 (mod 8388608): B = 3171749842 (mod 9663676416), clock 30, endpoint 42385556 + 129140163 z. -/
def route1753 : Chain :=
  ⟨⟨3171749842, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3171749842 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 2753336 (mod 8388608): B = 3171843154 (mod 9663676416), clock 30, endpoint 127160408 + 387420489 z. -/
def route1754 : Chain :=
  ⟨⟨3171843154, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3171843154 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 2753374 (mod 8388608): B = 3171886930 (mod 9663676416), clock 30, endpoint 127162163 + 387420489 z. -/
def route1755 : Chain :=
  ⟨⟨3171886930, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3171886930 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 2753762 (mod 8388608): B = 3172333906 (mod 9663676416), clock 30, endpoint 127180082 + 387420489 z. -/
def route1756 : Chain :=
  ⟨⟨3172333906, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3172333906 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 2753939 (mod 8388608): B = 3172537810 (mod 9663676416), clock 30, endpoint 42396086 + 129140163 z. -/
def route1757 : Chain :=
  ⟨⟨3172537810, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3172537810 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 2754104 (mod 8388608): B = 3172727890 (mod 9663676416), clock 30, endpoint 127195877 + 387420489 z. -/
def route1758 : Chain :=
  ⟨⟨3172727890, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3172727890 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 2754598 (mod 8388608): B = 3173296978 (mod 9663676416), clock 30, endpoint 127218692 + 387420489 z. -/
def route1759 : Chain :=
  ⟨⟨3173296978, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3173296978 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 2754696 (mod 8388608): B = 3173409874 (mod 9663676416), clock 30, endpoint 381669653 + 1162261467 z. -/
def route1760 : Chain :=
  ⟨⟨3173409874, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3173409874 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 2755055 (mod 8388608): B = 3173823442 (mod 9663676416), clock 30, endpoint 42413267 + 129140163 z. -/
def route1761 : Chain :=
  ⟨⟨3173823442, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3173823442 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 2755120 (mod 8388608): B = 3173898322 (mod 9663676416), clock 30, endpoint 127242800 + 387420489 z. -/
def route1762 : Chain :=
  ⟨⟨3173898322, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3173898322 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 2755390 (mod 8388608): B = 3174209362 (mod 9663676416), clock 30, endpoint 42418424 + 129140163 z. -/
def route1763 : Chain :=
  ⟨⟨3174209362, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3174209362 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 2755411 (mod 8388608): B = 3174233554 (mod 9663676416), clock 30, endpoint 42418748 + 129140163 z. -/
def route1764 : Chain :=
  ⟨⟨3174233554, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3174233554 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 2755586 (mod 8388608): B = 3174435154 (mod 9663676416), clock 30, endpoint 127264322 + 387420489 z. -/
def route1765 : Chain :=
  ⟨⟨3174435154, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3174435154 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 2755658 (mod 8388608): B = 3174518098 (mod 9663676416), clock 30, endpoint 381802940 + 1162261467 z. -/
def route1766 : Chain :=
  ⟨⟨3174518098, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3174518098 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 2755848 (mod 8388608): B = 3174736978 (mod 9663676416), clock 30, endpoint 381829265 + 1162261467 z. -/
def route1767 : Chain :=
  ⟨⟨3174736978, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3174736978 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 2755974 (mod 8388608): B = 3174882130 (mod 9663676416), clock 30, endpoint 42427415 + 129140163 z. -/
def route1768 : Chain :=
  ⟨⟨3174882130, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3174882130 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 2756219 (mod 8388608): B = 3175164370 (mod 9663676416), clock 30, endpoint 42431186 + 129140163 z. -/
def route1769 : Chain :=
  ⟨⟨3175164370, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3175164370 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 2756255 (mod 8388608): B = 3175205842 (mod 9663676416), clock 30, endpoint 127295219 + 387420489 z. -/
def route1770 : Chain :=
  ⟨⟨3175205842, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3175205842 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 2756326 (mod 8388608): B = 3175287634 (mod 9663676416), clock 30, endpoint 42432833 + 129140163 z. -/
def route1771 : Chain :=
  ⟨⟨3175287634, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3175287634 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 2756335 (mod 8388608): B = 3175298002 (mod 9663676416), clock 30, endpoint 381896741 + 1162261467 z. -/
def route1772 : Chain :=
  ⟨⟨3175298002, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3175298002 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 2756863 (mod 8388608): B = 3175906258 (mod 9663676416), clock 30, endpoint 127323299 + 387420489 z. -/
def route1773 : Chain :=
  ⟨⟨3175906258, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3175906258 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 2757146 (mod 8388608): B = 3176232274 (mod 9663676416), clock 30, endpoint 382009106 + 1162261467 z. -/
def route1774 : Chain :=
  ⟨⟨3176232274, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3176232274 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 2757352 (mod 8388608): B = 3176469586 (mod 9663676416), clock 30, endpoint 42448628 + 129140163 z. -/
def route1775 : Chain :=
  ⟨⟨3176469586, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3176469586 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 2757428 (mod 8388608): B = 3176557138 (mod 9663676416), clock 30, endpoint 42449798 + 129140163 z. -/
def route1776 : Chain :=
  ⟨⟨3176557138, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3176557138 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 2757450 (mod 8388608): B = 3176582482 (mod 9663676416), clock 30, endpoint 382051226 + 1162261467 z. -/
def route1777 : Chain :=
  ⟨⟨3176582482, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3176582482 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 2757623 (mod 8388608): B = 3176781778 (mod 9663676416), clock 30, endpoint 127358399 + 387420489 z. -/
def route1778 : Chain :=
  ⟨⟨3176781778, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3176781778 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 2757678 (mod 8388608): B = 3176845138 (mod 9663676416), clock 30, endpoint 382082816 + 1162261467 z. -/
def route1779 : Chain :=
  ⟨⟨3176845138, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3176845138 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 2757870 (mod 8388608): B = 3177066322 (mod 9663676416), clock 30, endpoint 382109420 + 1162261467 z. -/
def route1780 : Chain :=
  ⟨⟨3177066322, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3177066322 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 2757944 (mod 8388608): B = 3177151570 (mod 9663676416), clock 30, endpoint 382119671 + 1162261467 z. -/
def route1781 : Chain :=
  ⟨⟨3177151570, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3177151570 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 2757988 (mod 8388608): B = 3177202258 (mod 9663676416), clock 30, endpoint 127375256 + 387420489 z. -/
def route1782 : Chain :=
  ⟨⟨3177202258, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3177202258 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 2758248 (mod 8388608): B = 3177501778 (mod 9663676416), clock 30, endpoint 382161791 + 1162261467 z. -/
def route1783 : Chain :=
  ⟨⟨3177501778, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3177501778 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 2758264 (mod 8388608): B = 3177520210 (mod 9663676416), clock 30, endpoint 42462668 + 129140163 z. -/
def route1784 : Chain :=
  ⟨⟨3177520210, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3177520210 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 2758639 (mod 8388608): B = 3177952210 (mod 9663676416), clock 30, endpoint 127405325 + 387420489 z. -/
def route1785 : Chain :=
  ⟨⟨3177952210, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3177952210 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 2758794 (mod 8388608): B = 3178130770 (mod 9663676416), clock 30, endpoint 1146712322 + 3486784401 z. -/
def route1786 : Chain :=
  ⟨⟨3178130770, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3178130770 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 2758915 (mod 8388608): B = 3178270162 (mod 9663676416), clock 30, endpoint 127418069 + 387420489 z. -/
def route1787 : Chain :=
  ⟨⟨3178270162, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3178270162 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 2759796 (mod 8388608): B = 3179285074 (mod 9663676416), clock 30, endpoint 382376270 + 1162261467 z. -/
def route1788 : Chain :=
  ⟨⟨3179285074, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3179285074 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 2759821 (mod 8388608): B = 3179313874 (mod 9663676416), clock 30, endpoint 14162213 + 43046721 z. -/
def route1789 : Chain :=
  ⟨⟨3179313874, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3179313874 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 2760120 (mod 8388608): B = 3179658322 (mod 9663676416), clock 30, endpoint 1147263482 + 3486784401 z. -/
def route1790 : Chain :=
  ⟨⟨3179658322, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3179658322 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 2760200 (mod 8388608): B = 3179750482 (mod 9663676416), clock 30, endpoint 1147296737 + 3486784401 z. -/
def route1791 : Chain :=
  ⟨⟨3179750482, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3179750482 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 2761456 (mod 8388608): B = 3181197394 (mod 9663676416), clock 30, endpoint 42511808 + 129140163 z. -/
def route1792 : Chain :=
  ⟨⟨3181197394, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3181197394 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 2761507 (mod 8388608): B = 3181256146 (mod 9663676416), clock 30, endpoint 127537778 + 387420489 z. -/
def route1793 : Chain :=
  ⟨⟨3181256146, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3181256146 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 2761517 (mod 8388608): B = 3181267666 (mod 9663676416), clock 30, endpoint 14170916 + 43046721 z. -/
def route1794 : Chain :=
  ⟨⟨3181267666, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3181267666 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 2761684 (mod 8388608): B = 3181460050 (mod 9663676416), clock 30, endpoint 42515318 + 129140163 z. -/
def route1795 : Chain :=
  ⟨⟨3181460050, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3181460050 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23F
