import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 H: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23H
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 3231063 (mod 8388608): B = 3722184658 (mod 9663676416), clock 30, endpoint 1343014283 + 3486784401 z. -/
def route0 : Chain :=
  ⟨⟨3722184658, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722184658 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 3231078 (mod 8388608): B = 3722201938 (mod 9663676416), clock 30, endpoint 149224502 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨3722201938, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722201938 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 3231262 (mod 8388608): B = 3722413906 (mod 9663676416), clock 30, endpoint 447698999 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨3722413906, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722413906 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 3231374 (mod 8388608): B = 3722542930 (mod 9663676416), clock 30, endpoint 149238173 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨3722542930, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722542930 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 3231500 (mod 8388608): B = 3722688082 (mod 9663676416), clock 30, endpoint 447731975 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨3722688082, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722688082 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3231614 (mod 8388608): B = 3722819410 (mod 9663676416), clock 30, endpoint 447747770 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨3722819410, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722819410 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3232070 (mod 8388608): B = 3723344722 (mod 9663676416), clock 30, endpoint 447810950 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨3723344722, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723344722 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3232078 (mod 8388608): B = 3723353938 (mod 9663676416), clock 30, endpoint 4030308515 + 10460353203 z. -/
def route7 : Chain :=
  ⟨⟨3723353938, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723353938 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3232089 (mod 8388608): B = 3723366610 (mod 9663676416), clock 30, endpoint 1343440748 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨3723366610, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723366610 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3232294 (mod 8388608): B = 3723602770 (mod 9663676416), clock 30, endpoint 149280662 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨3723602770, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723602770 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3232408 (mod 8388608): B = 3723734098 (mod 9663676416), clock 30, endpoint 149285927 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨3723734098, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723734098 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3232773 (mod 8388608): B = 3724154578 (mod 9663676416), clock 30, endpoint 1343725058 + 3486784401 z. -/
def route11 : Chain :=
  ⟨⟨3724154578, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724154578 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3232815 (mod 8388608): B = 3724202962 (mod 9663676416), clock 30, endpoint 447914171 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨3724202962, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724202962 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3232851 (mod 8388608): B = 3724244434 (mod 9663676416), clock 30, endpoint 49768796 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨3724244434, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724244434 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3232978 (mod 8388608): B = 3724390738 (mod 9663676416), clock 30, endpoint 149312252 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨3724390738, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724390738 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3233093 (mod 8388608): B = 3724523218 (mod 9663676416), clock 30, endpoint 49772522 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨3724523218, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724523218 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3233343 (mod 8388608): B = 3724811218 (mod 9663676416), clock 30, endpoint 149329109 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨3724811218, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724811218 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3233347 (mod 8388608): B = 3724815826 (mod 9663676416), clock 30, endpoint 447987881 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨3724815826, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724815826 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3233350 (mod 8388608): B = 3724819282 (mod 9663676416), clock 30, endpoint 149329433 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨3724819282, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724819282 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3233710 (mod 8388608): B = 3725234002 (mod 9663676416), clock 30, endpoint 1344114524 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨3725234002, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3725234002 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3234038 (mod 8388608): B = 3725611858 (mod 9663676416), clock 30, endpoint 448083620 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨3725611858, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3725611858 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3234439 (mod 8388608): B = 3726073810 (mod 9663676416), clock 30, endpoint 448139180 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨3726073810, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3726073810 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3234559 (mod 8388608): B = 3726212050 (mod 9663676416), clock 30, endpoint 149385269 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨3726212050, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3726212050 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3234624 (mod 8388608): B = 3726286930 (mod 9663676416), clock 30, endpoint 448164812 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨3726286930, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3726286930 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3235032 (mod 8388608): B = 3726756946 (mod 9663676416), clock 30, endpoint 448221341 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨3726756946, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3726756946 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3235048 (mod 8388608): B = 3726775378 (mod 9663676416), clock 30, endpoint 49802618 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨3726775378, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3726775378 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3235202 (mod 8388608): B = 3726952786 (mod 9663676416), clock 30, endpoint 1344734684 + 3486784401 z. -/
def route26 : Chain :=
  ⟨⟨3726952786, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3726952786 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3235466 (mod 8388608): B = 3727256914 (mod 9663676416), clock 30, endpoint 49809053 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨3727256914, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3727256914 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3235966 (mod 8388608): B = 3727832914 (mod 9663676416), clock 30, endpoint 448350749 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨3727832914, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3727832914 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3235972 (mod 8388608): B = 3727839826 (mod 9663676416), clock 30, endpoint 149450528 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨3727839826, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3727839826 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3236490 (mod 8388608): B = 3728436562 (mod 9663676416), clock 30, endpoint 1345270052 + 3486784401 z. -/
def route30 : Chain :=
  ⟨⟨3728436562, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3728436562 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3236934 (mod 8388608): B = 3728948050 (mod 9663676416), clock 30, endpoint 448484870 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨3728948050, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3728948050 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3237112 (mod 8388608): B = 3729153106 (mod 9663676416), clock 30, endpoint 149503178 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨3729153106, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3729153106 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3237176 (mod 8388608): B = 3729226834 (mod 9663676416), clock 30, endpoint 49835378 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨3729226834, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3729226834 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3237371 (mod 8388608): B = 3729451474 (mod 9663676416), clock 30, endpoint 149515139 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨3729451474, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3729451474 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3237670 (mod 8388608): B = 3729795922 (mod 9663676416), clock 30, endpoint 49842983 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨3729795922, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3729795922 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3237734 (mod 8388608): B = 3729869650 (mod 9663676416), clock 30, endpoint 1345787129 + 3486784401 z. -/
def route36 : Chain :=
  ⟨⟨3729869650, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3729869650 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 3237803 (mod 8388608): B = 3729949138 (mod 9663676416), clock 30, endpoint 149535092 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨3729949138, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3729949138 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 3238131 (mod 8388608): B = 3730326994 (mod 9663676416), clock 30, endpoint 149550239 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨3730326994, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3730326994 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 3239359 (mod 8388608): B = 3731741650 (mod 9663676416), clock 30, endpoint 448820858 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨3731741650, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3731741650 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 3239494 (mod 8388608): B = 3731897170 (mod 9663676416), clock 30, endpoint 49871063 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨3731897170, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3731897170 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 3239534 (mod 8388608): B = 3731943250 (mod 9663676416), clock 30, endpoint 448845104 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨3731943250, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3731943250 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 3239691 (mod 8388608): B = 3732124114 (mod 9663676416), clock 30, endpoint 49874096 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨3732124114, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3732124114 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 3239855 (mod 8388608): B = 3732313042 (mod 9663676416), clock 30, endpoint 149629862 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨3732313042, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3732313042 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 3239887 (mod 8388608): B = 3732349906 (mod 9663676416), clock 30, endpoint 149631338 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨3732349906, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3732349906 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 3240180 (mod 8388608): B = 3732687442 (mod 9663676416), clock 30, endpoint 448934609 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨3732687442, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3732687442 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 3240343 (mod 8388608): B = 3732875218 (mod 9663676416), clock 30, endpoint 149652398 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨3732875218, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3732875218 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 3240487 (mod 8388608): B = 3733041106 (mod 9663676416), clock 30, endpoint 149659049 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨3733041106, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3733041106 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 3240518 (mod 8388608): B = 3733076818 (mod 9663676416), clock 30, endpoint 1346944322 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨3733076818, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3733076818 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 3242405 (mod 8388608): B = 3735250642 (mod 9663676416), clock 30, endpoint 16638626 + 43046721 z. -/
def route49 : Chain :=
  ⟨⟨3735250642, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3735250642 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 3243102 (mod 8388608): B = 3736053586 (mod 9663676416), clock 30, endpoint 149779820 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨3736053586, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3736053586 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 3243111 (mod 8388608): B = 3736063954 (mod 9663676416), clock 30, endpoint 49926746 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨3736063954, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3736063954 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 3243330 (mod 8388608): B = 3736316242 (mod 9663676416), clock 30, endpoint 149790350 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨3736316242, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3736316242 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 3243653 (mod 8388608): B = 3736688338 (mod 9663676416), clock 30, endpoint 449415803 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨3736688338, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3736688338 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 3243877 (mod 8388608): B = 3736946386 (mod 9663676416), clock 30, endpoint 149815613 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨3736946386, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3736946386 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 3244047 (mod 8388608): B = 3737142226 (mod 9663676416), clock 30, endpoint 49941155 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨3737142226, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3737142226 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 3244115 (mod 8388608): B = 3737220562 (mod 9663676416), clock 30, endpoint 16647401 + 43046721 z. -/
def route56 : Chain :=
  ⟨⟨3737220562, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3737220562 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 3244127 (mod 8388608): B = 3737234386 (mod 9663676416), clock 30, endpoint 1348444424 + 3486784401 z. -/
def route57 : Chain :=
  ⟨⟨3737234386, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3737234386 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 3244389 (mod 8388608): B = 3737536210 (mod 9663676416), clock 30, endpoint 49946420 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨3737536210, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3737536210 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 3244857 (mod 8388608): B = 3738075346 (mod 9663676416), clock 30, endpoint 149860874 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨3738075346, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3738075346 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 3245831 (mod 8388608): B = 3739197394 (mod 9663676416), clock 30, endpoint 1349152706 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨3739197394, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3739197394 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 3246042 (mod 8388608): B = 3739440466 (mod 9663676416), clock 30, endpoint 4047721220 + 10460353203 z. -/
def route61 : Chain :=
  ⟨⟨3739440466, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3739440466 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 3246567 (mod 8388608): B = 3740045266 (mod 9663676416), clock 30, endpoint 149939849 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨3740045266, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3740045266 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 3246606 (mod 8388608): B = 3740090194 (mod 9663676416), clock 30, endpoint 149941649 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨3740090194, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3740090194 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 3246674 (mod 8388608): B = 3740168530 (mod 9663676416), clock 30, endpoint 149944790 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨3740168530, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3740168530 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 3247218 (mod 8388608): B = 3740795218 (mod 9663676416), clock 30, endpoint 449909741 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨3740795218, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3740795218 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 3247518 (mod 8388608): B = 3741140818 (mod 9663676416), clock 30, endpoint 149983769 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨3741140818, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741140818 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 3247746 (mod 8388608): B = 3741403474 (mod 9663676416), clock 30, endpoint 149994299 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨3741403474, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741403474 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 3247871 (mod 8388608): B = 3741547474 (mod 9663676416), clock 30, endpoint 450000218 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨3741547474, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741547474 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 3248088 (mod 8388608): B = 3741797458 (mod 9663676416), clock 30, endpoint 150010094 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨3741797458, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741797458 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 3248130 (mod 8388608): B = 3741845842 (mod 9663676416), clock 30, endpoint 450036101 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨3741845842, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741845842 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 3248263 (mod 8388608): B = 3741999058 (mod 9663676416), clock 30, endpoint 1350163586 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨3741999058, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741999058 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 3248572 (mod 8388608): B = 3742355026 (mod 9663676416), clock 30, endpoint 150032447 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨3742355026, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3742355026 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 3248647 (mod 8388608): B = 3742441426 (mod 9663676416), clock 30, endpoint 450107732 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨3742441426, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3742441426 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 3249854 (mod 8388608): B = 3743831890 (mod 9663676416), clock 30, endpoint 50030552 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨3743831890, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3743831890 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 3249939 (mod 8388608): B = 3743929810 (mod 9663676416), clock 30, endpoint 450286742 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨3743929810, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3743929810 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 3249976 (mod 8388608): B = 3743972434 (mod 9663676416), clock 30, endpoint 1350875603 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨3743972434, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3743972434 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 3250317 (mod 8388608): B = 3744365266 (mod 9663676416), clock 30, endpoint 50037680 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨3744365266, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3744365266 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 3250659 (mod 8388608): B = 3744759250 (mod 9663676416), clock 30, endpoint 50042945 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨3744759250, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3744759250 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 3250712 (mod 8388608): B = 3744820306 (mod 9663676416), clock 30, endpoint 450393842 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨3744820306, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3744820306 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 3251026 (mod 8388608): B = 3745182034 (mod 9663676416), clock 30, endpoint 450437348 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨3745182034, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3745182034 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 3251455 (mod 8388608): B = 3745676242 (mod 9663676416), clock 30, endpoint 150165596 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨3745676242, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3745676242 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 3251526 (mod 8388608): B = 3745758034 (mod 9663676416), clock 30, endpoint 50056292 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨3745758034, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3745758034 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 3251866 (mod 8388608): B = 3746149714 (mod 9663676416), clock 30, endpoint 1351661195 + 3486784401 z. -/
def route83 : Chain :=
  ⟨⟨3746149714, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3746149714 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 3253158 (mod 8388608): B = 3747638098 (mod 9663676416), clock 30, endpoint 1352198225 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨3747638098, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3747638098 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 3253160 (mod 8388608): B = 3747640402 (mod 9663676416), clock 30, endpoint 50081447 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨3747640402, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3747640402 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 3253386 (mod 8388608): B = 3747900754 (mod 9663676416), clock 30, endpoint 1352292995 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨3747900754, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3747900754 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 3253507 (mod 8388608): B = 3748040146 (mod 9663676416), clock 30, endpoint 150260366 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨3748040146, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3748040146 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 3254609 (mod 8388608): B = 3749309650 (mod 9663676416), clock 30, endpoint 150311261 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨3749309650, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3749309650 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 3254661 (mod 8388608): B = 3749369554 (mod 9663676416), clock 30, endpoint 150313664 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨3749369554, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3749369554 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 3255163 (mod 8388608): B = 3749947858 (mod 9663676416), clock 30, endpoint 5568032 + 14348907 z. -/
def route90 : Chain :=
  ⟨⟨3749947858, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3749947858 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 3255302 (mod 8388608): B = 3750107986 (mod 9663676416), clock 30, endpoint 50114423 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨3750107986, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750107986 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 3255594 (mod 8388608): B = 3750444370 (mod 9663676416), clock 30, endpoint 451070255 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨3750444370, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750444370 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 3255603 (mod 8388608): B = 3750454738 (mod 9663676416), clock 30, endpoint 1353214505 + 3486784401 z. -/
def route93 : Chain :=
  ⟨⟨3750454738, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750454738 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 3255635 (mod 8388608): B = 3750491602 (mod 9663676416), clock 30, endpoint 150358646 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨3750491602, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750491602 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 3255637 (mod 8388608): B = 3750493906 (mod 9663676416), clock 30, endpoint 50119580 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨3750493906, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750493906 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 3255719 (mod 8388608): B = 3750588370 (mod 9663676416), clock 30, endpoint 150362525 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨3750588370, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750588370 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 3255749 (mod 8388608): B = 3750622930 (mod 9663676416), clock 30, endpoint 150363911 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨3750622930, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750622930 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 3255871 (mod 8388608): B = 3750763474 (mod 9663676416), clock 30, endpoint 150369545 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨3750763474, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750763474 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 3256050 (mod 8388608): B = 3750969682 (mod 9663676416), clock 30, endpoint 451133435 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨3750969682, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750969682 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 3256663 (mod 8388608): B = 3751675858 (mod 9663676416), clock 30, endpoint 50135375 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨3751675858, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3751675858 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 3257080 (mod 8388608): B = 3752156242 (mod 9663676416), clock 30, endpoint 1353828431 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨3752156242, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3752156242 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 3257239 (mod 8388608): B = 3752339410 (mod 9663676416), clock 30, endpoint 150432725 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨3752339410, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3752339410 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 3257720 (mod 8388608): B = 3752893522 (mod 9663676416), clock 30, endpoint 50151647 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨3752893522, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3752893522 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 3258031 (mod 8388608): B = 3753251794 (mod 9663676416), clock 30, endpoint 50156435 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨3753251794, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3753251794 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 3259143 (mod 8388608): B = 3754532818 (mod 9663676416), clock 30, endpoint 451561979 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨3754532818, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3754532818 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 3259299 (mod 8388608): B = 3754712530 (mod 9663676416), clock 30, endpoint 50175956 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨3754712530, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3754712530 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 3259635 (mod 8388608): B = 3755099602 (mod 9663676416), clock 30, endpoint 451630145 + 1162261467 z. -/
def route107 : Chain :=
  ⟨⟨3755099602, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3755099602 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 3260563 (mod 8388608): B = 3756168658 (mod 9663676416), clock 30, endpoint 50195414 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨3756168658, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3756168658 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 3260753 (mod 8388608): B = 3756387538 (mod 9663676416), clock 30, endpoint 50198339 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨3756387538, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3756387538 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 3260913 (mod 8388608): B = 3756571858 (mod 9663676416), clock 30, endpoint 1355421644 + 3486784401 z. -/
def route110 : Chain :=
  ⟨⟨3756571858, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3756571858 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 3261679 (mod 8388608): B = 3757454290 (mod 9663676416), clock 30, endpoint 50212595 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨3757454290, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3757454290 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 3261779 (mod 8388608): B = 3757569490 (mod 9663676416), clock 30, endpoint 50214134 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨3757569490, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3757569490 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 3262021 (mod 8388608): B = 3757848274 (mod 9663676416), clock 30, endpoint 50217860 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨3757848274, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3757848274 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 3262318 (mod 8388608): B = 3758190418 (mod 9663676416), clock 30, endpoint 452001881 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨3758190418, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3758190418 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 3262506 (mod 8388608): B = 3758406994 (mod 9663676416), clock 30, endpoint 150675977 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨3758406994, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3758406994 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 3262622 (mod 8388608): B = 3758540626 (mod 9663676416), clock 30, endpoint 452044001 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨3758540626, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3758540626 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 3262758 (mod 8388608): B = 3758697298 (mod 9663676416), clock 30, endpoint 452062844 + 1162261467 z. -/
def route117 : Chain :=
  ⟨⟨3758697298, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3758697298 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 3262936 (mod 8388608): B = 3758902354 (mod 9663676416), clock 30, endpoint 452087507 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨3758902354, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3758902354 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 3263122 (mod 8388608): B = 3759116626 (mod 9663676416), clock 30, endpoint 150704426 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨3759116626, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3759116626 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 3263223 (mod 8388608): B = 3759232978 (mod 9663676416), clock 30, endpoint 50236364 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨3759232978, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3759232978 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 3263646 (mod 8388608): B = 3759720274 (mod 9663676416), clock 30, endpoint 150728627 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨3759720274, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3759720274 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 3263795 (mod 8388608): B = 3759891922 (mod 9663676416), clock 30, endpoint 452206523 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨3759891922, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3759891922 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 3263844 (mod 8388608): B = 3759948370 (mod 9663676416), clock 30, endpoint 150737771 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨3759948370, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3759948370 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 3264249 (mod 8388608): B = 3760414930 (mod 9663676416), clock 30, endpoint 50252159 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨3760414930, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3760414930 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 3264379 (mod 8388608): B = 3760564690 (mod 9663676416), clock 30, endpoint 150762485 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨3760564690, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3760564690 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 3264414 (mod 8388608): B = 3760605010 (mod 9663676416), clock 30, endpoint 150764096 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨3760605010, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3760605010 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 3264895 (mod 8388608): B = 3761159122 (mod 9663676416), clock 30, endpoint 50262104 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨3761159122, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3761159122 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 3264935 (mod 8388608): B = 3761205202 (mod 9663676416), clock 30, endpoint 452364473 + 1162261467 z. -/
def route128 : Chain :=
  ⟨⟨3761205202, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3761205202 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 3265208 (mod 8388608): B = 3761519698 (mod 9663676416), clock 30, endpoint 452402297 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨3761519698, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3761519698 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 3265424 (mod 8388608): B = 3761768530 (mod 9663676416), clock 30, endpoint 452432225 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨3761768530, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3761768530 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 3266086 (mod 8388608): B = 3762531154 (mod 9663676416), clock 30, endpoint 150841316 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨3762531154, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3762531154 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 3266516 (mod 8388608): B = 3763026514 (mod 9663676416), clock 30, endpoint 452583524 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨3763026514, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3763026514 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 3267173 (mod 8388608): B = 3763783378 (mod 9663676416), clock 30, endpoint 1358023664 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨3763783378, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3763783378 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 3268282 (mod 8388608): B = 3765060946 (mod 9663676416), clock 30, endpoint 452828207 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨3765060946, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3765060946 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 3268341 (mod 8388608): B = 3765128914 (mod 9663676416), clock 30, endpoint 150945464 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨3765128914, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3765128914 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 3268475 (mod 8388608): B = 3765283282 (mod 9663676416), clock 30, endpoint 50317220 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨3765283282, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3765283282 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 3268610 (mod 8388608): B = 3765438802 (mod 9663676416), clock 30, endpoint 1358620958 + 3486784401 z. -/
def route137 : Chain :=
  ⟨⟨3765438802, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3765438802 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 3268885 (mod 8388608): B = 3765755602 (mod 9663676416), clock 30, endpoint 50323529 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨3765755602, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3765755602 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 3269243 (mod 8388608): B = 3766168018 (mod 9663676416), clock 30, endpoint 5592116 + 14348907 z. -/
def route139 : Chain :=
  ⟨⟨3766168018, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3766168018 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 3269681 (mod 8388608): B = 3766672594 (mod 9663676416), clock 30, endpoint 151007348 + 387420489 z. -/
def route140 : Chain :=
  ⟨⟨3766672594, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3766672594 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 3269959 (mod 8388608): B = 3766992850 (mod 9663676416), clock 30, endpoint 4077545042 + 10460353203 z. -/
def route141 : Chain :=
  ⟨⟨3766992850, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3766992850 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 3270479 (mod 8388608): B = 3767591890 (mod 9663676416), clock 30, endpoint 151044203 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨3767591890, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3767591890 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 3270555 (mod 8388608): B = 3767679442 (mod 9663676416), clock 30, endpoint 151047713 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨3767679442, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3767679442 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 3271171 (mod 8388608): B = 3768389074 (mod 9663676416), clock 30, endpoint 151076162 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨3768389074, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3768389074 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 3271272 (mod 8388608): B = 3768505426 (mod 9663676416), clock 30, endpoint 1359727436 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨3768505426, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3768505426 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 3271429 (mod 8388608): B = 3768686290 (mod 9663676416), clock 30, endpoint 151088078 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨3768686290, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3768686290 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 3271502 (mod 8388608): B = 3768770386 (mod 9663676416), clock 30, endpoint 453274346 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨3768770386, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3768770386 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 3271675 (mod 8388608): B = 3768969682 (mod 9663676416), clock 30, endpoint 16788827 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨3768969682, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3768969682 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 3271883 (mod 8388608): B = 3769209298 (mod 9663676416), clock 30, endpoint 151109045 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨3769209298, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3769209298 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 3272037 (mod 8388608): B = 3769386706 (mod 9663676416), clock 30, endpoint 151116158 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨3769386706, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3769386706 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 3272338 (mod 8388608): B = 3769733458 (mod 9663676416), clock 30, endpoint 453390176 + 1162261467 z. -/
def route151 : Chain :=
  ⟨⟨3769733458, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3769733458 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 3272495 (mod 8388608): B = 3769914322 (mod 9663676416), clock 30, endpoint 50379104 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨3769914322, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3769914322 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 3272595 (mod 8388608): B = 3770029522 (mod 9663676416), clock 30, endpoint 453425789 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨3770029522, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3770029522 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 3272722 (mod 8388608): B = 3770175826 (mod 9663676416), clock 30, endpoint 1360330139 + 3486784401 z. -/
def route154 : Chain :=
  ⟨⟨3770175826, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3770175826 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 3272756 (mod 8388608): B = 3770214994 (mod 9663676416), clock 30, endpoint 453448091 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨3770214994, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3770214994 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 3273170 (mod 8388608): B = 3770691922 (mod 9663676416), clock 30, endpoint 151168484 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨3770691922, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3770691922 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 3273545 (mod 8388608): B = 3771123922 (mod 9663676416), clock 30, endpoint 50395268 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨3771123922, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3771123922 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 3273607 (mod 8388608): B = 3771195346 (mod 9663676416), clock 30, endpoint 453566000 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨3771195346, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3771195346 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 3273747 (mod 8388608): B = 3771356626 (mod 9663676416), clock 30, endpoint 151195133 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨3771356626, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3771356626 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 3273895 (mod 8388608): B = 3771527122 (mod 9663676416), clock 30, endpoint 1360817705 + 3486784401 z. -/
def route160 : Chain :=
  ⟨⟨3771527122, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3771527122 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 3274533 (mod 8388608): B = 3772262098 (mod 9663676416), clock 30, endpoint 50410478 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨3772262098, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3772262098 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 3275117 (mod 8388608): B = 3772934866 (mod 9663676416), clock 30, endpoint 50419469 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨3772934866, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3772934866 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 3275287 (mod 8388608): B = 3773130706 (mod 9663676416), clock 30, endpoint 453798767 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨3773130706, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3773130706 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 3275435 (mod 8388608): B = 3773301202 (mod 9663676416), clock 30, endpoint 151273091 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨3773301202, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3773301202 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 3275711 (mod 8388608): B = 3773619154 (mod 9663676416), clock 30, endpoint 50428613 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨3773619154, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3773619154 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 3275823 (mod 8388608): B = 3773748178 (mod 9663676416), clock 30, endpoint 12254571830 + 31381059609 z. -/
def route166 : Chain :=
  ⟨⟨3773748178, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3773748178 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 3276134 (mod 8388608): B = 3774106450 (mod 9663676416), clock 30, endpoint 151305374 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨3774106450, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3774106450 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 3277079 (mod 8388608): B = 3775195090 (mod 9663676416), clock 30, endpoint 50449673 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨3775195090, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3775195090 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 3277145 (mod 8388608): B = 3775271122 (mod 9663676416), clock 30, endpoint 151352066 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨3775271122, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3775271122 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 3277625 (mod 8388608): B = 3775824082 (mod 9663676416), clock 30, endpoint 50458079 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨3775824082, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3775824082 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 3277822 (mod 8388608): B = 3776051026 (mod 9663676416), clock 30, endpoint 1362449990 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨3776051026, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3776051026 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 3277829 (mod 8388608): B = 3776059090 (mod 9663676416), clock 30, endpoint 151383656 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨3776059090, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3776059090 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 3278730 (mod 8388608): B = 3777097042 (mod 9663676416), clock 30, endpoint 454275803 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨3777097042, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3777097042 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 3278938 (mod 8388608): B = 3777336658 (mod 9663676416), clock 30, endpoint 454304621 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨3777336658, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3777336658 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 3279182 (mod 8388608): B = 3777617746 (mod 9663676416), clock 30, endpoint 151446143 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨3777617746, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3777617746 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 3279784 (mod 8388608): B = 3778311250 (mod 9663676416), clock 30, endpoint 50491316 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨3778311250, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3778311250 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 3279904 (mod 8388608): B = 3778449490 (mod 9663676416), clock 30, endpoint 151479488 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨3778449490, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3778449490 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 3280126 (mod 8388608): B = 3778705234 (mod 9663676416), clock 30, endpoint 50496581 + 129140163 z. -/
def route178 : Chain :=
  ⟨⟨3778705234, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3778705234 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 3280478 (mod 8388608): B = 3779110738 (mod 9663676416), clock 30, endpoint 454517993 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨3779110738, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3779110738 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 3280600 (mod 8388608): B = 3779251282 (mod 9663676416), clock 30, endpoint 454534895 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨3779251282, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3779251282 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 3281480 (mod 8388608): B = 3780265042 (mod 9663676416), clock 30, endpoint 50517425 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨3780265042, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3780265042 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 3282055 (mod 8388608): B = 3780927442 (mod 9663676416), clock 30, endpoint 151578830 + 387420489 z. -/
def route182 : Chain :=
  ⟨⟨3780927442, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3780927442 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 3282542 (mod 8388608): B = 3781488466 (mod 9663676416), clock 30, endpoint 12279707021 + 31381059609 z. -/
def route183 : Chain :=
  ⟨⟨3781488466, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3781488466 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 3282967 (mod 8388608): B = 3781978066 (mod 9663676416), clock 30, endpoint 151620950 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨3781978066, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3781978066 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 3283062 (mod 8388608): B = 3782087506 (mod 9663676416), clock 30, endpoint 454876013 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨3782087506, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782087506 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 3283098 (mod 8388608): B = 3782128978 (mod 9663676416), clock 30, endpoint 454880999 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨3782128978, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782128978 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 3283136 (mod 8388608): B = 3782172754 (mod 9663676416), clock 30, endpoint 454886264 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨3782172754, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782172754 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 3283158 (mod 8388608): B = 3782198098 (mod 9663676416), clock 30, endpoint 454889312 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨3782198098, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782198098 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 3283378 (mod 8388608): B = 3782451538 (mod 9663676416), clock 30, endpoint 1364759381 + 3486784401 z. -/
def route189 : Chain :=
  ⟨⟨3782451538, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782451538 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 3283668 (mod 8388608): B = 3782785618 (mod 9663676416), clock 30, endpoint 454959974 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨3782785618, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3782785618 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 3283924 (mod 8388608): B = 3783080530 (mod 9663676416), clock 30, endpoint 151665149 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨3783080530, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3783080530 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 3284088 (mod 8388608): B = 3783269458 (mod 9663676416), clock 30, endpoint 455018168 + 1162261467 z. -/
def route192 : Chain :=
  ⟨⟨3783269458, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3783269458 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 3284423 (mod 8388608): B = 3783655378 (mod 9663676416), clock 30, endpoint 4095581231 + 10460353203 z. -/
def route193 : Chain :=
  ⟨⟨3783655378, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3783655378 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 3284429 (mod 8388608): B = 3783662290 (mod 9663676416), clock 30, endpoint 16854275 + 43046721 z. -/
def route194 : Chain :=
  ⟨⟨3783662290, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3783662290 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 3284482 (mod 8388608): B = 3783723346 (mod 9663676416), clock 30, endpoint 50563640 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨3783723346, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3783723346 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 3285002 (mod 8388608): B = 3784322386 (mod 9663676416), clock 30, endpoint 1365434408 + 3486784401 z. -/
def route196 : Chain :=
  ⟨⟨3784322386, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3784322386 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 3285013 (mod 8388608): B = 3784335058 (mod 9663676416), clock 30, endpoint 16857272 + 43046721 z. -/
def route197 : Chain :=
  ⟨⟨3784335058, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3784335058 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 3286022 (mod 8388608): B = 3785497426 (mod 9663676416), clock 30, endpoint 151762043 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨3785497426, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3785497426 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 3286389 (mod 8388608): B = 3785920210 (mod 9663676416), clock 30, endpoint 50592998 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨3785920210, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3785920210 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 3286402 (mod 8388608): B = 3785935186 (mod 9663676416), clock 30, endpoint 1366016327 + 3486784401 z. -/
def route200 : Chain :=
  ⟨⟨3785935186, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3785935186 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 3286579 (mod 8388608): B = 3786139090 (mod 9663676416), clock 30, endpoint 455363300 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨3786139090, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3786139090 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 3286617 (mod 8388608): B = 3786182866 (mod 9663676416), clock 30, endpoint 50596508 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨3786182866, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3786182866 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 3286699 (mod 8388608): B = 3786277330 (mod 9663676416), clock 30, endpoint 151793309 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨3786277330, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3786277330 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 3286889 (mod 8388608): B = 3786496210 (mod 9663676416), clock 30, endpoint 151802084 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨3786496210, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3786496210 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 3287269 (mod 8388608): B = 3786933970 (mod 9663676416), clock 30, endpoint 151819634 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨3786933970, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3786933970 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 3287790 (mod 8388608): B = 3787534162 (mod 9663676416), clock 30, endpoint 455531087 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨3787534162, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3787534162 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 3287902 (mod 8388608): B = 3787663186 (mod 9663676416), clock 30, endpoint 50616290 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨3787663186, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3787663186 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 3287904 (mod 8388608): B = 3787665490 (mod 9663676416), clock 30, endpoint 455546882 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨3787665490, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3787665490 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 3287983 (mod 8388608): B = 3787756498 (mod 9663676416), clock 30, endpoint 151852610 + 387420489 z. -/
def route209 : Chain :=
  ⟨⟨3787756498, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3787756498 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 3288046 (mod 8388608): B = 3787829074 (mod 9663676416), clock 30, endpoint 455566556 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨3787829074, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3787829074 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 3288355 (mod 8388608): B = 3788185042 (mod 9663676416), clock 30, endpoint 455609369 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨3788185042, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3788185042 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 3288377 (mod 8388608): B = 3788210386 (mod 9663676416), clock 30, endpoint 151870808 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨3788210386, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3788210386 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 3288755 (mod 8388608): B = 3788645842 (mod 9663676416), clock 30, endpoint 455664791 + 1162261467 z. -/
def route213 : Chain :=
  ⟨⟨3788645842, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3788645842 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 3289103 (mod 8388608): B = 3789046738 (mod 9663676416), clock 30, endpoint 16878260 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨3789046738, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3789046738 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 3289135 (mod 8388608): B = 3789083602 (mod 9663676416), clock 30, endpoint 455717441 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨3789083602, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3789083602 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 3289192 (mod 8388608): B = 3789149266 (mod 9663676416), clock 30, endpoint 151908446 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨3789149266, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3789149266 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 3289234 (mod 8388608): B = 3789197650 (mod 9663676416), clock 30, endpoint 455731157 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨3789197650, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3789197650 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 3289528 (mod 8388608): B = 3789536338 (mod 9663676416), clock 30, endpoint 455771891 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨3789536338, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3789536338 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 3289534 (mod 8388608): B = 3789543250 (mod 9663676416), clock 30, endpoint 151924241 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨3789543250, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3789543250 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 3289591 (mod 8388608): B = 3789608914 (mod 9663676416), clock 30, endpoint 455780621 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨3789608914, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3789608914 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 3289757 (mod 8388608): B = 3789800146 (mod 9663676416), clock 30, endpoint 50644847 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨3789800146, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3789800146 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 3290370 (mod 8388608): B = 3790506322 (mod 9663676416), clock 30, endpoint 151962851 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨3790506322, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3790506322 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 3290389 (mod 8388608): B = 3790528210 (mod 9663676416), clock 30, endpoint 455891186 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨3790528210, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3790528210 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 3290579 (mod 8388608): B = 3790747090 (mod 9663676416), clock 30, endpoint 455917511 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨3790747090, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3790747090 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 3290712 (mod 8388608): B = 3790900306 (mod 9663676416), clock 30, endpoint 151978646 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨3790900306, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3790900306 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 3290793 (mod 8388608): B = 3790993618 (mod 9663676416), clock 30, endpoint 151982387 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨3790993618, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3790993618 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 3290927 (mod 8388608): B = 3791147986 (mod 9663676416), clock 30, endpoint 16887620 + 43046721 z. -/
def route227 : Chain :=
  ⟨⟨3791147986, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3791147986 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 3291327 (mod 8388608): B = 3791608786 (mod 9663676416), clock 30, endpoint 152007050 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨3791608786, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3791608786 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 3291391 (mod 8388608): B = 3791682514 (mod 9663676416), clock 30, endpoint 50670002 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨3791682514, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3791682514 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 3291961 (mod 8388608): B = 3792339154 (mod 9663676416), clock 30, endpoint 50678777 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨3792339154, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3792339154 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 3292011 (mod 8388608): B = 3792396754 (mod 9663676416), clock 30, endpoint 152038640 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨3792396754, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3792396754 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 3292415 (mod 8388608): B = 3792862162 (mod 9663676416), clock 30, endpoint 1368515675 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨3792862162, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3792862162 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 3292510 (mod 8388608): B = 3792971602 (mod 9663676416), clock 30, endpoint 4105665488 + 10460353203 z. -/
def route233 : Chain :=
  ⟨⟨3792971602, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3792971602 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 3292517 (mod 8388608): B = 3792979666 (mod 9663676416), clock 30, endpoint 456186026 + 1162261467 z. -/
def route234 : Chain :=
  ⟨⟨3792979666, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3792979666 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 3292559 (mod 8388608): B = 3793028050 (mod 9663676416), clock 30, endpoint 152063948 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨3793028050, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793028050 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 3292581 (mod 8388608): B = 3793053394 (mod 9663676416), clock 30, endpoint 152064965 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨3793053394, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793053394 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 3292719 (mod 8388608): B = 3793212370 (mod 9663676416), clock 30, endpoint 1368642035 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨3793212370, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793212370 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 3292840 (mod 8388608): B = 3793351762 (mod 9663676416), clock 30, endpoint 152076926 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨3793351762, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793351762 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 3292845 (mod 8388608): B = 3793357522 (mod 9663676416), clock 30, endpoint 152077157 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨3793357522, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793357522 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 3292878 (mod 8388608): B = 3793395538 (mod 9663676416), clock 30, endpoint 152078681 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨3793395538, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793395538 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 3292911 (mod 8388608): B = 3793433554 (mod 9663676416), clock 30, endpoint 50693402 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨3793433554, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793433554 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 3292977 (mod 8388608): B = 3793509586 (mod 9663676416), clock 30, endpoint 152083253 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨3793509586, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793509586 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 3293654 (mod 8388608): B = 3794289490 (mod 9663676416), clock 30, endpoint 1369030673 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨3794289490, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3794289490 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 3293671 (mod 8388608): B = 3794309074 (mod 9663676416), clock 30, endpoint 50705102 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨3794309074, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3794309074 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 3294258 (mod 8388608): B = 3794985298 (mod 9663676416), clock 30, endpoint 456427244 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨3794985298, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3794985298 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 3294594 (mod 8388608): B = 3795372370 (mod 9663676416), clock 30, endpoint 1369421390 + 3486784401 z. -/
def route246 : Chain :=
  ⟨⟨3795372370, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3795372370 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 3294968 (mod 8388608): B = 3795803218 (mod 9663676416), clock 30, endpoint 152175206 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨3795803218, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3795803218 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 3294975 (mod 8388608): B = 3795811282 (mod 9663676416), clock 30, endpoint 152175530 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨3795811282, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3795811282 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 3295090 (mod 8388608): B = 3795943762 (mod 9663676416), clock 30, endpoint 152180840 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨3795943762, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3795943762 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 3295191 (mod 8388608): B = 3796060114 (mod 9663676416), clock 30, endpoint 1369669538 + 3486784401 z. -/
def route250 : Chain :=
  ⟨⟨3796060114, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3796060114 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 3295367 (mod 8388608): B = 3796262866 (mod 9663676416), clock 30, endpoint 456580901 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨3796262866, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3796262866 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 3295398 (mod 8388608): B = 3796298578 (mod 9663676416), clock 30, endpoint 456585194 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨3796298578, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3796298578 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 3295470 (mod 8388608): B = 3796381522 (mod 9663676416), clock 30, endpoint 152198390 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨3796381522, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3796381522 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 3295612 (mod 8388608): B = 3796545106 (mod 9663676416), clock 30, endpoint 152204948 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨3796545106, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3796545106 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 3295626 (mod 8388608): B = 3796561234 (mod 9663676416), clock 30, endpoint 456616784 + 1162261467 z. -/
def route255 : Chain :=
  ⟨⟨3796561234, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3796561234 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 3295715 (mod 8388608): B = 3796663762 (mod 9663676416), clock 30, endpoint 16912190 + 43046721 z. -/
def route256 : Chain :=
  ⟨⟨3796663762, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3796663762 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 3296057 (mod 8388608): B = 3797057746 (mod 9663676416), clock 30, endpoint 16913945 + 43046721 z. -/
def route257 : Chain :=
  ⟨⟨3797057746, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3797057746 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 3296310 (mod 8388608): B = 3797349202 (mod 9663676416), clock 30, endpoint 456711554 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨3797349202, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3797349202 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 3296314 (mod 8388608): B = 3797353810 (mod 9663676416), clock 30, endpoint 1370136320 + 3486784401 z. -/
def route259 : Chain :=
  ⟨⟨3797353810, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3797353810 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 3296899 (mod 8388608): B = 3798027730 (mod 9663676416), clock 30, endpoint 152264387 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨3798027730, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3798027730 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 3297701 (mod 8388608): B = 3798951634 (mod 9663676416), clock 30, endpoint 456904280 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨3798951634, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3798951634 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 3297843 (mod 8388608): B = 3799115218 (mod 9663676416), clock 30, endpoint 456923954 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨3799115218, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3799115218 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 3298952 (mod 8388608): B = 3800392786 (mod 9663676416), clock 30, endpoint 457077608 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨3800392786, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3800392786 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 3298968 (mod 8388608): B = 3800411218 (mod 9663676416), clock 30, endpoint 457079825 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨3800411218, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3800411218 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 3298979 (mod 8388608): B = 3800423890 (mod 9663676416), clock 30, endpoint 152360453 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨3800423890, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3800423890 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 3299058 (mod 8388608): B = 3800514898 (mod 9663676416), clock 30, endpoint 12341491958 + 31381059609 z. -/
def route266 : Chain :=
  ⟨⟨3800514898, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3800514898 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 3299158 (mod 8388608): B = 3800630098 (mod 9663676416), clock 30, endpoint 457106150 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨3800630098, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3800630098 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 3299482 (mod 8388608): B = 3801003346 (mod 9663676416), clock 30, endpoint 1371453122 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨3801003346, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3801003346 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 3299520 (mod 8388608): B = 3801047122 (mod 9663676416), clock 30, endpoint 1371468917 + 3486784401 z. -/
def route269 : Chain :=
  ⟨⟨3801047122, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3801047122 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 3299766 (mod 8388608): B = 3801330514 (mod 9663676416), clock 30, endpoint 457190390 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨3801330514, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3801330514 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 3300998 (mod 8388608): B = 3802749778 (mod 9663676416), clock 30, endpoint 50817899 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨3802749778, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3802749778 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 3301224 (mod 8388608): B = 3803010130 (mod 9663676416), clock 30, endpoint 1372177199 + 3486784401 z. -/
def route272 : Chain :=
  ⟨⟨3803010130, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3803010130 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 3301871 (mod 8388608): B = 3803755474 (mod 9663676416), clock 30, endpoint 16943780 + 43046721 z. -/
def route273 : Chain :=
  ⟨⟨3803755474, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3803755474 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 3302143 (mod 8388608): B = 3804068818 (mod 9663676416), clock 30, endpoint 152506577 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨3804068818, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3804068818 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 3302231 (mod 8388608): B = 3804170194 (mod 9663676416), clock 30, endpoint 457531922 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨3804170194, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3804170194 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 3302335 (mod 8388608): B = 3804290002 (mod 9663676416), clock 30, endpoint 50838482 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨3804290002, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3804290002 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 3302447 (mod 8388608): B = 3804419026 (mod 9663676416), clock 30, endpoint 152520617 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨3804419026, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3804419026 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 3302721 (mod 8388608): B = 3804734674 (mod 9663676416), clock 30, endpoint 152533271 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨3804734674, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3804734674 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 3303050 (mod 8388608): B = 3805113682 (mod 9663676416), clock 30, endpoint 50849489 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨3805113682, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3805113682 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 3303339 (mod 8388608): B = 3805446610 (mod 9663676416), clock 30, endpoint 16951313 + 43046721 z. -/
def route280 : Chain :=
  ⟨⟨3805446610, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3805446610 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 3303447 (mod 8388608): B = 3805571026 (mod 9663676416), clock 30, endpoint 457700402 + 1162261467 z. -/
def route281 : Chain :=
  ⟨⟨3805571026, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3805571026 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 3303557 (mod 8388608): B = 3805697746 (mod 9663676416), clock 30, endpoint 152571881 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨3805697746, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3805697746 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 3303751 (mod 8388608): B = 3805921234 (mod 9663676416), clock 30, endpoint 457742522 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨3805921234, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3805921234 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 3303774 (mod 8388608): B = 3805947730 (mod 9663676416), clock 30, endpoint 457745708 + 1162261467 z. -/
def route284 : Chain :=
  ⟨⟨3805947730, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3805947730 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 3304089 (mod 8388608): B = 3806310610 (mod 9663676416), clock 30, endpoint 152596451 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨3806310610, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3806310610 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 3304631 (mod 8388608): B = 3806934994 (mod 9663676416), clock 30, endpoint 12362340062 + 31381059609 z. -/
def route286 : Chain :=
  ⟨⟨3806934994, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3806934994 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 3305305 (mod 8388608): B = 3807711442 (mod 9663676416), clock 30, endpoint 152652611 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨3807711442, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3807711442 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 3305391 (mod 8388608): B = 3807810514 (mod 9663676416), clock 30, endpoint 16961843 + 43046721 z. -/
def route288 : Chain :=
  ⟨⟨3807810514, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3807810514 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 3306463 (mod 8388608): B = 3809045458 (mod 9663676416), clock 30, endpoint 50902031 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨3809045458, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3809045458 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 3306951 (mod 8388608): B = 3809607634 (mod 9663676416), clock 30, endpoint 458185889 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨3809607634, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3809607634 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 3307237 (mod 8388608): B = 3809937106 (mod 9663676416), clock 30, endpoint 50913947 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨3809937106, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3809937106 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 3307359 (mod 8388608): B = 3810077650 (mod 9663676416), clock 30, endpoint 458242418 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨3810077650, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3810077650 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 3308933 (mod 8388608): B = 3811890898 (mod 9663676416), clock 30, endpoint 50940056 + 129140163 z. -/
def route293 : Chain :=
  ⟨⟨3811890898, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3811890898 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 3308936 (mod 8388608): B = 3811894354 (mod 9663676416), clock 30, endpoint 1375382744 + 3486784401 z. -/
def route294 : Chain :=
  ⟨⟨3811894354, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3811894354 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 3309159 (mod 8388608): B = 3812151250 (mod 9663676416), clock 30, endpoint 1375475438 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨3812151250, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3812151250 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 3309895 (mod 8388608): B = 3812999122 (mod 9663676416), clock 30, endpoint 152864597 + 387420489 z. -/
def route296 : Chain :=
  ⟨⟨3812999122, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3812999122 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 3309997 (mod 8388608): B = 3813116626 (mod 9663676416), clock 30, endpoint 50956436 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨3813116626, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3813116626 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 3309999 (mod 8388608): B = 3813118930 (mod 9663676416), clock 30, endpoint 4127473766 + 10460353203 z. -/
def route298 : Chain :=
  ⟨⟨3813118930, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3813118930 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 3310029 (mod 8388608): B = 3813153490 (mod 9663676416), clock 30, endpoint 458612354 + 1162261467 z. -/
def route299 : Chain :=
  ⟨⟨3813153490, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3813153490 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 3310534 (mod 8388608): B = 3813735250 (mod 9663676416), clock 30, endpoint 152894108 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨3813735250, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3813735250 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 3310543 (mod 8388608): B = 3813745618 (mod 9663676416), clock 30, endpoint 50964842 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨3813745618, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3813745618 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 3310846 (mod 8388608): B = 3814094674 (mod 9663676416), clock 30, endpoint 152908517 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨3814094674, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3814094674 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 3310958 (mod 8388608): B = 3814223698 (mod 9663676416), clock 30, endpoint 1376223203 + 3486784401 z. -/
def route303 : Chain :=
  ⟨⟨3814223698, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3814223698 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 3311096 (mod 8388608): B = 3814382674 (mod 9663676416), clock 30, endpoint 458760188 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨3814382674, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3814382674 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 3311227 (mod 8388608): B = 3814533586 (mod 9663676416), clock 30, endpoint 50975372 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨3814533586, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3814533586 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 3311682 (mod 8388608): B = 3815057746 (mod 9663676416), clock 30, endpoint 152947127 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨3815057746, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3815057746 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 3311758 (mod 8388608): B = 3815145298 (mod 9663676416), clock 30, endpoint 152950637 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨3815145298, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3815145298 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 3312370 (mod 8388608): B = 3815850322 (mod 9663676416), clock 30, endpoint 458936705 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨3815850322, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3815850322 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 3312435 (mod 8388608): B = 3815925202 (mod 9663676416), clock 30, endpoint 1376837129 + 3486784401 z. -/
def route309 : Chain :=
  ⟨⟨3815925202, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3815925202 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 3312472 (mod 8388608): B = 3815967826 (mod 9663676416), clock 30, endpoint 152983613 + 387420489 z. -/
def route310 : Chain :=
  ⟨⟨3815967826, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3815967826 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 3312856 (mod 8388608): B = 3816410194 (mod 9663676416), clock 30, endpoint 459004040 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨3816410194, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3816410194 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 3313158 (mod 8388608): B = 3816758098 (mod 9663676416), clock 30, endpoint 51005099 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨3816758098, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3816758098 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 3313278 (mod 8388608): B = 3816896338 (mod 9663676416), clock 30, endpoint 153020837 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨3816896338, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3816896338 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 3313303 (mod 8388608): B = 3816925138 (mod 9663676416), clock 30, endpoint 51007331 + 129140163 z. -/
def route314 : Chain :=
  ⟨⟨3816925138, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3816925138 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 3313447 (mod 8388608): B = 3817091026 (mod 9663676416), clock 30, endpoint 459085925 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨3817091026, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3817091026 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 3313556 (mod 8388608): B = 3817216594 (mod 9663676416), clock 30, endpoint 459101027 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨3817216594, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3817216594 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 3314023 (mod 8388608): B = 3817754578 (mod 9663676416), clock 30, endpoint 153055244 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨3817754578, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3817754578 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 3315013 (mod 8388608): B = 3818895058 (mod 9663676416), clock 30, endpoint 51033656 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨3818895058, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3818895058 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 3315126 (mod 8388608): B = 3819025234 (mod 9663676416), clock 30, endpoint 459318554 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨3819025234, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3819025234 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 3315352 (mod 8388608): B = 3819285586 (mod 9663676416), clock 30, endpoint 1378049600 + 3486784401 z. -/
def route320 : Chain :=
  ⟨⟨3819285586, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3819285586 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 3315542 (mod 8388608): B = 3819504466 (mod 9663676416), clock 30, endpoint 1378128575 + 3486784401 z. -/
def route321 : Chain :=
  ⟨⟨3819504466, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3819504466 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 3315954 (mod 8388608): B = 3819979090 (mod 9663676416), clock 30, endpoint 1378299827 + 3486784401 z. -/
def route322 : Chain :=
  ⟨⟨3819979090, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3819979090 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 3316106 (mod 8388608): B = 3820154194 (mod 9663676416), clock 30, endpoint 1378363007 + 3486784401 z. -/
def route323 : Chain :=
  ⟨⟨3820154194, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3820154194 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 3316248 (mod 8388608): B = 3820317778 (mod 9663676416), clock 30, endpoint 1378422029 + 3486784401 z. -/
def route324 : Chain :=
  ⟨⟨3820317778, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3820317778 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 3316435 (mod 8388608): B = 3820533202 (mod 9663676416), clock 30, endpoint 17018516 + 43046721 z. -/
def route325 : Chain :=
  ⟨⟨3820533202, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3820533202 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 3316683 (mod 8388608): B = 3820818898 (mod 9663676416), clock 30, endpoint 153178094 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨3820818898, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3820818898 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 3317056 (mod 8388608): B = 3821248594 (mod 9663676416), clock 30, endpoint 1378757882 + 3486784401 z. -/
def route327 : Chain :=
  ⟨⟨3821248594, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3821248594 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 3317139 (mod 8388608): B = 3821344210 (mod 9663676416), clock 30, endpoint 153199154 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨3821344210, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3821344210 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 3317172 (mod 8388608): B = 3821382226 (mod 9663676416), clock 30, endpoint 51066893 + 129140163 z. -/
def route329 : Chain :=
  ⟨⟨3821382226, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3821382226 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 3317497 (mod 8388608): B = 3821756626 (mod 9663676416), clock 30, endpoint 51071897 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨3821756626, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3821756626 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 3317595 (mod 8388608): B = 3821869522 (mod 9663676416), clock 30, endpoint 153220214 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨3821869522, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3821869522 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 3317709 (mod 8388608): B = 3822000850 (mod 9663676416), clock 30, endpoint 153225479 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨3822000850, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3822000850 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 3317970 (mod 8388608): B = 3822301522 (mod 9663676416), clock 30, endpoint 51079178 + 129140163 z. -/
def route333 : Chain :=
  ⟨⟨3822301522, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3822301522 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 3318046 (mod 8388608): B = 3822389074 (mod 9663676416), clock 30, endpoint 51080348 + 129140163 z. -/
def route334 : Chain :=
  ⟨⟨3822389074, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3822389074 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 3318408 (mod 8388608): B = 3822806098 (mod 9663676416), clock 30, endpoint 1379319848 + 3486784401 z. -/
def route335 : Chain :=
  ⟨⟨3822806098, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3822806098 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 3318829 (mod 8388608): B = 3823291090 (mod 9663676416), clock 30, endpoint 17030801 + 43046721 z. -/
def route336 : Chain :=
  ⟨⟨3823291090, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3823291090 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 3319047 (mod 8388608): B = 3823542226 (mod 9663676416), clock 30, endpoint 153287273 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨3823542226, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3823542226 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 3319193 (mod 8388608): B = 3823710418 (mod 9663676416), clock 30, endpoint 51098006 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨3823710418, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3823710418 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 3319199 (mod 8388608): B = 3823717330 (mod 9663676416), clock 30, endpoint 153294293 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨3823717330, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3823717330 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 3319281 (mod 8388608): B = 3823811794 (mod 9663676416), clock 30, endpoint 459894239 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨3823811794, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3823811794 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 3319571 (mod 8388608): B = 3824145874 (mod 9663676416), clock 30, endpoint 153311474 + 387420489 z. -/
def route341 : Chain :=
  ⟨⟨3824145874, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3824145874 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 3319731 (mod 8388608): B = 3824330194 (mod 9663676416), clock 30, endpoint 153318863 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨3824330194, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3824330194 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 3320197 (mod 8388608): B = 3824867026 (mod 9663676416), clock 30, endpoint 17037821 + 43046721 z. -/
def route343 : Chain :=
  ⟨⟨3824867026, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3824867026 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 3320229 (mod 8388608): B = 3824903890 (mod 9663676416), clock 30, endpoint 460025588 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨3824903890, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3824903890 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 3320339 (mod 8388608): B = 3825030610 (mod 9663676416), clock 30, endpoint 153346943 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨3825030610, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825030610 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 3320514 (mod 8388608): B = 3825232210 (mod 9663676416), clock 30, endpoint 153355025 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨3825232210, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825232210 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 3320632 (mod 8388608): B = 3825368146 (mod 9663676416), clock 30, endpoint 460081424 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨3825368146, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825368146 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 3320741 (mod 8388608): B = 3825493714 (mod 9663676416), clock 30, endpoint 460096526 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨3825493714, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825493714 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 3320850 (mod 8388608): B = 3825619282 (mod 9663676416), clock 30, endpoint 460111628 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨3825619282, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825619282 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 3320871 (mod 8388608): B = 3825643474 (mod 9663676416), clock 30, endpoint 153371513 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨3825643474, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825643474 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 3321002 (mod 8388608): B = 3825794386 (mod 9663676416), clock 30, endpoint 460132688 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨3825794386, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825794386 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 3321198 (mod 8388608): B = 3826020178 (mod 9663676416), clock 30, endpoint 153386615 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨3826020178, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3826020178 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 3321230 (mod 8388608): B = 3826057042 (mod 9663676416), clock 30, endpoint 460164278 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨3826057042, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3826057042 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 3321451 (mod 8388608): B = 3826311634 (mod 9663676416), clock 30, endpoint 17044256 + 43046721 z. -/
def route354 : Chain :=
  ⟨⟨3826311634, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3826311634 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 3321464 (mod 8388608): B = 3826326610 (mod 9663676416), clock 30, endpoint 153398900 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨3826326610, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3826326610 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 3321935 (mod 8388608): B = 3826869202 (mod 9663676416), clock 30, endpoint 153420653 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨3826869202, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3826869202 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 3322105 (mod 8388608): B = 3827065042 (mod 9663676416), clock 30, endpoint 51142835 + 129140163 z. -/
def route357 : Chain :=
  ⟨⟨3827065042, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3827065042 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 3322285 (mod 8388608): B = 3827272402 (mod 9663676416), clock 30, endpoint 51145607 + 129140163 z. -/
def route358 : Chain :=
  ⟨⟨3827272402, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3827272402 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 3322523 (mod 8388608): B = 3827546578 (mod 9663676416), clock 30, endpoint 51149270 + 129140163 z. -/
def route359 : Chain :=
  ⟨⟨3827546578, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3827546578 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 3322996 (mod 8388608): B = 3828091474 (mod 9663676416), clock 30, endpoint 4143680651 + 10460353203 z. -/
def route360 : Chain :=
  ⟨⟨3828091474, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828091474 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 3323201 (mod 8388608): B = 3828327634 (mod 9663676416), clock 30, endpoint 460437365 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨3828327634, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828327634 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 3323207 (mod 8388608): B = 3828334546 (mod 9663676416), clock 30, endpoint 51159800 + 129140163 z. -/
def route362 : Chain :=
  ⟨⟨3828334546, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828334546 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 3323251 (mod 8388608): B = 3828385234 (mod 9663676416), clock 30, endpoint 460444292 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨3828385234, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828385234 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 3323319 (mod 8388608): B = 3828463570 (mod 9663676416), clock 30, endpoint 12432250271 + 31381059609 z. -/
def route364 : Chain :=
  ⟨⟨3828463570, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828463570 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 3323483 (mod 8388608): B = 3828652498 (mod 9663676416), clock 30, endpoint 153492146 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨3828652498, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828652498 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 3323490 (mod 8388608): B = 3828660562 (mod 9663676416), clock 30, endpoint 4144296656 + 10460353203 z. -/
def route366 : Chain :=
  ⟨⟨3828660562, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828660562 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 3323549 (mod 8388608): B = 3828728530 (mod 9663676416), clock 30, endpoint 51165065 + 129140163 z. -/
def route367 : Chain :=
  ⟨⟨3828728530, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828728530 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 3323653 (mod 8388608): B = 3828848338 (mod 9663676416), clock 30, endpoint 51166667 + 129140163 z. -/
def route368 : Chain :=
  ⟨⟨3828848338, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3828848338 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 3324181 (mod 8388608): B = 3829456594 (mod 9663676416), clock 30, endpoint 460573148 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨3829456594, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3829456594 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 3324407 (mod 8388608): B = 3829716946 (mod 9663676416), clock 30, endpoint 460604459 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨3829716946, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3829716946 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 3325143 (mod 8388608): B = 3830564818 (mod 9663676416), clock 30, endpoint 1382119301 + 3486784401 z. -/
def route371 : Chain :=
  ⟨⟨3830564818, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3830564818 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 3325226 (mod 8388608): B = 3830660434 (mod 9663676416), clock 30, endpoint 153572645 + 387420489 z. -/
def route372 : Chain :=
  ⟨⟨3830660434, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3830660434 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 3325494 (mod 8388608): B = 3830969170 (mod 9663676416), clock 30, endpoint 460755065 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨3830969170, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3830969170 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 3325682 (mod 8388608): B = 3831185746 (mod 9663676416), clock 30, endpoint 153593705 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨3831185746, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3831185746 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 3325690 (mod 8388608): B = 3831194962 (mod 9663676416), clock 30, endpoint 153594074 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨3831194962, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3831194962 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 3326057 (mod 8388608): B = 3831617746 (mod 9663676416), clock 30, endpoint 51203675 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨3831617746, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3831617746 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 3326366 (mod 8388608): B = 3831973714 (mod 9663676416), clock 30, endpoint 153625295 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨3831973714, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3831973714 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 3326678 (mod 8388608): B = 3832333138 (mod 9663676416), clock 30, endpoint 153639704 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨3832333138, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3832333138 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 3326720 (mod 8388608): B = 3832381522 (mod 9663676416), clock 30, endpoint 460924931 + 1162261467 z. -/
def route379 : Chain :=
  ⟨⟨3832381522, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3832381522 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 3326741 (mod 8388608): B = 3832405714 (mod 9663676416), clock 30, endpoint 51214205 + 129140163 z. -/
def route380 : Chain :=
  ⟨⟨3832405714, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3832405714 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 3326792 (mod 8388608): B = 3832464466 (mod 9663676416), clock 30, endpoint 153644969 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨3832464466, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3832464466 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 3327058 (mod 8388608): B = 3832770898 (mod 9663676416), clock 30, endpoint 153657254 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨3832770898, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3832770898 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 3327096 (mod 8388608): B = 3832814674 (mod 9663676416), clock 30, endpoint 153659009 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨3832814674, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3832814674 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 3327286 (mod 8388608): B = 3833033554 (mod 9663676416), clock 30, endpoint 153667784 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨3833033554, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3833033554 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 3327311 (mod 8388608): B = 3833062354 (mod 9663676416), clock 30, endpoint 51222980 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨3833062354, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3833062354 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 3327423 (mod 8388608): B = 3833191378 (mod 9663676416), clock 30, endpoint 1383067001 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨3833191378, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3833191378 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 3327518 (mod 8388608): B = 3833300818 (mod 9663676416), clock 30, endpoint 461035496 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨3833300818, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3833300818 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 3327622 (mod 8388608): B = 3833420626 (mod 9663676416), clock 30, endpoint 51227768 + 129140163 z. -/
def route388 : Chain :=
  ⟨⟨3833420626, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3833420626 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 3327632 (mod 8388608): B = 3833432146 (mod 9663676416), clock 30, endpoint 461051291 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨3833432146, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3833432146 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 3327807 (mod 8388608): B = 3833633746 (mod 9663676416), clock 30, endpoint 461075537 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨3833633746, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3833633746 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 3328057 (mod 8388608): B = 3833921746 (mod 9663676416), clock 30, endpoint 461110178 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨3833921746, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3833921746 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 3330007 (mod 8388608): B = 3836168146 (mod 9663676416), clock 30, endpoint 153793451 + 387420489 z. -/
def route392 : Chain :=
  ⟨⟨3836168146, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3836168146 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 3330533 (mod 8388608): B = 3836774098 (mod 9663676416), clock 30, endpoint 461453231 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨3836774098, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3836774098 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 3330958 (mod 8388608): B = 3837263698 (mod 9663676416), clock 30, endpoint 461512115 + 1162261467 z. -/
def route394 : Chain :=
  ⟨⟨3837263698, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3837263698 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 3330974 (mod 8388608): B = 3837282130 (mod 9663676416), clock 30, endpoint 461514332 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨3837282130, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3837282130 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 3332574 (mod 8388608): B = 3839125330 (mod 9663676416), clock 30, endpoint 153912008 + 387420489 z. -/
def route396 : Chain :=
  ⟨⟨3839125330, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3839125330 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 3333074 (mod 8388608): B = 3839701330 (mod 9663676416), clock 30, endpoint 1385415875 + 3486784401 z. -/
def route397 : Chain :=
  ⟨⟨3839701330, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3839701330 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 3333877 (mod 8388608): B = 3840626386 (mod 9663676416), clock 30, endpoint 17108021 + 43046721 z. -/
def route398 : Chain :=
  ⟨⟨3840626386, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3840626386 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 3334092 (mod 8388608): B = 3840874066 (mod 9663676416), clock 30, endpoint 461946341 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨3840874066, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3840874066 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 3334515 (mod 8388608): B = 3841361362 (mod 9663676416), clock 30, endpoint 462004946 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨3841361362, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3841361362 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 3334547 (mod 8388608): B = 3841398226 (mod 9663676416), clock 30, endpoint 17111459 + 43046721 z. -/
def route401 : Chain :=
  ⟨⟨3841398226, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3841398226 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 3334579 (mod 8388608): B = 3841435090 (mod 9663676416), clock 30, endpoint 462013814 + 1162261467 z. -/
def route402 : Chain :=
  ⟨⟨3841435090, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3841435090 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 3334955 (mod 8388608): B = 3841868242 (mod 9663676416), clock 30, endpoint 154021970 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨3841868242, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3841868242 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 3335666 (mod 8388608): B = 3842687314 (mod 9663676416), clock 30, endpoint 462164420 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨3842687314, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3842687314 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 3336247 (mod 8388608): B = 3843356626 (mod 9663676416), clock 30, endpoint 154081640 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨3843356626, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3843356626 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 3336312 (mod 8388608): B = 3843431506 (mod 9663676416), clock 30, endpoint 462253925 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨3843431506, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3843431506 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 3336350 (mod 8388608): B = 3843475282 (mod 9663676416), clock 30, endpoint 462259190 + 1162261467 z. -/
def route407 : Chain :=
  ⟨⟨3843475282, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3843475282 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 3336802 (mod 8388608): B = 3843995986 (mod 9663676416), clock 30, endpoint 154107272 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨3843995986, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3843995986 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 3336958 (mod 8388608): B = 3844175698 (mod 9663676416), clock 30, endpoint 462343430 + 1162261467 z. -/
def route409 : Chain :=
  ⟨⟨3844175698, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3844175698 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 3336969 (mod 8388608): B = 3844188370 (mod 9663676416), clock 30, endpoint 154114985 + 387420489 z. -/
def route410 : Chain :=
  ⟨⟨3844188370, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3844188370 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 3337176 (mod 8388608): B = 3844426834 (mod 9663676416), clock 30, endpoint 462373634 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨3844426834, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3844426834 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 3337189 (mod 8388608): B = 3844441810 (mod 9663676416), clock 30, endpoint 154125146 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨3844441810, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3844441810 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 3338550 (mod 8388608): B = 3846009682 (mod 9663676416), clock 30, endpoint 154188002 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨3846009682, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3846009682 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 3338719 (mod 8388608): B = 3846204370 (mod 9663676416), clock 30, endpoint 462587420 + 1162261467 z. -/
def route414 : Chain :=
  ⟨⟨3846204370, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3846204370 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 3338887 (mod 8388608): B = 3846397906 (mod 9663676416), clock 30, endpoint 51401189 + 129140163 z. -/
def route415 : Chain :=
  ⟨⟨3846397906, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3846397906 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 3339443 (mod 8388608): B = 3847038418 (mod 9663676416), clock 30, endpoint 462687734 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨3847038418, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3847038418 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 3340791 (mod 8388608): B = 3848591314 (mod 9663676416), clock 30, endpoint 1388623502 + 3486784401 z. -/
def route417 : Chain :=
  ⟨⟨3848591314, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3848591314 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 3340984 (mod 8388608): B = 3848813650 (mod 9663676416), clock 30, endpoint 462901241 + 1162261467 z. -/
def route418 : Chain :=
  ⟨⟨3848813650, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3848813650 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 3341103 (mod 8388608): B = 3848950738 (mod 9663676416), clock 30, endpoint 154305911 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨3848950738, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3848950738 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 3341224 (mod 8388608): B = 3849090130 (mod 9663676416), clock 30, endpoint 154311500 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨3849090130, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849090130 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 3341230 (mod 8388608): B = 3849097042 (mod 9663676416), clock 30, endpoint 1388805974 + 3486784401 z. -/
def route421 : Chain :=
  ⟨⟨3849097042, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849097042 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 3341357 (mod 8388608): B = 3849243346 (mod 9663676416), clock 30, endpoint 51439214 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨3849243346, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849243346 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 3341438 (mod 8388608): B = 3849336658 (mod 9663676416), clock 30, endpoint 154321382 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨3849336658, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849336658 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 3341514 (mod 8388608): B = 3849424210 (mod 9663676416), clock 30, endpoint 154324892 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨3849424210, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849424210 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 3341559 (mod 8388608): B = 3849476050 (mod 9663676416), clock 30, endpoint 154326971 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨3849476050, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849476050 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 3341706 (mod 8388608): B = 3849645394 (mod 9663676416), clock 30, endpoint 463001276 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨3849645394, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849645394 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 3341775 (mod 8388608): B = 3849724882 (mod 9663676416), clock 30, endpoint 51445649 + 129140163 z. -/
def route427 : Chain :=
  ⟨⟨3849724882, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849724882 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 3341978 (mod 8388608): B = 3849958738 (mod 9663676416), clock 30, endpoint 154346321 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨3849958738, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849958738 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 3342053 (mod 8388608): B = 3850045138 (mod 9663676416), clock 30, endpoint 463049354 + 1162261467 z. -/
def route429 : Chain :=
  ⟨⟨3850045138, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3850045138 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 3342400 (mod 8388608): B = 3850444882 (mod 9663676416), clock 30, endpoint 463097432 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨3850444882, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3850444882 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 3342722 (mod 8388608): B = 3850815826 (mod 9663676416), clock 30, endpoint 463142045 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨3850815826, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3850815826 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 3342890 (mod 8388608): B = 3851009362 (mod 9663676416), clock 30, endpoint 154388441 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨3851009362, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851009362 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 3342915 (mod 8388608): B = 3851038162 (mod 9663676416), clock 30, endpoint 51463199 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨3851038162, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851038162 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 3342927 (mod 8388608): B = 3851051986 (mod 9663676416), clock 30, endpoint 154390151 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨3851051986, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851051986 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 3343130 (mod 8388608): B = 3851285842 (mod 9663676416), clock 30, endpoint 4168787168 + 10460353203 z. -/
def route435 : Chain :=
  ⟨⟨3851285842, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851285842 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 3343211 (mod 8388608): B = 3851379154 (mod 9663676416), clock 30, endpoint 17155919 + 43046721 z. -/
def route436 : Chain :=
  ⟨⟨3851379154, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851379154 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 3343460 (mod 8388608): B = 3851666002 (mod 9663676416), clock 30, endpoint 154414766 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨3851666002, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851666002 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 3343601 (mod 8388608): B = 3851828434 (mod 9663676416), clock 30, endpoint 463263833 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨3851828434, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851828434 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 3343939 (mod 8388608): B = 3852217810 (mod 9663676416), clock 30, endpoint 1389931994 + 3486784401 z. -/
def route439 : Chain :=
  ⟨⟨3852217810, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3852217810 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 3344019 (mod 8388608): B = 3852309970 (mod 9663676416), clock 30, endpoint 463321748 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨3852309970, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3852309970 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 3344476 (mod 8388608): B = 3852836434 (mod 9663676416), clock 30, endpoint 154461689 + 387420489 z. -/
def route441 : Chain :=
  ⟨⟨3852836434, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3852836434 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 3344634 (mod 8388608): B = 3853018450 (mod 9663676416), clock 30, endpoint 463406957 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨3853018450, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3853018450 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 3345246 (mod 8388608): B = 3853723474 (mod 9663676416), clock 30, endpoint 154497251 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨3853723474, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3853723474 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 3345278 (mod 8388608): B = 3853760338 (mod 9663676416), clock 30, endpoint 51499577 + 129140163 z. -/
def route444 : Chain :=
  ⟨⟨3853760338, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3853760338 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 3345459 (mod 8388608): B = 3853968850 (mod 9663676416), clock 30, endpoint 154507088 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨3853968850, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3853968850 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 3345687 (mod 8388608): B = 3854231506 (mod 9663676416), clock 30, endpoint 154517618 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨3854231506, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3854231506 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 3346132 (mod 8388608): B = 3854744146 (mod 9663676416), clock 30, endpoint 463614509 + 1162261467 z. -/
def route447 : Chain :=
  ⟨⟨3854744146, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3854744146 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 3347656 (mod 8388608): B = 3856499794 (mod 9663676416), clock 30, endpoint 1391476988 + 3486784401 z. -/
def route448 : Chain :=
  ⟨⟨3856499794, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3856499794 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 3347777 (mod 8388608): B = 3856639186 (mod 9663676416), clock 30, endpoint 154614143 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨3856639186, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3856639186 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 3347998 (mod 8388608): B = 3856893778 (mod 9663676416), clock 30, endpoint 1391619143 + 3486784401 z. -/
def route450 : Chain :=
  ⟨⟨3856893778, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3856893778 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 3348070 (mod 8388608): B = 3856976722 (mod 9663676416), clock 30, endpoint 463883024 + 1162261467 z. -/
def route451 : Chain :=
  ⟨⟨3856976722, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3856976722 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 3348435 (mod 8388608): B = 3857397202 (mod 9663676416), clock 30, endpoint 4175402357 + 10460353203 z. -/
def route452 : Chain :=
  ⟨⟨3857397202, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3857397202 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 3348798 (mod 8388608): B = 3857815378 (mod 9663676416), clock 30, endpoint 51553766 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨3857815378, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3857815378 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 3348879 (mod 8388608): B = 3857908690 (mod 9663676416), clock 30, endpoint 154665038 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨3857908690, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3857908690 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 3349639 (mod 8388608): B = 3858784210 (mod 9663676416), clock 30, endpoint 154700138 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨3858784210, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3858784210 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 3350379 (mod 8388608): B = 3859636690 (mod 9663676416), clock 30, endpoint 17192702 + 43046721 z. -/
def route456 : Chain :=
  ⟨⟨3859636690, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3859636690 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 3350546 (mod 8388608): B = 3859829074 (mod 9663676416), clock 30, endpoint 1392678236 + 3486784401 z. -/
def route457 : Chain :=
  ⟨⟨3859829074, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3859829074 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 3350660 (mod 8388608): B = 3859960402 (mod 9663676416), clock 30, endpoint 51582431 + 129140163 z. -/
def route458 : Chain :=
  ⟨⟨3859960402, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3859960402 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 3350741 (mod 8388608): B = 3860053714 (mod 9663676416), clock 30, endpoint 154751033 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨3860053714, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3860053714 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 3350855 (mod 8388608): B = 3860185042 (mod 9663676416), clock 30, endpoint 154756298 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨3860185042, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3860185042 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 3351129 (mod 8388608): B = 3860500690 (mod 9663676416), clock 30, endpoint 154768952 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨3860500690, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3860500690 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 3351232 (mod 8388608): B = 3860619346 (mod 9663676416), clock 30, endpoint 464321126 + 1162261467 z. -/
def route462 : Chain :=
  ⟨⟨3860619346, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3860619346 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 3351346 (mod 8388608): B = 3860750674 (mod 9663676416), clock 30, endpoint 464336921 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨3860750674, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3860750674 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 3351498 (mod 8388608): B = 3860925778 (mod 9663676416), clock 30, endpoint 464357981 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨3860925778, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3860925778 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 3352173 (mod 8388608): B = 3861703378 (mod 9663676416), clock 30, endpoint 17201909 + 43046721 z. -/
def route465 : Chain :=
  ⟨⟨3861703378, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3861703378 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 3352382 (mod 8388608): B = 3861944146 (mod 9663676416), clock 30, endpoint 154826822 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨3861944146, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3861944146 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 3352535 (mod 8388608): B = 3862120402 (mod 9663676416), clock 30, endpoint 154833887 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨3862120402, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3862120402 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 3352558 (mod 8388608): B = 3862146898 (mod 9663676416), clock 30, endpoint 154834949 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨3862146898, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3862146898 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 3352562 (mod 8388608): B = 3862151506 (mod 9663676416), clock 30, endpoint 464505401 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨3862151506, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3862151506 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 3353090 (mod 8388608): B = 3862759762 (mod 9663676416), clock 30, endpoint 154859519 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨3862759762, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3862759762 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 3353492 (mod 8388608): B = 3863222866 (mod 9663676416), clock 30, endpoint 464634254 + 1162261467 z. -/
def route471 : Chain :=
  ⟨⟨3863222866, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3863222866 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 3353903 (mod 8388608): B = 3863696338 (mod 9663676416), clock 30, endpoint 154897067 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨3863696338, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3863696338 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 3353913 (mod 8388608): B = 3863707858 (mod 9663676416), clock 30, endpoint 17210837 + 43046721 z. -/
def route473 : Chain :=
  ⟨⟨3863707858, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3863707858 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 3354040 (mod 8388608): B = 3863854162 (mod 9663676416), clock 30, endpoint 154903394 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨3863854162, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3863854162 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 3354534 (mod 8388608): B = 3864423250 (mod 9663676416), clock 30, endpoint 154926209 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨3864423250, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3864423250 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 3354584 (mod 8388608): B = 3864480850 (mod 9663676416), clock 30, endpoint 4183069979 + 10460353203 z. -/
def route476 : Chain :=
  ⟨⟨3864480850, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3864480850 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 3355121 (mod 8388608): B = 3865099474 (mod 9663676416), clock 30, endpoint 464859956 + 1162261467 z. -/
def route477 : Chain :=
  ⟨⟨3865099474, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3865099474 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 3355147 (mod 8388608): B = 3865129426 (mod 9663676416), clock 30, endpoint 154954520 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨3865129426, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3865129426 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 3356199 (mod 8388608): B = 3866341330 (mod 9663676416), clock 30, endpoint 1395027947 + 3486784401 z. -/
def route479 : Chain :=
  ⟨⟨3866341330, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3866341330 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 3356239 (mod 8388608): B = 3866387410 (mod 9663676416), clock 30, endpoint 51668318 + 129140163 z. -/
def route480 : Chain :=
  ⟨⟨3866387410, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3866387410 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 3356923 (mod 8388608): B = 3867175378 (mod 9663676416), clock 30, endpoint 51678848 + 129140163 z. -/
def route481 : Chain :=
  ⟨⟨3867175378, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3867175378 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 3357042 (mod 8388608): B = 3867312466 (mod 9663676416), clock 30, endpoint 155042039 + 387420489 z. -/
def route482 : Chain :=
  ⟨⟨3867312466, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3867312466 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 3357525 (mod 8388608): B = 3867868882 (mod 9663676416), clock 30, endpoint 465193037 + 1162261467 z. -/
def route483 : Chain :=
  ⟨⟨3867868882, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3867868882 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 3357605 (mod 8388608): B = 3867961042 (mod 9663676416), clock 30, endpoint 1395612362 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨3867961042, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3867961042 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 3357772 (mod 8388608): B = 3868153426 (mod 9663676416), clock 30, endpoint 155075753 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨3868153426, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3868153426 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 3358296 (mod 8388608): B = 3868757074 (mod 9663676416), clock 30, endpoint 155099954 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨3868757074, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3868757074 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 3358840 (mod 8388608): B = 3869383762 (mod 9663676416), clock 30, endpoint 465375233 + 1162261467 z. -/
def route487 : Chain :=
  ⟨⟨3869383762, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3869383762 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 3358942 (mod 8388608): B = 3869501266 (mod 9663676416), clock 30, endpoint 155129789 + 387420489 z. -/
def route488 : Chain :=
  ⟨⟨3869501266, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3869501266 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 3358975 (mod 8388608): B = 3869539282 (mod 9663676416), clock 30, endpoint 51710438 + 129140163 z. -/
def route489 : Chain :=
  ⟨⟨3869539282, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3869539282 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 3359558 (mod 8388608): B = 3870210898 (mod 9663676416), clock 30, endpoint 155158238 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨3870210898, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870210898 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 3359634 (mod 8388608): B = 3870298450 (mod 9663676416), clock 30, endpoint 155161748 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨3870298450, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870298450 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 3360003 (mod 8388608): B = 3870723538 (mod 9663676416), clock 30, endpoint 465536369 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨3870723538, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870723538 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 3360069 (mod 8388608): B = 3870799570 (mod 9663676416), clock 30, endpoint 17242427 + 43046721 z. -/
def route493 : Chain :=
  ⟨⟨3870799570, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870799570 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 3360313 (mod 8388608): B = 3871080658 (mod 9663676416), clock 30, endpoint 51731036 + 129140163 z. -/
def route494 : Chain :=
  ⟨⟨3871080658, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3871080658 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 3361215 (mod 8388608): B = 3872119762 (mod 9663676416), clock 30, endpoint 155234765 + 387420489 z. -/
def route495 : Chain :=
  ⟨⟨3872119762, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3872119762 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 3361394 (mod 8388608): B = 3872325970 (mod 9663676416), clock 30, endpoint 465729095 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨3872325970, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3872325970 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 3361812 (mod 8388608): B = 3872807506 (mod 9663676416), clock 30, endpoint 465787010 + 1162261467 z. -/
def route497 : Chain :=
  ⟨⟨3872807506, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3872807506 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 3362514 (mod 8388608): B = 3873616210 (mod 9663676416), clock 30, endpoint 4192958459 + 10460353203 z. -/
def route498 : Chain :=
  ⟨⟨3873616210, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3873616210 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 3362958 (mod 8388608): B = 3874127698 (mod 9663676416), clock 30, endpoint 51771755 + 129140163 z. -/
def route499 : Chain :=
  ⟨⟨3874127698, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3874127698 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 3362965 (mod 8388608): B = 3874135762 (mod 9663676416), clock 30, endpoint 51771863 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨3874135762, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3874135762 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 3363146 (mod 8388608): B = 3874344274 (mod 9663676416), clock 30, endpoint 1397915516 + 3486784401 z. -/
def route501 : Chain :=
  ⟨⟨3874344274, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3874344274 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 3363525 (mod 8388608): B = 3874780882 (mod 9663676416), clock 30, endpoint 51780485 + 129140163 z. -/
def route502 : Chain :=
  ⟨⟨3874780882, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3874780882 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 3363654 (mod 8388608): B = 3874929490 (mod 9663676416), clock 30, endpoint 155347409 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨3874929490, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3874929490 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 3363931 (mod 8388608): B = 3875248594 (mod 9663676416), clock 30, endpoint 17262245 + 43046721 z. -/
def route504 : Chain :=
  ⟨⟨3875248594, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3875248594 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 3364515 (mod 8388608): B = 3875921362 (mod 9663676416), clock 30, endpoint 17265242 + 43046721 z. -/
def route505 : Chain :=
  ⟨⟨3875921362, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3875921362 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 3365185 (mod 8388608): B = 3876693202 (mod 9663676416), clock 30, endpoint 17268680 + 43046721 z. -/
def route506 : Chain :=
  ⟨⟨3876693202, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3876693202 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 3365343 (mod 8388608): B = 3876875218 (mod 9663676416), clock 30, endpoint 466276238 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨3876875218, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3876875218 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 3365506 (mod 8388608): B = 3877062994 (mod 9663676416), clock 30, endpoint 466298822 + 1162261467 z. -/
def route508 : Chain :=
  ⟨⟨3877062994, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3877062994 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 3365694 (mod 8388608): B = 3877279570 (mod 9663676416), clock 30, endpoint 51813875 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨3877279570, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3877279570 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 3365938 (mod 8388608): B = 3877560658 (mod 9663676416), clock 30, endpoint 1399076030 + 3486784401 z. -/
def route510 : Chain :=
  ⟨⟨3877560658, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3877560658 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 3366657 (mod 8388608): B = 3878388946 (mod 9663676416), clock 30, endpoint 155486099 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨3878388946, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878388946 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 3366771 (mod 8388608): B = 3878520274 (mod 9663676416), clock 30, endpoint 155491364 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨3878520274, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878520274 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 3366832 (mod 8388608): B = 3878590546 (mod 9663676416), clock 30, endpoint 1399447631 + 3486784401 z. -/
def route513 : Chain :=
  ⟨⟨3878590546, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878590546 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 3366847 (mod 8388608): B = 3878607826 (mod 9663676416), clock 30, endpoint 155494874 + 387420489 z. -/
def route514 : Chain :=
  ⟨⟨3878607826, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878607826 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 3367064 (mod 8388608): B = 3878857810 (mod 9663676416), clock 30, endpoint 466514687 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨3878857810, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878857810 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 3367143 (mod 8388608): B = 3878948818 (mod 9663676416), clock 30, endpoint 155508545 + 387420489 z. -/
def route516 : Chain :=
  ⟨⟨3878948818, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878948818 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 3367155 (mod 8388608): B = 3878962642 (mod 9663676416), clock 30, endpoint 466527296 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨3878962642, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878962642 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 3368283 (mod 8388608): B = 3880262098 (mod 9663676416), clock 30, endpoint 155561195 + 387420489 z. -/
def route518 : Chain :=
  ⟨⟨3880262098, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880262098 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 3368295 (mod 8388608): B = 3880275922 (mod 9663676416), clock 30, endpoint 466685246 + 1162261467 z. -/
def route519 : Chain :=
  ⟨⟨3880275922, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880275922 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 3368367 (mod 8388608): B = 3880358866 (mod 9663676416), clock 30, endpoint 155565074 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨3880358866, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880358866 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 3368394 (mod 8388608): B = 3880389970 (mod 9663676416), clock 30, endpoint 466698962 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨3880389970, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880389970 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 3368398 (mod 8388608): B = 3880394578 (mod 9663676416), clock 30, endpoint 1400098547 + 3486784401 z. -/
def route522 : Chain :=
  ⟨⟨3880394578, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880394578 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 3368542 (mod 8388608): B = 3880560466 (mod 9663676416), clock 30, endpoint 1400158406 + 3486784401 z. -/
def route523 : Chain :=
  ⟨⟨3880560466, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880560466 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 3368599 (mod 8388608): B = 3880626130 (mod 9663676416), clock 30, endpoint 466727366 + 1162261467 z. -/
def route524 : Chain :=
  ⟨⟨3880626130, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880626130 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 3368846 (mod 8388608): B = 3880910674 (mod 9663676416), clock 30, endpoint 155587196 + 387420489 z. -/
def route525 : Chain :=
  ⟨⟨3880910674, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880910674 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 3368979 (mod 8388608): B = 3881063890 (mod 9663676416), clock 30, endpoint 466780016 + 1162261467 z. -/
def route526 : Chain :=
  ⟨⟨3881063890, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3881063890 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 3369645 (mod 8388608): B = 3881831122 (mod 9663676416), clock 30, endpoint 17291567 + 43046721 z. -/
def route527 : Chain :=
  ⟨⟨3881831122, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3881831122 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 3370328 (mod 8388608): B = 3882617938 (mod 9663676416), clock 30, endpoint 155655641 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨3882617938, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3882617938 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 3370963 (mod 8388608): B = 3883349458 (mod 9663676416), clock 30, endpoint 467054903 + 1162261467 z. -/
def route529 : Chain :=
  ⟨⟨3883349458, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3883349458 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 3371423 (mod 8388608): B = 3883879378 (mod 9663676416), clock 30, endpoint 1401355910 + 3486784401 z. -/
def route530 : Chain :=
  ⟨⟨3883879378, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3883879378 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 3371989 (mod 8388608): B = 3884531410 (mod 9663676416), clock 30, endpoint 467197058 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨3884531410, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3884531410 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 3373401 (mod 8388608): B = 3886158034 (mod 9663676416), clock 30, endpoint 51932522 + 129140163 z. -/
def route532 : Chain :=
  ⟨⟨3886158034, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886158034 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 3373469 (mod 8388608): B = 3886236370 (mod 9663676416), clock 30, endpoint 5770397 + 14348907 z. -/
def route533 : Chain :=
  ⟨⟨3886236370, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886236370 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 3373750 (mod 8388608): B = 3886560082 (mod 9663676416), clock 30, endpoint 51937895 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨3886560082, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886560082 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 3373847 (mod 8388608): B = 3886671826 (mod 9663676416), clock 30, endpoint 155818163 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨3886671826, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886671826 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 3373862 (mod 8388608): B = 3886689106 (mod 9663676416), clock 30, endpoint 155818856 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨3886689106, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886689106 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 3374070 (mod 8388608): B = 3886928722 (mod 9663676416), clock 30, endpoint 17314274 + 43046721 z. -/
def route537 : Chain :=
  ⟨⟨3886928722, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886928722 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 3374185 (mod 8388608): B = 3887061202 (mod 9663676416), clock 30, endpoint 467501321 + 1162261467 z. -/
def route538 : Chain :=
  ⟨⟨3887061202, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887061202 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 3374216 (mod 8388608): B = 3887096914 (mod 9663676416), clock 30, endpoint 467505614 + 1162261467 z. -/
def route539 : Chain :=
  ⟨⟨3887096914, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887096914 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 3374690 (mod 8388608): B = 3887642962 (mod 9663676416), clock 30, endpoint 467571287 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨3887642962, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887642962 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 3374856 (mod 8388608): B = 3887834194 (mod 9663676416), clock 30, endpoint 1402782860 + 3486784401 z. -/
def route541 : Chain :=
  ⟨⟨3887834194, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887834194 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 3375010 (mod 8388608): B = 3888011602 (mod 9663676416), clock 30, endpoint 155871875 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨3888011602, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3888011602 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 3375352 (mod 8388608): B = 3888405586 (mod 9663676416), clock 30, endpoint 155887670 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨3888405586, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3888405586 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 3375508 (mod 8388608): B = 3888585298 (mod 9663676416), clock 30, endpoint 1403053868 + 3486784401 z. -/
def route544 : Chain :=
  ⟨⟨3888585298, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3888585298 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 3375587 (mod 8388608): B = 3888676306 (mod 9663676416), clock 30, endpoint 17322059 + 43046721 z. -/
def route545 : Chain :=
  ⟨⟨3888676306, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3888676306 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 3375721 (mod 8388608): B = 3888830674 (mod 9663676416), clock 30, endpoint 467714135 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨3888830674, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3888830674 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 3375922 (mod 8388608): B = 3889062226 (mod 9663676416), clock 30, endpoint 155913995 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨3889062226, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3889062226 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 3375987 (mod 8388608): B = 3889137106 (mod 9663676416), clock 30, endpoint 467750990 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨3889137106, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3889137106 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 3376177 (mod 8388608): B = 3889355986 (mod 9663676416), clock 30, endpoint 467777315 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨3889355986, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3889355986 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 3376515 (mod 8388608): B = 3889745362 (mod 9663676416), clock 30, endpoint 155941382 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨3889745362, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3889745362 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 3376517 (mod 8388608): B = 3889747666 (mod 9663676416), clock 30, endpoint 51980492 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨3889747666, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3889747666 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 3377017 (mod 8388608): B = 3890323666 (mod 9663676416), clock 30, endpoint 1925489 + 4782969 z. -/
def route552 : Chain :=
  ⟨⟨3890323666, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3890323666 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 3377172 (mod 8388608): B = 3890502226 (mod 9663676416), clock 30, endpoint 467915174 + 1162261467 z. -/
def route553 : Chain :=
  ⟨⟨3890502226, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3890502226 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 3377393 (mod 8388608): B = 3890756818 (mod 9663676416), clock 30, endpoint 467945795 + 1162261467 z. -/
def route554 : Chain :=
  ⟨⟨3890756818, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3890756818 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 3377605 (mod 8388608): B = 3891001042 (mod 9663676416), clock 30, endpoint 467975171 + 1162261467 z. -/
def route555 : Chain :=
  ⟨⟨3891001042, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3891001042 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 3377878 (mod 8388608): B = 3891315538 (mod 9663676416), clock 30, endpoint 52001444 + 129140163 z. -/
def route556 : Chain :=
  ⟨⟨3891315538, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3891315538 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 3377999 (mod 8388608): B = 3891454930 (mod 9663676416), clock 30, endpoint 52003307 + 129140163 z. -/
def route557 : Chain :=
  ⟨⟨3891454930, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3891454930 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 3378346 (mod 8388608): B = 3891854674 (mod 9663676416), clock 30, endpoint 4212700508 + 10460353203 z. -/
def route558 : Chain :=
  ⟨⟨3891854674, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3891854674 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 3378394 (mod 8388608): B = 3891909970 (mod 9663676416), clock 30, endpoint 468084485 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨3891909970, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3891909970 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 3378523 (mod 8388608): B = 3892058578 (mod 9663676416), clock 30, endpoint 17337125 + 43046721 z. -/
def route560 : Chain :=
  ⟨⟨3892058578, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3892058578 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 3379023 (mod 8388608): B = 3892634578 (mod 9663676416), clock 30, endpoint 1404514910 + 3486784401 z. -/
def route561 : Chain :=
  ⟨⟨3892634578, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3892634578 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 3379662 (mod 8388608): B = 3893370706 (mod 9663676416), clock 30, endpoint 1404780509 + 3486784401 z. -/
def route562 : Chain :=
  ⟨⟨3893370706, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3893370706 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 3380386 (mod 8388608): B = 3894204754 (mod 9663676416), clock 30, endpoint 52040054 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨3894204754, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3894204754 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 3380429 (mod 8388608): B = 3894254290 (mod 9663676416), clock 30, endpoint 156122147 + 387420489 z. -/
def route564 : Chain :=
  ⟨⟨3894254290, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3894254290 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 3380436 (mod 8388608): B = 3894262354 (mod 9663676416), clock 30, endpoint 468367409 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨3894262354, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3894262354 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 3380581 (mod 8388608): B = 3894429394 (mod 9663676416), clock 30, endpoint 156129167 + 387420489 z. -/
def route566 : Chain :=
  ⟨⟨3894429394, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3894429394 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 3380690 (mod 8388608): B = 3894554962 (mod 9663676416), clock 30, endpoint 52044734 + 129140163 z. -/
def route567 : Chain :=
  ⟨⟨3894554962, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3894554962 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 3380760 (mod 8388608): B = 3894635602 (mod 9663676416), clock 30, endpoint 1405236899 + 3486784401 z. -/
def route568 : Chain :=
  ⟨⟨3894635602, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3894635602 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 3381799 (mod 8388608): B = 3895832530 (mod 9663676416), clock 30, endpoint 468556256 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨3895832530, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3895832530 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 3382303 (mod 8388608): B = 3896413138 (mod 9663676416), clock 30, endpoint 468626087 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨3896413138, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3896413138 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 3382531 (mod 8388608): B = 3896675794 (mod 9663676416), clock 30, endpoint 468657677 + 1162261467 z. -/
def route571 : Chain :=
  ⟨⟨3896675794, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3896675794 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 3383048 (mod 8388608): B = 3897271378 (mod 9663676416), clock 30, endpoint 468729308 + 1162261467 z. -/
def route572 : Chain :=
  ⟨⟨3897271378, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897271378 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 3383124 (mod 8388608): B = 3897358930 (mod 9663676416), clock 30, endpoint 468739838 + 1162261467 z. -/
def route573 : Chain :=
  ⟨⟨3897358930, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897358930 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 3383253 (mod 8388608): B = 3897507538 (mod 9663676416), clock 30, endpoint 468757712 + 1162261467 z. -/
def route574 : Chain :=
  ⟨⟨3897507538, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897507538 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 3383352 (mod 8388608): B = 3897621586 (mod 9663676416), clock 30, endpoint 468771428 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨3897621586, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897621586 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 3383443 (mod 8388608): B = 3897726418 (mod 9663676416), clock 30, endpoint 468784037 + 1162261467 z. -/
def route576 : Chain :=
  ⟨⟨3897726418, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897726418 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 3383547 (mod 8388608): B = 3897846226 (mod 9663676416), clock 30, endpoint 52088717 + 129140163 z. -/
def route577 : Chain :=
  ⟨⟨3897846226, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897846226 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 3383640 (mod 8388608): B = 3897953362 (mod 9663676416), clock 30, endpoint 468811334 + 1162261467 z. -/
def route578 : Chain :=
  ⟨⟨3897953362, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897953362 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 3383667 (mod 8388608): B = 3897984466 (mod 9663676416), clock 30, endpoint 156271691 + 387420489 z. -/
def route579 : Chain :=
  ⟨⟨3897984466, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897984466 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 3383960 (mod 8388608): B = 3898322002 (mod 9663676416), clock 30, endpoint 468855668 + 1162261467 z. -/
def route580 : Chain :=
  ⟨⟨3898322002, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3898322002 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 3383961 (mod 8388608): B = 3898323154 (mod 9663676416), clock 30, endpoint 156285269 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨3898323154, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3898323154 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 3384047 (mod 8388608): B = 3898422226 (mod 9663676416), clock 30, endpoint 156289241 + 387420489 z. -/
def route582 : Chain :=
  ⟨⟨3898422226, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3898422226 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 3384355 (mod 8388608): B = 3898777042 (mod 9663676416), clock 30, endpoint 468910397 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨3898777042, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3898777042 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 3384450 (mod 8388608): B = 3898886482 (mod 9663676416), clock 30, endpoint 156307853 + 387420489 z. -/
def route584 : Chain :=
  ⟨⟨3898886482, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3898886482 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 3384526 (mod 8388608): B = 3898974034 (mod 9663676416), clock 30, endpoint 156311363 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨3898974034, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3898974034 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 3385205 (mod 8388608): B = 3899756242 (mod 9663676416), clock 30, endpoint 52114241 + 129140163 z. -/
def route586 : Chain :=
  ⟨⟨3899756242, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3899756242 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 3385243 (mod 8388608): B = 3899800018 (mod 9663676416), clock 30, endpoint 52114826 + 129140163 z. -/
def route587 : Chain :=
  ⟨⟨3899800018, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3899800018 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 3385263 (mod 8388608): B = 3899823058 (mod 9663676416), clock 30, endpoint 156345401 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨3899823058, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3899823058 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 3386039 (mod 8388608): B = 3900717010 (mod 9663676416), clock 30, endpoint 12666880379 + 31381059609 z. -/
def route589 : Chain :=
  ⟨⟨3900717010, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3900717010 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 3386447 (mod 8388608): B = 3901187026 (mod 9663676416), clock 30, endpoint 156400085 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨3901187026, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3901187026 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 3386639 (mod 8388608): B = 3901408210 (mod 9663676416), clock 30, endpoint 52136318 + 129140163 z. -/
def route591 : Chain :=
  ⟨⟨3901408210, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3901408210 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 3387555 (mod 8388608): B = 3902463442 (mod 9663676416), clock 30, endpoint 469353764 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨3902463442, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3902463442 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 3387711 (mod 8388608): B = 3902643154 (mod 9663676416), clock 30, endpoint 1408126133 + 3486784401 z. -/
def route593 : Chain :=
  ⟨⟨3902643154, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3902643154 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 3388307 (mod 8388608): B = 3903329746 (mod 9663676416), clock 30, endpoint 469457957 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨3903329746, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3903329746 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 3388435 (mod 8388608): B = 3903477202 (mod 9663676416), clock 30, endpoint 52163966 + 129140163 z. -/
def route595 : Chain :=
  ⟨⟨3903477202, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3903477202 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 3388473 (mod 8388608): B = 3903520978 (mod 9663676416), clock 30, endpoint 52164551 + 129140163 z. -/
def route596 : Chain :=
  ⟨⟨3903520978, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3903520978 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 3388663 (mod 8388608): B = 3903739858 (mod 9663676416), clock 30, endpoint 52167476 + 129140163 z. -/
def route597 : Chain :=
  ⟨⟨3903739858, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3903739858 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 3388737 (mod 8388608): B = 3903825106 (mod 9663676416), clock 30, endpoint 1408552598 + 3486784401 z. -/
def route598 : Chain :=
  ⟨⟨3903825106, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3903825106 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 3389055 (mod 8388608): B = 3904191442 (mod 9663676416), clock 30, endpoint 156520532 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨3904191442, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3904191442 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 3389592 (mod 8388608): B = 3904810066 (mod 9663676416), clock 30, endpoint 469635995 + 1162261467 z. -/
def route600 : Chain :=
  ⟨⟨3904810066, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3904810066 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 3389679 (mod 8388608): B = 3904910290 (mod 9663676416), clock 30, endpoint 156549350 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨3904910290, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3904910290 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 3389694 (mod 8388608): B = 3904927570 (mod 9663676416), clock 30, endpoint 156550043 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨3904927570, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3904927570 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 3390006 (mod 8388608): B = 3905286994 (mod 9663676416), clock 30, endpoint 156564452 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨3905286994, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3905286994 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 3390302 (mod 8388608): B = 3905627986 (mod 9663676416), clock 30, endpoint 156578123 + 387420489 z. -/
def route604 : Chain :=
  ⟨⟨3905627986, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3905627986 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 3390310 (mod 8388608): B = 3905637202 (mod 9663676416), clock 30, endpoint 156578492 + 387420489 z. -/
def route605 : Chain :=
  ⟨⟨3905637202, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3905637202 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 3390494 (mod 8388608): B = 3905849170 (mod 9663676416), clock 30, endpoint 469760969 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨3905849170, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3905849170 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 3390606 (mod 8388608): B = 3905978194 (mod 9663676416), clock 30, endpoint 156592163 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨3905978194, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3905978194 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 3390639 (mod 8388608): B = 3906016210 (mod 9663676416), clock 30, endpoint 52197896 + 129140163 z. -/
def route608 : Chain :=
  ⟨⟨3906016210, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3906016210 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 3390808 (mod 8388608): B = 3906210898 (mod 9663676416), clock 30, endpoint 469804475 + 1162261467 z. -/
def route609 : Chain :=
  ⟨⟨3906210898, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3906210898 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 3391030 (mod 8388608): B = 3906466642 (mod 9663676416), clock 30, endpoint 1409505698 + 3486784401 z. -/
def route610 : Chain :=
  ⟨⟨3906466642, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3906466642 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 3391136 (mod 8388608): B = 3906588754 (mod 9663676416), clock 30, endpoint 156616640 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨3906588754, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3906588754 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 3391526 (mod 8388608): B = 3907038034 (mod 9663676416), clock 30, endpoint 156634652 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨3907038034, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3907038034 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 3391553 (mod 8388608): B = 3907069138 (mod 9663676416), clock 30, endpoint 469907696 + 1162261467 z. -/
def route613 : Chain :=
  ⟨⟨3907069138, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3907069138 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 3392463 (mod 8388608): B = 3908117458 (mod 9663676416), clock 30, endpoint 52225976 + 129140163 z. -/
def route614 : Chain :=
  ⟨⟨3908117458, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3908117458 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 3393147 (mod 8388608): B = 3908905426 (mod 9663676416), clock 30, endpoint 52236506 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨3908905426, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3908905426 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 3393172 (mod 8388608): B = 3908934226 (mod 9663676416), clock 30, endpoint 470132012 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨3908934226, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3908934226 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 3393998 (mod 8388608): B = 3909885778 (mod 9663676416), clock 30, endpoint 470246456 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨3909885778, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3909885778 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 3394003 (mod 8388608): B = 3909891538 (mod 9663676416), clock 30, endpoint 470247149 + 1162261467 z. -/
def route618 : Chain :=
  ⟨⟨3909891538, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3909891538 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 3394134 (mod 8388608): B = 3910042450 (mod 9663676416), clock 30, endpoint 470265299 + 1162261467 z. -/
def route619 : Chain :=
  ⟨⟨3910042450, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3910042450 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 3394356 (mod 8388608): B = 3910298194 (mod 9663676416), clock 30, endpoint 52255118 + 129140163 z. -/
def route620 : Chain :=
  ⟨⟨3910298194, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3910298194 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 3394606 (mod 8388608): B = 3910586194 (mod 9663676416), clock 30, endpoint 470330696 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨3910586194, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3910586194 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 3394778 (mod 8388608): B = 3910784338 (mod 9663676416), clock 30, endpoint 1411063580 + 3486784401 z. -/
def route622 : Chain :=
  ⟨⟨3910784338, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3910784338 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 3395432 (mod 8388608): B = 3911537746 (mod 9663676416), clock 30, endpoint 156815048 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨3911537746, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3911537746 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 3395494 (mod 8388608): B = 3911609170 (mod 9663676416), clock 30, endpoint 1411361192 + 3486784401 z. -/
def route624 : Chain :=
  ⟨⟨3911609170, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3911609170 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 3395603 (mod 8388608): B = 3911734738 (mod 9663676416), clock 30, endpoint 1411406498 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨3911734738, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3911734738 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 3396510 (mod 8388608): B = 3912779602 (mod 9663676416), clock 30, endpoint 1411783499 + 3486784401 z. -/
def route626 : Chain :=
  ⟨⟨3912779602, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3912779602 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 3397023 (mod 8388608): B = 3913370578 (mod 9663676416), clock 30, endpoint 470665577 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨3913370578, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3913370578 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 3397439 (mod 8388608): B = 3913849810 (mod 9663676416), clock 30, endpoint 156907739 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨3913849810, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3913849810 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 3397678 (mod 8388608): B = 3914125138 (mod 9663676416), clock 30, endpoint 1412268986 + 3486784401 z. -/
def route629 : Chain :=
  ⟨⟨3914125138, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3914125138 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 3398110 (mod 8388608): B = 3914622802 (mod 9663676416), clock 30, endpoint 17437637 + 43046721 z. -/
def route630 : Chain :=
  ⟨⟨3914622802, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3914622802 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 3398565 (mod 8388608): B = 3915146962 (mod 9663676416), clock 30, endpoint 470879225 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨3915146962, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3915146962 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 3399134 (mod 8388608): B = 3915802450 (mod 9663676416), clock 30, endpoint 156986021 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨3915802450, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3915802450 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 3399187 (mod 8388608): B = 3915863506 (mod 9663676416), clock 30, endpoint 156988469 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨3915863506, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3915863506 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 3399298 (mod 8388608): B = 3915991378 (mod 9663676416), clock 30, endpoint 470980784 + 1162261467 z. -/
def route634 : Chain :=
  ⟨⟨3915991378, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3915991378 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 3399526 (mod 8388608): B = 3916254034 (mod 9663676416), clock 30, endpoint 471012374 + 1162261467 z. -/
def route635 : Chain :=
  ⟨⟨3916254034, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3916254034 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 3399678 (mod 8388608): B = 3916429138 (mod 9663676416), clock 30, endpoint 471033434 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨3916429138, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3916429138 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 3399939 (mod 8388608): B = 3916729810 (mod 9663676416), clock 30, endpoint 471069596 + 1162261467 z. -/
def route637 : Chain :=
  ⟨⟨3916729810, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3916729810 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 3400278 (mod 8388608): B = 3917120338 (mod 9663676416), clock 30, endpoint 1413349694 + 3486784401 z. -/
def route638 : Chain :=
  ⟨⟨3917120338, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3917120338 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 3400519 (mod 8388608): B = 3917397970 (mod 9663676416), clock 30, endpoint 52349996 + 129140163 z. -/
def route639 : Chain :=
  ⟨⟨3917397970, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3917397970 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 3400586 (mod 8388608): B = 3917475154 (mod 9663676416), clock 30, endpoint 157053080 + 387420489 z. -/
def route640 : Chain :=
  ⟨⟨3917475154, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3917475154 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 3400846 (mod 8388608): B = 3917774674 (mod 9663676416), clock 30, endpoint 471195263 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨3917774674, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3917774674 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 3402481 (mod 8388608): B = 3919658194 (mod 9663676416), clock 30, endpoint 52380200 + 129140163 z. -/
def route642 : Chain :=
  ⟨⟨3919658194, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3919658194 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 3403111 (mod 8388608): B = 3920383954 (mod 9663676416), clock 30, endpoint 471509084 + 1162261467 z. -/
def route643 : Chain :=
  ⟨⟨3920383954, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3920383954 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 3403187 (mod 8388608): B = 3920471506 (mod 9663676416), clock 30, endpoint 471519614 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨3920471506, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3920471506 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 3403461 (mod 8388608): B = 3920787154 (mod 9663676416), clock 30, endpoint 17465096 + 43046721 z. -/
def route645 : Chain :=
  ⟨⟨3920787154, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3920787154 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 3403505 (mod 8388608): B = 3920837842 (mod 9663676416), clock 30, endpoint 12732219191 + 31381059609 z. -/
def route646 : Chain :=
  ⟨⟨3920837842, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3920837842 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 3404122 (mod 8388608): B = 3921548626 (mod 9663676416), clock 30, endpoint 471649160 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨3921548626, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3921548626 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 3404167 (mod 8388608): B = 3921600466 (mod 9663676416), clock 30, endpoint 52406156 + 129140163 z. -/
def route648 : Chain :=
  ⟨⟨3921600466, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3921600466 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 3404255 (mod 8388608): B = 3921701842 (mod 9663676416), clock 30, endpoint 1415002763 + 3486784401 z. -/
def route649 : Chain :=
  ⟨⟨3921701842, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3921701842 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 3404367 (mod 8388608): B = 3921830866 (mod 9663676416), clock 30, endpoint 471683108 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨3921830866, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3921830866 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 3404655 (mod 8388608): B = 3922162642 (mod 9663676416), clock 30, endpoint 1415169026 + 3486784401 z. -/
def route651 : Chain :=
  ⟨⟨3922162642, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3922162642 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 3404761 (mod 8388608): B = 3922284754 (mod 9663676416), clock 30, endpoint 52415300 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨3922284754, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3922284754 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 3404951 (mod 8388608): B = 3922503634 (mod 9663676416), clock 30, endpoint 52418225 + 129140163 z. -/
def route653 : Chain :=
  ⟨⟨3922503634, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3922503634 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 3405103 (mod 8388608): B = 3922678738 (mod 9663676416), clock 30, endpoint 52420565 + 129140163 z. -/
def route654 : Chain :=
  ⟨⟨3922678738, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3922678738 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 3406370 (mod 8388608): B = 3924138322 (mod 9663676416), clock 30, endpoint 157320209 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨3924138322, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3924138322 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 3406440 (mod 8388608): B = 3924218962 (mod 9663676416), clock 30, endpoint 471970325 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨3924218962, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3924218962 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 3406760 (mod 8388608): B = 3924587602 (mod 9663676416), clock 30, endpoint 17482025 + 43046721 z. -/
def route657 : Chain :=
  ⟨⟨3924587602, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3924587602 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 3406896 (mod 8388608): B = 3924744274 (mod 9663676416), clock 30, endpoint 52448168 + 129140163 z. -/
def route658 : Chain :=
  ⟨⟨3924744274, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3924744274 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 3407269 (mod 8388608): B = 3925173970 (mod 9663676416), clock 30, endpoint 52453910 + 129140163 z. -/
def route659 : Chain :=
  ⟨⟨3925173970, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925173970 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 3407304 (mod 8388608): B = 3925214290 (mod 9663676416), clock 30, endpoint 472090034 + 1162261467 z. -/
def route660 : Chain :=
  ⟨⟨3925214290, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925214290 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 3407630 (mod 8388608): B = 3925589842 (mod 9663676416), clock 30, endpoint 157378403 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨3925589842, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925589842 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 3407890 (mod 8388608): B = 3925889362 (mod 9663676416), clock 30, endpoint 157390409 + 387420489 z. -/
def route662 : Chain :=
  ⟨⟨3925889362, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925889362 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 3407905 (mod 8388608): B = 3925906642 (mod 9663676416), clock 30, endpoint 157391102 + 387420489 z. -/
def route663 : Chain :=
  ⟨⟨3925906642, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925906642 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 3407943 (mod 8388608): B = 3925950418 (mod 9663676416), clock 30, endpoint 52464287 + 129140163 z. -/
def route664 : Chain :=
  ⟨⟨3925950418, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925950418 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 3408293 (mod 8388608): B = 3926353618 (mod 9663676416), clock 30, endpoint 1416681191 + 3486784401 z. -/
def route665 : Chain :=
  ⟨⟨3926353618, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926353618 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 3408487 (mod 8388608): B = 3926577106 (mod 9663676416), clock 30, endpoint 472253942 + 1162261467 z. -/
def route666 : Chain :=
  ⟨⟨3926577106, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926577106 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 3408493 (mod 8388608): B = 3926584018 (mod 9663676416), clock 30, endpoint 52472753 + 129140163 z. -/
def route667 : Chain :=
  ⟨⟨3926584018, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926584018 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 3409086 (mod 8388608): B = 3927267154 (mod 9663676416), clock 30, endpoint 52481882 + 129140163 z. -/
def route668 : Chain :=
  ⟨⟨3927267154, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3927267154 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 3409162 (mod 8388608): B = 3927354706 (mod 9663676416), clock 30, endpoint 52483052 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨3927354706, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3927354706 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 3409555 (mod 8388608): B = 3927807442 (mod 9663676416), clock 30, endpoint 1417205747 + 3486784401 z. -/
def route670 : Chain :=
  ⟨⟨3927807442, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3927807442 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 3409846 (mod 8388608): B = 3928142674 (mod 9663676416), clock 30, endpoint 52493582 + 129140163 z. -/
def route671 : Chain :=
  ⟨⟨3928142674, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3928142674 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 3410688 (mod 8388608): B = 3929112658 (mod 9663676416), clock 30, endpoint 472558895 + 1162261467 z. -/
def route672 : Chain :=
  ⟨⟨3929112658, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3929112658 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 3410704 (mod 8388608): B = 3929131090 (mod 9663676416), clock 30, endpoint 472561112 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨3929131090, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3929131090 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 3411086 (mod 8388608): B = 3929571154 (mod 9663676416), clock 30, endpoint 472614041 + 1162261467 z. -/
def route674 : Chain :=
  ⟨⟨3929571154, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3929571154 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 3411264 (mod 8388608): B = 3929776210 (mod 9663676416), clock 30, endpoint 157546235 + 387420489 z. -/
def route675 : Chain :=
  ⟨⟨3929776210, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3929776210 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 3411888 (mod 8388608): B = 3930495058 (mod 9663676416), clock 30, endpoint 157575053 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨3930495058, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3930495058 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 3413190 (mod 8388608): B = 3931994962 (mod 9663676416), clock 30, endpoint 52545062 + 129140163 z. -/
def route677 : Chain :=
  ⟨⟨3931994962, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3931994962 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 3413646 (mod 8388608): B = 3932520274 (mod 9663676416), clock 30, endpoint 52552082 + 129140163 z. -/
def route678 : Chain :=
  ⟨⟨3932520274, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3932520274 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 3413758 (mod 8388608): B = 3932649298 (mod 9663676416), clock 30, endpoint 1418952755 + 3486784401 z. -/
def route679 : Chain :=
  ⟨⟨3932649298, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3932649298 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 3413955 (mod 8388608): B = 3932876242 (mod 9663676416), clock 30, endpoint 157670516 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨3932876242, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3932876242 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 3414195 (mod 8388608): B = 3933152722 (mod 9663676416), clock 30, endpoint 473044799 + 1162261467 z. -/
def route681 : Chain :=
  ⟨⟨3933152722, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3933152722 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 3414983 (mod 8388608): B = 3934060498 (mod 9663676416), clock 30, endpoint 52572665 + 129140163 z. -/
def route682 : Chain :=
  ⟨⟨3934060498, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3934060498 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 3415103 (mod 8388608): B = 3934198738 (mod 9663676416), clock 30, endpoint 157723535 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨3934198738, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3934198738 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 3415206 (mod 8388608): B = 3934317394 (mod 9663676416), clock 30, endpoint 473184875 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨3934317394, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3934317394 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 3415787 (mod 8388608): B = 3934986706 (mod 9663676416), clock 30, endpoint 157755125 + 387420489 z. -/
def route685 : Chain :=
  ⟨⟨3934986706, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3934986706 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 3415801 (mod 8388608): B = 3935002834 (mod 9663676416), clock 30, endpoint 17528420 + 43046721 z. -/
def route686 : Chain :=
  ⟨⟨3935002834, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3935002834 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 3416319 (mod 8388608): B = 3935599570 (mod 9663676416), clock 30, endpoint 157779695 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨3935599570, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3935599570 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 3417140 (mod 8388608): B = 3936545362 (mod 9663676416), clock 30, endpoint 157817612 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨3936545362, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3936545362 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 3417263 (mod 8388608): B = 3936687058 (mod 9663676416), clock 30, endpoint 52607765 + 129140163 z. -/
def route689 : Chain :=
  ⟨⟨3936687058, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3936687058 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 3417383 (mod 8388608): B = 3936825298 (mod 9663676416), clock 30, endpoint 157828835 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨3936825298, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3936825298 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 3417573 (mod 8388608): B = 3937044178 (mod 9663676416), clock 30, endpoint 157837610 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨3937044178, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3937044178 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 3417710 (mod 8388608): B = 3937202002 (mod 9663676416), clock 30, endpoint 157843937 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨3937202002, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3937202002 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 3417971 (mod 8388608): B = 3937502674 (mod 9663676416), clock 30, endpoint 52618664 + 129140163 z. -/
def route693 : Chain :=
  ⟨⟨3937502674, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3937502674 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 3417983 (mod 8388608): B = 3937516498 (mod 9663676416), clock 30, endpoint 157856546 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨3937516498, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3937516498 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 3418645 (mod 8388608): B = 3938279122 (mod 9663676416), clock 30, endpoint 52629041 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨3938279122, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3938279122 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 3418713 (mod 8388608): B = 3938357458 (mod 9663676416), clock 30, endpoint 157890260 + 387420489 z. -/
def route696 : Chain :=
  ⟨⟨3938357458, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3938357458 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 3419087 (mod 8388608): B = 3938788306 (mod 9663676416), clock 30, endpoint 52635845 + 129140163 z. -/
def route697 : Chain :=
  ⟨⟨3938788306, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3938788306 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 3420145 (mod 8388608): B = 3940007122 (mod 9663676416), clock 30, endpoint 1421607554 + 3486784401 z. -/
def route698 : Chain :=
  ⟨⟨3940007122, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3940007122 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 3420294 (mod 8388608): B = 3940178770 (mod 9663676416), clock 30, endpoint 157963277 + 387420489 z. -/
def route699 : Chain :=
  ⟨⟨3940178770, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3940178770 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 3420598 (mod 8388608): B = 3940528978 (mod 9663676416), clock 30, endpoint 157977317 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨3940528978, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3940528978 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 3420719 (mod 8388608): B = 3940668370 (mod 9663676416), clock 30, endpoint 157982906 + 387420489 z. -/
def route701 : Chain :=
  ⟨⟨3940668370, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3940668370 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 3420850 (mod 8388608): B = 3940819282 (mod 9663676416), clock 30, endpoint 473966864 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨3940819282, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3940819282 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 3421170 (mod 8388608): B = 3941187922 (mod 9663676416), clock 30, endpoint 474011201 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨3941187922, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3941187922 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 3421814 (mod 8388608): B = 3941929810 (mod 9663676416), clock 30, endpoint 158033477 + 387420489 z. -/
def route704 : Chain :=
  ⟨⟨3941929810, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3941929810 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 3421863 (mod 8388608): B = 3941986258 (mod 9663676416), clock 30, endpoint 1422321653 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨3941986258, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3941986258 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 3422186 (mod 8388608): B = 3942358354 (mod 9663676416), clock 30, endpoint 474151970 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨3942358354, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3942358354 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 3422194 (mod 8388608): B = 3942367570 (mod 9663676416), clock 30, endpoint 158051027 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨3942367570, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3942367570 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 3422354 (mod 8388608): B = 3942551890 (mod 9663676416), clock 30, endpoint 158058416 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨3942551890, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3942551890 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 3422414 (mod 8388608): B = 3942621010 (mod 9663676416), clock 30, endpoint 474183560 + 1162261467 z. -/
def route709 : Chain :=
  ⟨⟨3942621010, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3942621010 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 3422647 (mod 8388608): B = 3942889426 (mod 9663676416), clock 30, endpoint 474215843 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨3942889426, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3942889426 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 3422718 (mod 8388608): B = 3942971218 (mod 9663676416), clock 30, endpoint 474225680 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨3942971218, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3942971218 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 3422771 (mod 8388608): B = 3943032274 (mod 9663676416), clock 30, endpoint 158077676 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨3943032274, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3943032274 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 3422936 (mod 8388608): B = 3943222354 (mod 9663676416), clock 30, endpoint 4268302958 + 10460353203 z. -/
def route713 : Chain :=
  ⟨⟨3943222354, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3943222354 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 3423646 (mod 8388608): B = 3944040274 (mod 9663676416), clock 30, endpoint 158118086 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨3944040274, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944040274 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 3423768 (mod 8388608): B = 3944180818 (mod 9663676416), clock 30, endpoint 1423113479 + 3486784401 z. -/
def route715 : Chain :=
  ⟨⟨3944180818, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944180818 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 3423992 (mod 8388608): B = 3944438866 (mod 9663676416), clock 30, endpoint 474402197 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨3944438866, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944438866 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 3424094 (mod 8388608): B = 3944556370 (mod 9663676416), clock 30, endpoint 158138777 + 387420489 z. -/
def route717 : Chain :=
  ⟨⟨3944556370, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944556370 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 3424095 (mod 8388608): B = 3944557522 (mod 9663676416), clock 30, endpoint 1423249400 + 3486784401 z. -/
def route718 : Chain :=
  ⟨⟨3944557522, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944557522 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 3424162 (mod 8388608): B = 3944634706 (mod 9663676416), clock 30, endpoint 474425750 + 1162261467 z. -/
def route719 : Chain :=
  ⟨⟨3944634706, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944634706 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 3424623 (mod 8388608): B = 3945165778 (mod 9663676416), clock 30, endpoint 474489623 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨3945165778, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3945165778 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 3424710 (mod 8388608): B = 3945266002 (mod 9663676416), clock 30, endpoint 158167226 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨3945266002, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3945266002 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 3425303 (mod 8388608): B = 3945949138 (mod 9663676416), clock 30, endpoint 158194613 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨3945949138, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3945949138 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 3425350 (mod 8388608): B = 3946003282 (mod 9663676416), clock 30, endpoint 52732262 + 129140163 z. -/
def route723 : Chain :=
  ⟨⟨3946003282, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3946003282 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 3426056 (mod 8388608): B = 3946816594 (mod 9663676416), clock 30, endpoint 12816580529 + 31381059609 z. -/
def route724 : Chain :=
  ⟨⟨3946816594, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3946816594 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 3426058 (mod 8388608): B = 3946818898 (mod 9663676416), clock 30, endpoint 52743161 + 129140163 z. -/
def route725 : Chain :=
  ⟨⟨3946818898, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3946818898 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 3426417 (mod 8388608): B = 3947232466 (mod 9663676416), clock 30, endpoint 4272643667 + 10460353203 z. -/
def route726 : Chain :=
  ⟨⟨3947232466, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3947232466 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 3426498 (mod 8388608): B = 3947325778 (mod 9663676416), clock 30, endpoint 474749408 + 1162261467 z. -/
def route727 : Chain :=
  ⟨⟨3947325778, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3947325778 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 3426536 (mod 8388608): B = 3947369554 (mod 9663676416), clock 30, endpoint 474754673 + 1162261467 z. -/
def route728 : Chain :=
  ⟨⟨3947369554, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3947369554 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 3426759 (mod 8388608): B = 3947626450 (mod 9663676416), clock 30, endpoint 4273070132 + 10460353203 z. -/
def route729 : Chain :=
  ⟨⟨3947626450, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3947626450 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 3427160 (mod 8388608): B = 3948088402 (mod 9663676416), clock 30, endpoint 52760126 + 129140163 z. -/
def route730 : Chain :=
  ⟨⟨3948088402, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3948088402 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 3429318 (mod 8388608): B = 3950574418 (mod 9663676416), clock 30, endpoint 17597783 + 43046721 z. -/
def route731 : Chain :=
  ⟨⟨3950574418, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3950574418 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 3429711 (mod 8388608): B = 3951027154 (mod 9663676416), clock 30, endpoint 158398193 + 387420489 z. -/
def route732 : Chain :=
  ⟨⟨3951027154, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3951027154 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 3429787 (mod 8388608): B = 3951114706 (mod 9663676416), clock 30, endpoint 158401703 + 387420489 z. -/
def route733 : Chain :=
  ⟨⟨3951114706, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3951114706 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 3430129 (mod 8388608): B = 3951508690 (mod 9663676416), clock 30, endpoint 158417498 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨3951508690, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3951508690 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 3430265 (mod 8388608): B = 3951665362 (mod 9663676416), clock 30, endpoint 17602643 + 43046721 z. -/
def route735 : Chain :=
  ⟨⟨3951665362, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3951665362 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 3430734 (mod 8388608): B = 3952205650 (mod 9663676416), clock 30, endpoint 475336316 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨3952205650, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952205650 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 3430810 (mod 8388608): B = 3952293202 (mod 9663676416), clock 30, endpoint 475346846 + 1162261467 z. -/
def route737 : Chain :=
  ⟨⟨3952293202, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952293202 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 3430919 (mod 8388608): B = 3952418770 (mod 9663676416), clock 30, endpoint 475361948 + 1162261467 z. -/
def route738 : Chain :=
  ⟨⟨3952418770, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952418770 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 3430962 (mod 8388608): B = 3952468306 (mod 9663676416), clock 30, endpoint 475367906 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨3952468306, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952468306 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 3431011 (mod 8388608): B = 3952524754 (mod 9663676416), clock 30, endpoint 158458232 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨3952524754, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952524754 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 3431021 (mod 8388608): B = 3952536274 (mod 9663676416), clock 30, endpoint 17606522 + 43046721 z. -/
def route741 : Chain :=
  ⟨⟨3952536274, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952536274 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 3431167 (mod 8388608): B = 3952704466 (mod 9663676416), clock 30, endpoint 475396310 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨3952704466, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3952704466 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 3431489 (mod 8388608): B = 3953075410 (mod 9663676416), clock 30, endpoint 475440923 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨3953075410, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3953075410 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 3431847 (mod 8388608): B = 3953487826 (mod 9663676416), clock 30, endpoint 158496842 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨3953487826, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3953487826 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 3432136 (mod 8388608): B = 3953820754 (mod 9663676416), clock 30, endpoint 158510189 + 387420489 z. -/
def route745 : Chain :=
  ⟨⟨3953820754, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3953820754 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 3432411 (mod 8388608): B = 3954137554 (mod 9663676416), clock 30, endpoint 52840964 + 129140163 z. -/
def route746 : Chain :=
  ⟨⟨3954137554, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3954137554 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 3432421 (mod 8388608): B = 3954149074 (mod 9663676416), clock 30, endpoint 475570055 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨3954149074, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3954149074 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 3432706 (mod 8388608): B = 3954477394 (mod 9663676416), clock 30, endpoint 158536514 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨3954477394, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3954477394 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 3432856 (mod 8388608): B = 3954650194 (mod 9663676416), clock 30, endpoint 1426890971 + 3486784401 z. -/
def route749 : Chain :=
  ⟨⟨3954650194, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3954650194 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 3433080 (mod 8388608): B = 3954908242 (mod 9663676416), clock 30, endpoint 475661360 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨3954908242, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3954908242 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 3433199 (mod 8388608): B = 3955045330 (mod 9663676416), clock 30, endpoint 475677848 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨3955045330, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3955045330 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 3433630 (mod 8388608): B = 3955541842 (mod 9663676416), clock 30, endpoint 38534742623 + 94143178827 z. -/
def route752 : Chain :=
  ⟨⟨3955541842, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3955541842 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 3433751 (mod 8388608): B = 3955681234 (mod 9663676416), clock 30, endpoint 475754330 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨3955681234, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3955681234 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 3433861 (mod 8388608): B = 3955807954 (mod 9663676416), clock 30, endpoint 158589857 + 387420489 z. -/
def route754 : Chain :=
  ⟨⟨3955807954, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3955807954 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 3433934 (mod 8388608): B = 3955892050 (mod 9663676416), clock 30, endpoint 4282017149 + 10460353203 z. -/
def route755 : Chain :=
  ⟨⟨3955892050, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3955892050 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 3434121 (mod 8388608): B = 3956107474 (mod 9663676416), clock 30, endpoint 52867289 + 129140163 z. -/
def route756 : Chain :=
  ⟨⟨3956107474, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3956107474 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 3434487 (mod 8388608): B = 3956529106 (mod 9663676416), clock 30, endpoint 52872923 + 129140163 z. -/
def route757 : Chain :=
  ⟨⟨3956529106, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3956529106 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 3434499 (mod 8388608): B = 3956542930 (mod 9663676416), clock 30, endpoint 158619323 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨3956542930, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3956542930 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 3435155 (mod 8388608): B = 3957298642 (mod 9663676416), clock 30, endpoint 475948856 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨3957298642, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3957298642 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 3435366 (mod 8388608): B = 3957541714 (mod 9663676416), clock 30, endpoint 158659364 + 387420489 z. -/
def route760 : Chain :=
  ⟨⟨3957541714, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3957541714 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 3435475 (mod 8388608): B = 3957667282 (mod 9663676416), clock 30, endpoint 52888133 + 129140163 z. -/
def route761 : Chain :=
  ⟨⟨3957667282, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3957667282 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 3435503 (mod 8388608): B = 3957699538 (mod 9663676416), clock 30, endpoint 52888565 + 129140163 z. -/
def route762 : Chain :=
  ⟨⟨3957699538, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3957699538 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 3437002 (mod 8388608): B = 3959426386 (mod 9663676416), clock 30, endpoint 476204762 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨3959426386, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3959426386 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 3437016 (mod 8388608): B = 3959442514 (mod 9663676416), clock 30, endpoint 1428620105 + 3486784401 z. -/
def route764 : Chain :=
  ⟨⟨3959442514, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3959442514 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 3437205 (mod 8388608): B = 3959660242 (mod 9663676416), clock 30, endpoint 17638256 + 43046721 z. -/
def route765 : Chain :=
  ⟨⟨3959660242, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3959660242 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 3437907 (mod 8388608): B = 3960468946 (mod 9663676416), clock 30, endpoint 52925573 + 129140163 z. -/
def route766 : Chain :=
  ⟨⟨3960468946, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960468946 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 3438026 (mod 8388608): B = 3960606034 (mod 9663676416), clock 30, endpoint 158782214 + 387420489 z. -/
def route767 : Chain :=
  ⟨⟨3960606034, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960606034 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 3438135 (mod 8388608): B = 3960731602 (mod 9663676416), clock 30, endpoint 52929083 + 129140163 z. -/
def route768 : Chain :=
  ⟨⟨3960731602, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960731602 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 3438203 (mod 8388608): B = 3960809938 (mod 9663676416), clock 30, endpoint 17643377 + 43046721 z. -/
def route769 : Chain :=
  ⟨⟨3960809938, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960809938 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 3438218 (mod 8388608): B = 3960827218 (mod 9663676416), clock 30, endpoint 52930361 + 129140163 z. -/
def route770 : Chain :=
  ⟨⟨3960827218, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960827218 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 3438249 (mod 8388608): B = 3960862930 (mod 9663676416), clock 30, endpoint 52930838 + 129140163 z. -/
def route771 : Chain :=
  ⟨⟨3960862930, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960862930 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 3438452 (mod 8388608): B = 3961096786 (mod 9663676416), clock 30, endpoint 158801888 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨3961096786, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3961096786 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 3438456 (mod 8388608): B = 3961101394 (mod 9663676416), clock 30, endpoint 476406218 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨3961101394, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3961101394 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 3438550 (mod 8388608): B = 3961209682 (mod 9663676416), clock 30, endpoint 476419241 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨3961209682, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3961209682 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 3439006 (mod 8388608): B = 3961734994 (mod 9663676416), clock 30, endpoint 476482421 + 1162261467 z. -/
def route775 : Chain :=
  ⟨⟨3961734994, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3961734994 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 3439344 (mod 8388608): B = 3962124370 (mod 9663676416), clock 30, endpoint 476529257 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨3962124370, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3962124370 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 3439678 (mod 8388608): B = 3962509138 (mod 9663676416), clock 30, endpoint 17650946 + 43046721 z. -/
def route777 : Chain :=
  ⟨⟨3962509138, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3962509138 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 3439710 (mod 8388608): B = 3962546002 (mod 9663676416), clock 30, endpoint 476579963 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨3962546002, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3962546002 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 3439845 (mod 8388608): B = 3962701522 (mod 9663676416), clock 30, endpoint 52955408 + 129140163 z. -/
def route779 : Chain :=
  ⟨⟨3962701522, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3962701522 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 3439941 (mod 8388608): B = 3962812114 (mod 9663676416), clock 30, endpoint 17652296 + 43046721 z. -/
def route780 : Chain :=
  ⟨⟨3962812114, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3962812114 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 3440301 (mod 8388608): B = 3963226834 (mod 9663676416), clock 30, endpoint 52962428 + 129140163 z. -/
def route781 : Chain :=
  ⟨⟨3963226834, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3963226834 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 3440386 (mod 8388608): B = 3963324754 (mod 9663676416), clock 30, endpoint 476673623 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨3963324754, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3963324754 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 3440687 (mod 8388608): B = 3963671506 (mod 9663676416), clock 30, endpoint 1430145983 + 3486784401 z. -/
def route783 : Chain :=
  ⟨⟨3963671506, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3963671506 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 3440983 (mod 8388608): B = 3964012498 (mod 9663676416), clock 30, endpoint 1430269022 + 3486784401 z. -/
def route784 : Chain :=
  ⟨⟨3964012498, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3964012498 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 3441154 (mod 8388608): B = 3964209490 (mod 9663676416), clock 30, endpoint 476780033 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨3964209490, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3964209490 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 3441496 (mod 8388608): B = 3964603474 (mod 9663676416), clock 30, endpoint 476827418 + 1162261467 z. -/
def route786 : Chain :=
  ⟨⟨3964603474, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3964603474 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 3442808 (mod 8388608): B = 3966114898 (mod 9663676416), clock 30, endpoint 477009197 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨3966114898, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3966114898 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 3442882 (mod 8388608): B = 3966200146 (mod 9663676416), clock 30, endpoint 1431058349 + 3486784401 z. -/
def route788 : Chain :=
  ⟨⟨3966200146, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3966200146 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 3442952 (mod 8388608): B = 3966280786 (mod 9663676416), clock 30, endpoint 1431087446 + 3486784401 z. -/
def route789 : Chain :=
  ⟨⟨3966280786, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3966280786 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 3443954 (mod 8388608): B = 3967435090 (mod 9663676416), clock 30, endpoint 159055994 + 387420489 z. -/
def route790 : Chain :=
  ⟨⟨3967435090, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3967435090 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 3444738 (mod 8388608): B = 3968338258 (mod 9663676416), clock 30, endpoint 1431829811 + 3486784401 z. -/
def route791 : Chain :=
  ⟨⟨3968338258, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3968338258 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 3444854 (mod 8388608): B = 3968471890 (mod 9663676416), clock 30, endpoint 53032520 + 129140163 z. -/
def route792 : Chain :=
  ⟨⟨3968471890, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3968471890 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 3445507 (mod 8388608): B = 3969224146 (mod 9663676416), clock 30, endpoint 53042573 + 129140163 z. -/
def route793 : Chain :=
  ⟨⟨3969224146, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3969224146 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 3445619 (mod 8388608): B = 3969353170 (mod 9663676416), clock 30, endpoint 159132890 + 387420489 z. -/
def route794 : Chain :=
  ⟨⟨3969353170, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3969353170 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 3445681 (mod 8388608): B = 3969424594 (mod 9663676416), clock 30, endpoint 477407258 + 1162261467 z. -/
def route795 : Chain :=
  ⟨⟨3969424594, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3969424594 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 3445811 (mod 8388608): B = 3969574354 (mod 9663676416), clock 30, endpoint 477425270 + 1162261467 z. -/
def route796 : Chain :=
  ⟨⟨3969574354, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3969574354 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 3446023 (mod 8388608): B = 3969818578 (mod 9663676416), clock 30, endpoint 477454643 + 1162261467 z. -/
def route797 : Chain :=
  ⟨⟨3969818578, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3969818578 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 3446163 (mod 8388608): B = 3969979858 (mod 9663676416), clock 30, endpoint 4297266371 + 10460353203 z. -/
def route798 : Chain :=
  ⟨⟨3969979858, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3969979858 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 3446751 (mod 8388608): B = 3970657234 (mod 9663676416), clock 30, endpoint 477555509 + 1162261467 z. -/
def route799 : Chain :=
  ⟨⟨3970657234, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3970657234 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 3447022 (mod 8388608): B = 3970969426 (mod 9663676416), clock 30, endpoint 477593057 + 1162261467 z. -/
def route800 : Chain :=
  ⟨⟨3970969426, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3970969426 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 3447147 (mod 8388608): B = 3971113426 (mod 9663676416), clock 30, endpoint 159203459 + 387420489 z. -/
def route801 : Chain :=
  ⟨⟨3971113426, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3971113426 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 3447326 (mod 8388608): B = 3971319634 (mod 9663676416), clock 30, endpoint 477635177 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨3971319634, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3971319634 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 3447934 (mod 8388608): B = 3972020050 (mod 9663676416), clock 30, endpoint 477719417 + 1162261467 z. -/
def route803 : Chain :=
  ⟨⟨3972020050, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3972020050 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 3448135 (mod 8388608): B = 3972251602 (mod 9663676416), clock 30, endpoint 159249089 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨3972251602, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3972251602 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 3448895 (mod 8388608): B = 3973127122 (mod 9663676416), clock 30, endpoint 159284189 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨3973127122, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3973127122 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 3449047 (mod 8388608): B = 3973302226 (mod 9663676416), clock 30, endpoint 159291209 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨3973302226, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3973302226 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 3449517 (mod 8388608): B = 3973843666 (mod 9663676416), clock 30, endpoint 17701436 + 43046721 z. -/
def route807 : Chain :=
  ⟨⟨3973843666, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3973843666 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 3449589 (mod 8388608): B = 3973926610 (mod 9663676416), clock 30, endpoint 17701805 + 43046721 z. -/
def route808 : Chain :=
  ⟨⟨3973926610, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3973926610 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 3449749 (mod 8388608): B = 3974110930 (mod 9663676416), clock 30, endpoint 53107877 + 129140163 z. -/
def route809 : Chain :=
  ⟨⟨3974110930, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3974110930 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 3450319 (mod 8388608): B = 3974767570 (mod 9663676416), clock 30, endpoint 53116652 + 129140163 z. -/
def route810 : Chain :=
  ⟨⟨3974767570, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3974767570 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 3451039 (mod 8388608): B = 3975597010 (mod 9663676416), clock 30, endpoint 1434448865 + 3486784401 z. -/
def route811 : Chain :=
  ⟨⟨3975597010, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3975597010 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 3451225 (mod 8388608): B = 3975811282 (mod 9663676416), clock 30, endpoint 478175393 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨3975811282, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3975811282 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 3451536 (mod 8388608): B = 3976169554 (mod 9663676416), clock 30, endpoint 478218482 + 1162261467 z. -/
def route813 : Chain :=
  ⟨⟨3976169554, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3976169554 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 3451909 (mod 8388608): B = 3976599250 (mod 9663676416), clock 30, endpoint 478270163 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨3976599250, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3976599250 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 3451983 (mod 8388608): B = 3976684498 (mod 9663676416), clock 30, endpoint 17714090 + 43046721 z. -/
def route815 : Chain :=
  ⟨⟨3976684498, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3976684498 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 3451994 (mod 8388608): B = 3976697170 (mod 9663676416), clock 30, endpoint 1434845816 + 3486784401 z. -/
def route816 : Chain :=
  ⟨⟨3976697170, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3976697170 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 3453262 (mod 8388608): B = 3978157906 (mod 9663676416), clock 30, endpoint 478457624 + 1162261467 z. -/
def route817 : Chain :=
  ⟨⟨3978157906, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978157906 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 3453283 (mod 8388608): B = 3978182098 (mod 9663676416), clock 30, endpoint 53162282 + 129140163 z. -/
def route818 : Chain :=
  ⟨⟨3978182098, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978182098 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 3453295 (mod 8388608): B = 3978195922 (mod 9663676416), clock 30, endpoint 159487400 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨3978195922, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978195922 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 3453364 (mod 8388608): B = 3978275410 (mod 9663676416), clock 30, endpoint 159490586 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨3978275410, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978275410 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 3453448 (mod 8388608): B = 3978372178 (mod 9663676416), clock 30, endpoint 159494465 + 387420489 z. -/
def route821 : Chain :=
  ⟨⟨3978372178, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978372178 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 3453494 (mod 8388608): B = 3978425170 (mod 9663676416), clock 30, endpoint 1435469303 + 3486784401 z. -/
def route822 : Chain :=
  ⟨⟨3978425170, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978425170 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 3453642 (mod 8388608): B = 3978595666 (mod 9663676416), clock 30, endpoint 478510274 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨3978595666, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978595666 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 3453768 (mod 8388608): B = 3978740818 (mod 9663676416), clock 30, endpoint 478527731 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨3978740818, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978740818 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 3453829 (mod 8388608): B = 3978811090 (mod 9663676416), clock 30, endpoint 53170688 + 129140163 z. -/
def route825 : Chain :=
  ⟨⟨3978811090, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978811090 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 3454018 (mod 8388608): B = 3979028818 (mod 9663676416), clock 30, endpoint 159520790 + 387420489 z. -/
def route826 : Chain :=
  ⟨⟨3979028818, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3979028818 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 3454402 (mod 8388608): B = 3979471186 (mod 9663676416), clock 30, endpoint 478615574 + 1162261467 z. -/
def route827 : Chain :=
  ⟨⟨3979471186, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3979471186 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 3454474 (mod 8388608): B = 3979554130 (mod 9663676416), clock 30, endpoint 159541850 + 387420489 z. -/
def route828 : Chain :=
  ⟨⟨3979554130, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3979554130 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 3454598 (mod 8388608): B = 3979696978 (mod 9663676416), clock 30, endpoint 17727509 + 43046721 z. -/
def route829 : Chain :=
  ⟨⟨3979696978, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3979696978 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 3454741 (mod 8388608): B = 3979861714 (mod 9663676416), clock 30, endpoint 53184728 + 129140163 z. -/
def route830 : Chain :=
  ⟨⟨3979861714, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3979861714 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 3454765 (mod 8388608): B = 3979889362 (mod 9663676416), clock 30, endpoint 53185097 + 129140163 z. -/
def route831 : Chain :=
  ⟨⟨3979889362, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3979889362 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 3454777 (mod 8388608): B = 3979903186 (mod 9663676416), clock 30, endpoint 159555845 + 387420489 z. -/
def route832 : Chain :=
  ⟨⟨3979903186, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3979903186 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 3454995 (mod 8388608): B = 3980154322 (mod 9663676416), clock 30, endpoint 478697735 + 1162261467 z. -/
def route833 : Chain :=
  ⟨⟨3980154322, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3980154322 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 3455071 (mod 8388608): B = 3980241874 (mod 9663676416), clock 30, endpoint 478708265 + 1162261467 z. -/
def route834 : Chain :=
  ⟨⟨3980241874, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3980241874 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 3455337 (mod 8388608): B = 3980548306 (mod 9663676416), clock 30, endpoint 478745120 + 1162261467 z. -/
def route835 : Chain :=
  ⟨⟨3980548306, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3980548306 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 3455603 (mod 8388608): B = 3980854738 (mod 9663676416), clock 30, endpoint 478781975 + 1162261467 z. -/
def route836 : Chain :=
  ⟨⟨3980854738, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3980854738 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 3455614 (mod 8388608): B = 3980867410 (mod 9663676416), clock 30, endpoint 159594500 + 387420489 z. -/
def route837 : Chain :=
  ⟨⟨3980867410, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3980867410 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 3455791 (mod 8388608): B = 3981071314 (mod 9663676416), clock 30, endpoint 53200892 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨3981071314, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3981071314 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 3456815 (mod 8388608): B = 3982250962 (mod 9663676416), clock 30, endpoint 1436849705 + 3486784401 z. -/
def route839 : Chain :=
  ⟨⟨3982250962, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3982250962 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 3457045 (mod 8388608): B = 3982515922 (mod 9663676416), clock 30, endpoint 53220197 + 129140163 z. -/
def route840 : Chain :=
  ⟨⟨3982515922, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3982515922 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 3457199 (mod 8388608): B = 3982693330 (mod 9663676416), clock 30, endpoint 479003105 + 1162261467 z. -/
def route841 : Chain :=
  ⟨⟨3982693330, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3982693330 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 3459090 (mod 8388608): B = 3984871762 (mod 9663676416), clock 30, endpoint 53251679 + 129140163 z. -/
def route842 : Chain :=
  ⟨⟨3984871762, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3984871762 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 3459534 (mod 8388608): B = 3985383250 (mod 9663676416), clock 30, endpoint 1437979871 + 3486784401 z. -/
def route843 : Chain :=
  ⟨⟨3985383250, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3985383250 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 3459963 (mod 8388608): B = 3985877458 (mod 9663676416), clock 30, endpoint 17755040 + 43046721 z. -/
def route844 : Chain :=
  ⟨⟨3985877458, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3985877458 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 3460186 (mod 8388608): B = 3986134354 (mod 9663676416), clock 30, endpoint 1438250879 + 3486784401 z. -/
def route845 : Chain :=
  ⟨⟨3986134354, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3986134354 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 3460490 (mod 8388608): B = 3986484562 (mod 9663676416), clock 30, endpoint 1438377239 + 3486784401 z. -/
def route846 : Chain :=
  ⟨⟨3986484562, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3986484562 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 3460881 (mod 8388608): B = 3986934994 (mod 9663676416), clock 30, endpoint 159837752 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨3986934994, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3986934994 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 3461163 (mod 8388608): B = 3987259858 (mod 9663676416), clock 30, endpoint 1438656977 + 3486784401 z. -/
def route848 : Chain :=
  ⟨⟨3987259858, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3987259858 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 3461503 (mod 8388608): B = 3987651538 (mod 9663676416), clock 30, endpoint 159866480 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨3987651538, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3987651538 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 3461795 (mod 8388608): B = 3987987922 (mod 9663676416), clock 30, endpoint 53293322 + 129140163 z. -/
def route850 : Chain :=
  ⟨⟨3987987922, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3987987922 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 3461855 (mod 8388608): B = 3988057042 (mod 9663676416), clock 30, endpoint 479648204 + 1162261467 z. -/
def route851 : Chain :=
  ⟨⟨3988057042, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988057042 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 3461931 (mod 8388608): B = 3988144594 (mod 9663676416), clock 30, endpoint 479658734 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨3988144594, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988144594 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 3462282 (mod 8388608): B = 3988548946 (mod 9663676416), clock 30, endpoint 1439122097 + 3486784401 z. -/
def route853 : Chain :=
  ⟨⟨3988548946, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988548946 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 3462360 (mod 8388608): B = 3988638802 (mod 9663676416), clock 30, endpoint 479718173 + 1162261467 z. -/
def route854 : Chain :=
  ⟨⟨3988638802, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988638802 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 3462474 (mod 8388608): B = 3988770130 (mod 9663676416), clock 30, endpoint 479733968 + 1162261467 z. -/
def route855 : Chain :=
  ⟨⟨3988770130, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988770130 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 3462559 (mod 8388608): B = 3988868050 (mod 9663676416), clock 30, endpoint 1439237234 + 3486784401 z. -/
def route856 : Chain :=
  ⟨⟨3988868050, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988868050 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 3462821 (mod 8388608): B = 3989169874 (mod 9663676416), clock 30, endpoint 53309117 + 129140163 z. -/
def route857 : Chain :=
  ⟨⟨3989169874, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989169874 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 3462979 (mod 8388608): B = 3989351890 (mod 9663676416), clock 30, endpoint 159934646 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨3989351890, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989351890 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 3463224 (mod 8388608): B = 3989634130 (mod 9663676416), clock 30, endpoint 479837882 + 1162261467 z. -/
def route859 : Chain :=
  ⟨⟨3989634130, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989634130 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 3463255 (mod 8388608): B = 3989669842 (mod 9663676416), clock 30, endpoint 17771933 + 43046721 z. -/
def route860 : Chain :=
  ⟨⟨3989669842, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989669842 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 3463275 (mod 8388608): B = 3989692882 (mod 9663676416), clock 30, endpoint 159948317 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨3989692882, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989692882 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 3463310 (mod 8388608): B = 3989733202 (mod 9663676416), clock 30, endpoint 479849798 + 1162261467 z. -/
def route862 : Chain :=
  ⟨⟨3989733202, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989733202 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 3463352 (mod 8388608): B = 3989781586 (mod 9663676416), clock 30, endpoint 1439566850 + 3486784401 z. -/
def route863 : Chain :=
  ⟨⟨3989781586, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989781586 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 3463731 (mod 8388608): B = 3990218194 (mod 9663676416), clock 30, endpoint 159969377 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨3990218194, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3990218194 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 3463738 (mod 8388608): B = 3990226258 (mod 9663676416), clock 30, endpoint 1439727293 + 3486784401 z. -/
def route865 : Chain :=
  ⟨⟨3990226258, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3990226258 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 3463815 (mod 8388608): B = 3990314962 (mod 9663676416), clock 30, endpoint 159973256 + 387420489 z. -/
def route866 : Chain :=
  ⟨⟨3990314962, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3990314962 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 3463922 (mod 8388608): B = 3990438226 (mod 9663676416), clock 30, endpoint 1439803775 + 3486784401 z. -/
def route867 : Chain :=
  ⟨⟨3990438226, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3990438226 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 3464142 (mod 8388608): B = 3990691666 (mod 9663676416), clock 30, endpoint 159988358 + 387420489 z. -/
def route868 : Chain :=
  ⟨⟨3990691666, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3990691666 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 3464256 (mod 8388608): B = 3990822994 (mod 9663676416), clock 30, endpoint 159993623 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨3990822994, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3990822994 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 3464537 (mod 8388608): B = 3991146706 (mod 9663676416), clock 30, endpoint 160006601 + 387420489 z. -/
def route870 : Chain :=
  ⟨⟨3991146706, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3991146706 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 3464965 (mod 8388608): B = 3991639762 (mod 9663676416), clock 30, endpoint 17780708 + 43046721 z. -/
def route871 : Chain :=
  ⟨⟨3991639762, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3991639762 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 3465083 (mod 8388608): B = 3991775698 (mod 9663676416), clock 30, endpoint 5927105 + 14348907 z. -/
def route872 : Chain :=
  ⟨⟨3991775698, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3991775698 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 3465271 (mod 8388608): B = 3991992274 (mod 9663676416), clock 30, endpoint 480121499 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨3991992274, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3991992274 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 3465543 (mod 8388608): B = 3992305618 (mod 9663676416), clock 30, endpoint 53351021 + 129140163 z. -/
def route874 : Chain :=
  ⟨⟨3992305618, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3992305618 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 3466141 (mod 8388608): B = 3992994514 (mod 9663676416), clock 30, endpoint 53360228 + 129140163 z. -/
def route875 : Chain :=
  ⟨⟨3992994514, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3992994514 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 3466151 (mod 8388608): B = 3993006034 (mod 9663676416), clock 30, endpoint 53360381 + 129140163 z. -/
def route876 : Chain :=
  ⟨⟨3993006034, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3993006034 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 3466719 (mod 8388608): B = 3993660370 (mod 9663676416), clock 30, endpoint 1440966368 + 3486784401 z. -/
def route877 : Chain :=
  ⟨⟨3993660370, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3993660370 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 3467238 (mod 8388608): B = 3994258258 (mod 9663676416), clock 30, endpoint 17792372 + 43046721 z. -/
def route878 : Chain :=
  ⟨⟨3994258258, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3994258258 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 3468089 (mod 8388608): B = 3995238610 (mod 9663676416), clock 30, endpoint 53390216 + 129140163 z. -/
def route879 : Chain :=
  ⟨⟨3995238610, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3995238610 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 3468650 (mod 8388608): B = 3995884882 (mod 9663676416), clock 30, endpoint 480589667 + 1162261467 z. -/
def route880 : Chain :=
  ⟨⟨3995884882, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3995884882 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 3469191 (mod 8388608): B = 3996508114 (mod 9663676416), clock 30, endpoint 53407181 + 129140163 z. -/
def route881 : Chain :=
  ⟨⟨3996508114, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3996508114 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 3469326 (mod 8388608): B = 3996663634 (mod 9663676416), clock 30, endpoint 1442049986 + 3486784401 z. -/
def route882 : Chain :=
  ⟨⟨3996663634, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3996663634 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 3469600 (mod 8388608): B = 3996979282 (mod 9663676416), clock 30, endpoint 480721292 + 1162261467 z. -/
def route883 : Chain :=
  ⟨⟨3996979282, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3996979282 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 3469799 (mod 8388608): B = 3997208530 (mod 9663676416), clock 30, endpoint 53416541 + 129140163 z. -/
def route884 : Chain :=
  ⟨⟨3997208530, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3997208530 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 3470190 (mod 8388608): B = 3997658962 (mod 9663676416), clock 30, endpoint 1442409113 + 3486784401 z. -/
def route885 : Chain :=
  ⟨⟨3997658962, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3997658962 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 3470648 (mod 8388608): B = 3998186578 (mod 9663676416), clock 30, endpoint 160288832 + 387420489 z. -/
def route886 : Chain :=
  ⟨⟨3998186578, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3998186578 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 3470893 (mod 8388608): B = 3998468818 (mod 9663676416), clock 30, endpoint 17811128 + 43046721 z. -/
def route887 : Chain :=
  ⟨⟨3998468818, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3998468818 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 3471283 (mod 8388608): B = 3998918098 (mod 9663676416), clock 30, endpoint 480954476 + 1162261467 z. -/
def route888 : Chain :=
  ⟨⟨3998918098, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3998918098 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 3471571 (mod 8388608): B = 3999249874 (mod 9663676416), clock 30, endpoint 480994382 + 1162261467 z. -/
def route889 : Chain :=
  ⟨⟨3999249874, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3999249874 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 3471598 (mod 8388608): B = 3999280978 (mod 9663676416), clock 30, endpoint 160332707 + 387420489 z. -/
def route890 : Chain :=
  ⟨⟨3999280978, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3999280978 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 3471890 (mod 8388608): B = 3999617362 (mod 9663676416), clock 30, endpoint 1443115730 + 3486784401 z. -/
def route891 : Chain :=
  ⟨⟨3999617362, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3999617362 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 3472176 (mod 8388608): B = 3999946834 (mod 9663676416), clock 30, endpoint 53453135 + 129140163 z. -/
def route892 : Chain :=
  ⟨⟨3999946834, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3999946834 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 3472261 (mod 8388608): B = 4000044754 (mod 9663676416), clock 30, endpoint 17818148 + 43046721 z. -/
def route893 : Chain :=
  ⟨⟨4000044754, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4000044754 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 3472528 (mod 8388608): B = 4000352338 (mod 9663676416), clock 30, endpoint 53458553 + 129140163 z. -/
def route894 : Chain :=
  ⟨⟨4000352338, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4000352338 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 3472597 (mod 8388608): B = 4000431826 (mod 9663676416), clock 30, endpoint 481136537 + 1162261467 z. -/
def route895 : Chain :=
  ⟨⟨4000431826, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4000431826 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 3472661 (mod 8388608): B = 4000505554 (mod 9663676416), clock 30, endpoint 160381802 + 387420489 z. -/
def route896 : Chain :=
  ⟨⟨4000505554, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4000505554 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 3472763 (mod 8388608): B = 4000623058 (mod 9663676416), clock 30, endpoint 53462171 + 129140163 z. -/
def route897 : Chain :=
  ⟨⟨4000623058, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4000623058 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 3473031 (mod 8388608): B = 4000931794 (mod 9663676416), clock 30, endpoint 481196666 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨4000931794, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4000931794 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 3473166 (mod 8388608): B = 4001087314 (mod 9663676416), clock 30, endpoint 17822792 + 43046721 z. -/
def route899 : Chain :=
  ⟨⟨4001087314, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4001087314 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 3473287 (mod 8388608): B = 4001226706 (mod 9663676416), clock 30, endpoint 17823413 + 43046721 z. -/
def route900 : Chain :=
  ⟨⟨4001226706, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4001226706 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 3473438 (mod 8388608): B = 4001400658 (mod 9663676416), clock 30, endpoint 12993832505 + 31381059609 z. -/
def route901 : Chain :=
  ⟨⟨4001400658, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4001400658 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 3473880 (mod 8388608): B = 4001909842 (mod 9663676416), clock 30, endpoint 481314296 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨4001909842, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4001909842 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 3473903 (mod 8388608): B = 4001936338 (mod 9663676416), clock 30, endpoint 53479721 + 129140163 z. -/
def route903 : Chain :=
  ⟨⟨4001936338, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4001936338 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 3474472 (mod 8388608): B = 4002591826 (mod 9663676416), clock 30, endpoint 481396319 + 1162261467 z. -/
def route904 : Chain :=
  ⟨⟨4002591826, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4002591826 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 3475444 (mod 8388608): B = 4003711570 (mod 9663676416), clock 30, endpoint 160510331 + 387420489 z. -/
def route905 : Chain :=
  ⟨⟨4003711570, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4003711570 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 3475801 (mod 8388608): B = 4004122834 (mod 9663676416), clock 30, endpoint 160526819 + 387420489 z. -/
def route906 : Chain :=
  ⟨⟨4004122834, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4004122834 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 3476240 (mod 8388608): B = 4004628562 (mod 9663676416), clock 30, endpoint 1444923839 + 3486784401 z. -/
def route907 : Chain :=
  ⟨⟨4004628562, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4004628562 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 3476290 (mod 8388608): B = 4004686162 (mod 9663676416), clock 30, endpoint 53516468 + 129140163 z. -/
def route908 : Chain :=
  ⟨⟨4004686162, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4004686162 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 3476839 (mod 8388608): B = 4005318610 (mod 9663676416), clock 30, endpoint 481724273 + 1162261467 z. -/
def route909 : Chain :=
  ⟨⟨4005318610, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4005318610 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 3476941 (mod 8388608): B = 4005436114 (mod 9663676416), clock 30, endpoint 160579469 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨4005436114, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4005436114 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 3477392 (mod 8388608): B = 4005955666 (mod 9663676416), clock 30, endpoint 53533433 + 129140163 z. -/
def route911 : Chain :=
  ⟨⟨4005955666, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4005955666 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 3477481 (mod 8388608): B = 4006058194 (mod 9663676416), clock 30, endpoint 160604408 + 387420489 z. -/
def route912 : Chain :=
  ⟨⟨4006058194, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006058194 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 3477677 (mod 8388608): B = 4006283986 (mod 9663676416), clock 30, endpoint 160613462 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨4006283986, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006283986 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 3477739 (mod 8388608): B = 4006355410 (mod 9663676416), clock 30, endpoint 160616324 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨4006355410, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006355410 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 3477886 (mod 8388608): B = 4006524754 (mod 9663676416), clock 30, endpoint 53541038 + 129140163 z. -/
def route915 : Chain :=
  ⟨⟨4006524754, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006524754 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 3478051 (mod 8388608): B = 4006714834 (mod 9663676416), clock 30, endpoint 160630733 + 387420489 z. -/
def route916 : Chain :=
  ⟨⟨4006714834, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006714834 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 3478501 (mod 8388608): B = 4007233234 (mod 9663676416), clock 30, endpoint 481954547 + 1162261467 z. -/
def route917 : Chain :=
  ⟨⟨4007233234, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4007233234 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 3478575 (mod 8388608): B = 4007318482 (mod 9663676416), clock 30, endpoint 160654934 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨4007318482, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4007318482 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 3478643 (mod 8388608): B = 4007396818 (mod 9663676416), clock 30, endpoint 481974221 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨4007396818, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4007396818 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 3478663 (mod 8388608): B = 4007419858 (mod 9663676416), clock 30, endpoint 481976993 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨4007419858, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4007419858 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 3478963 (mod 8388608): B = 4007765458 (mod 9663676416), clock 30, endpoint 160672853 + 387420489 z. -/
def route921 : Chain :=
  ⟨⟨4007765458, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4007765458 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 3479119 (mod 8388608): B = 4007945170 (mod 9663676416), clock 30, endpoint 482040173 + 1162261467 z. -/
def route922 : Chain :=
  ⟨⟨4007945170, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4007945170 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 3479358 (mod 8388608): B = 4008220498 (mod 9663676416), clock 30, endpoint 53563700 + 129140163 z. -/
def route923 : Chain :=
  ⟨⟨4008220498, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4008220498 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 3479751 (mod 8388608): B = 4008673234 (mod 9663676416), clock 30, endpoint 160709246 + 387420489 z. -/
def route924 : Chain :=
  ⟨⟨4008673234, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4008673234 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 3479813 (mod 8388608): B = 4008744658 (mod 9663676416), clock 30, endpoint 17856902 + 43046721 z. -/
def route925 : Chain :=
  ⟨⟨4008744658, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4008744658 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 3479865 (mod 8388608): B = 4008804562 (mod 9663676416), clock 30, endpoint 160714511 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨4008804562, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4008804562 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 3479974 (mod 8388608): B = 4008930130 (mod 9663676416), clock 30, endpoint 160719545 + 387420489 z. -/
def route927 : Chain :=
  ⟨⟨4008930130, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4008930130 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 3479982 (mod 8388608): B = 4008939346 (mod 9663676416), clock 30, endpoint 1446479228 + 3486784401 z. -/
def route928 : Chain :=
  ⟨⟨4008939346, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4008939346 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 3480082 (mod 8388608): B = 4009054546 (mod 9663676416), clock 30, endpoint 482173598 + 1162261467 z. -/
def route929 : Chain :=
  ⟨⟨4009054546, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4009054546 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 3480202 (mod 8388608): B = 4009192786 (mod 9663676416), clock 30, endpoint 160730075 + 387420489 z. -/
def route930 : Chain :=
  ⟨⟨4009192786, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4009192786 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 3480430 (mod 8388608): B = 4009455442 (mod 9663676416), clock 30, endpoint 160740605 + 387420489 z. -/
def route931 : Chain :=
  ⟨⟨4009455442, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4009455442 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 3480767 (mod 8388608): B = 4009843666 (mod 9663676416), clock 30, endpoint 53585390 + 129140163 z. -/
def route932 : Chain :=
  ⟨⟨4009843666, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4009843666 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 3481050 (mod 8388608): B = 4010169682 (mod 9663676416), clock 30, endpoint 4340769446 + 10460353203 z. -/
def route933 : Chain :=
  ⟨⟨4010169682, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4010169682 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 3481247 (mod 8388608): B = 4010396626 (mod 9663676416), clock 30, endpoint 482335013 + 1162261467 z. -/
def route934 : Chain :=
  ⟨⟨4010396626, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4010396626 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 3481375 (mod 8388608): B = 4010544082 (mod 9663676416), clock 30, endpoint 53594750 + 129140163 z. -/
def route935 : Chain :=
  ⟨⟨4010544082, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4010544082 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 3481945 (mod 8388608): B = 4011200722 (mod 9663676416), clock 30, endpoint 53603525 + 129140163 z. -/
def route936 : Chain :=
  ⟨⟨4011200722, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4011200722 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 3481950 (mod 8388608): B = 4011206482 (mod 9663676416), clock 30, endpoint 160810805 + 387420489 z. -/
def route937 : Chain :=
  ⟨⟨4011206482, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4011206482 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 3481973 (mod 8388608): B = 4011232978 (mod 9663676416), clock 30, endpoint 53603957 + 129140163 z. -/
def route938 : Chain :=
  ⟨⟨4011232978, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4011232978 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 3482091 (mod 8388608): B = 4011368914 (mod 9663676416), clock 30, endpoint 482451950 + 1162261467 z. -/
def route939 : Chain :=
  ⟨⟨4011368914, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4011368914 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 3482581 (mod 8388608): B = 4011933394 (mod 9663676416), clock 30, endpoint 160839947 + 387420489 z. -/
def route940 : Chain :=
  ⟨⟨4011933394, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4011933394 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 3482615 (mod 8388608): B = 4011972562 (mod 9663676416), clock 30, endpoint 482524553 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨4011972562, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4011972562 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 3482629 (mod 8388608): B = 4011988690 (mod 9663676416), clock 30, endpoint 53614055 + 129140163 z. -/
def route942 : Chain :=
  ⟨⟨4011988690, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4011988690 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 3482971 (mod 8388608): B = 4012382674 (mod 9663676416), clock 30, endpoint 53619320 + 129140163 z. -/
def route943 : Chain :=
  ⟨⟨4012382674, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4012382674 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 3483669 (mod 8388608): B = 4013186770 (mod 9663676416), clock 30, endpoint 53630066 + 129140163 z. -/
def route944 : Chain :=
  ⟨⟨4013186770, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4013186770 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 3483705 (mod 8388608): B = 4013228242 (mod 9663676416), clock 30, endpoint 160891859 + 387420489 z. -/
def route945 : Chain :=
  ⟨⟨4013228242, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4013228242 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 3484263 (mod 8388608): B = 4013871058 (mod 9663676416), clock 30, endpoint 53639210 + 129140163 z. -/
def route946 : Chain :=
  ⟨⟨4013871058, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4013871058 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 3484664 (mod 8388608): B = 4014333010 (mod 9663676416), clock 30, endpoint 1448425334 + 3486784401 z. -/
def route947 : Chain :=
  ⟨⟨4014333010, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4014333010 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 3484671 (mod 8388608): B = 4014341074 (mod 9663676416), clock 30, endpoint 160936472 + 387420489 z. -/
def route948 : Chain :=
  ⟨⟨4014341074, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4014341074 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 3484947 (mod 8388608): B = 4014659026 (mod 9663676416), clock 30, endpoint 53649740 + 129140163 z. -/
def route949 : Chain :=
  ⟨⟨4014659026, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4014659026 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 3485085 (mod 8388608): B = 4014818002 (mod 9663676416), clock 30, endpoint 482866778 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨4014818002, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4014818002 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 3485496 (mod 8388608): B = 4015291474 (mod 9663676416), clock 30, endpoint 482923721 + 1162261467 z. -/
def route951 : Chain :=
  ⟨⟨4015291474, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4015291474 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 3485644 (mod 8388608): B = 4015461970 (mod 9663676416), clock 30, endpoint 160981409 + 387420489 z. -/
def route952 : Chain :=
  ⟨⟨4015461970, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4015461970 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 3485796 (mod 8388608): B = 4015637074 (mod 9663676416), clock 30, endpoint 160988429 + 387420489 z. -/
def route953 : Chain :=
  ⟨⟨4015637074, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4015637074 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 3485986 (mod 8388608): B = 4015855954 (mod 9663676416), clock 30, endpoint 160997204 + 387420489 z. -/
def route954 : Chain :=
  ⟨⟨4015855954, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4015855954 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 3486035 (mod 8388608): B = 4015912402 (mod 9663676416), clock 30, endpoint 482998403 + 1162261467 z. -/
def route955 : Chain :=
  ⟨⟨4015912402, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4015912402 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 3486099 (mod 8388608): B = 4015986130 (mod 9663676416), clock 30, endpoint 161002424 + 387420489 z. -/
def route956 : Chain :=
  ⟨⟨4015986130, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4015986130 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 3486199 (mod 8388608): B = 4016101330 (mod 9663676416), clock 30, endpoint 1449063371 + 3486784401 z. -/
def route957 : Chain :=
  ⟨⟨4016101330, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4016101330 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 3486545 (mod 8388608): B = 4016499922 (mod 9663676416), clock 30, endpoint 483069062 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨4016499922, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4016499922 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 3486963 (mod 8388608): B = 4016981458 (mod 9663676416), clock 30, endpoint 483126977 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨4016981458, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4016981458 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 3486968 (mod 8388608): B = 4016987218 (mod 9663676416), clock 30, endpoint 53680853 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨4016987218, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4016987218 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 3486974 (mod 8388608): B = 4016994130 (mod 9663676416), clock 30, endpoint 161042834 + 387420489 z. -/
def route961 : Chain :=
  ⟨⟨4016994130, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4016994130 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 3487039 (mod 8388608): B = 4017069010 (mod 9663676416), clock 30, endpoint 483137507 + 1162261467 z. -/
def route962 : Chain :=
  ⟨⟨4017069010, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4017069010 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 3487067 (mod 8388608): B = 4017101266 (mod 9663676416), clock 30, endpoint 17894126 + 43046721 z. -/
def route963 : Chain :=
  ⟨⟨4017101266, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4017101266 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 3488881 (mod 8388608): B = 4019190994 (mod 9663676416), clock 30, endpoint 483392720 + 1162261467 z. -/
def route964 : Chain :=
  ⟨⟨4019190994, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4019190994 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 3489455 (mod 8388608): B = 4019852242 (mod 9663676416), clock 30, endpoint 483472253 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨4019852242, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4019852242 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 3489674 (mod 8388608): B = 4020104530 (mod 9663676416), clock 30, endpoint 483502592 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨4020104530, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4020104530 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 3489902 (mod 8388608): B = 4020367186 (mod 9663676416), clock 30, endpoint 483534182 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨4020367186, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4020367186 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 3490246 (mod 8388608): B = 4020763474 (mod 9663676416), clock 30, endpoint 483581846 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨4020763474, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4020763474 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 3491855 (mod 8388608): B = 4022617042 (mod 9663676416), clock 30, endpoint 17918696 + 43046721 z. -/
def route969 : Chain :=
  ⟨⟨4022617042, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4022617042 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 3492072 (mod 8388608): B = 4022867026 (mod 9663676416), clock 30, endpoint 1451504522 + 3486784401 z. -/
def route970 : Chain :=
  ⟨⟨4022867026, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4022867026 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 3492234 (mod 8388608): B = 4023053650 (mod 9663676416), clock 30, endpoint 1451571860 + 3486784401 z. -/
def route971 : Chain :=
  ⟨⟨4023053650, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4023053650 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 3492306 (mod 8388608): B = 4023136594 (mod 9663676416), clock 30, endpoint 1451601785 + 3486784401 z. -/
def route972 : Chain :=
  ⟨⟨4023136594, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4023136594 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 3492646 (mod 8388608): B = 4023528274 (mod 9663676416), clock 30, endpoint 17922755 + 43046721 z. -/
def route973 : Chain :=
  ⟨⟨4023528274, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4023528274 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 3492846 (mod 8388608): B = 4023758674 (mod 9663676416), clock 30, endpoint 483942080 + 1162261467 z. -/
def route974 : Chain :=
  ⟨⟨4023758674, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4023758674 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 3492918 (mod 8388608): B = 4023841618 (mod 9663676416), clock 30, endpoint 1451856170 + 3486784401 z. -/
def route975 : Chain :=
  ⟨⟨4023841618, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4023841618 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 3493161 (mod 8388608): B = 4024121554 (mod 9663676416), clock 30, endpoint 161328575 + 387420489 z. -/
def route976 : Chain :=
  ⟨⟨4024121554, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4024121554 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 3493845 (mod 8388608): B = 4024909522 (mod 9663676416), clock 30, endpoint 161360165 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨4024909522, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4024909522 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 3493893 (mod 8388608): B = 4024964818 (mod 9663676416), clock 30, endpoint 17929154 + 43046721 z. -/
def route978 : Chain :=
  ⟨⟨4024964818, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4024964818 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 3494100 (mod 8388608): B = 4025203282 (mod 9663676416), clock 30, endpoint 484115825 + 1162261467 z. -/
def route979 : Chain :=
  ⟨⟨4025203282, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4025203282 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 3494225 (mod 8388608): B = 4025347282 (mod 9663676416), clock 30, endpoint 161377715 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨4025347282, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4025347282 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 3494833 (mod 8388608): B = 4026047698 (mod 9663676416), clock 30, endpoint 161405795 + 387420489 z. -/
def route981 : Chain :=
  ⟨⟨4026047698, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4026047698 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 3494899 (mod 8388608): B = 4026123730 (mod 9663676416), clock 30, endpoint 161408843 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨4026123730, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4026123730 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 3495273 (mod 8388608): B = 4026554578 (mod 9663676416), clock 30, endpoint 484278347 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨4026554578, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4026554578 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 3495365 (mod 8388608): B = 4026660562 (mod 9663676416), clock 30, endpoint 161430365 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨4026660562, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4026660562 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 3495859 (mod 8388608): B = 4027229650 (mod 9663676416), clock 30, endpoint 161453180 + 387420489 z. -/
def route985 : Chain :=
  ⟨⟨4027229650, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027229650 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 3496087 (mod 8388608): B = 4027492306 (mod 9663676416), clock 30, endpoint 161463710 + 387420489 z. -/
def route986 : Chain :=
  ⟨⟨4027492306, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027492306 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 3496376 (mod 8388608): B = 4027825234 (mod 9663676416), clock 30, endpoint 161477057 + 387420489 z. -/
def route987 : Chain :=
  ⟨⟨4027825234, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027825234 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 3497189 (mod 8388608): B = 4028761810 (mod 9663676416), clock 30, endpoint 161514605 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨4028761810, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4028761810 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 3497326 (mod 8388608): B = 4028919634 (mod 9663676416), clock 30, endpoint 161520932 + 387420489 z. -/
def route989 : Chain :=
  ⟨⟨4028919634, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4028919634 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 3497635 (mod 8388608): B = 4029275602 (mod 9663676416), clock 30, endpoint 161535203 + 387420489 z. -/
def route990 : Chain :=
  ⟨⟨4029275602, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4029275602 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 3497777 (mod 8388608): B = 4029439186 (mod 9663676416), clock 30, endpoint 53847254 + 129140163 z. -/
def route991 : Chain :=
  ⟨⟨4029439186, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4029439186 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 3498247 (mod 8388608): B = 4029980626 (mod 9663676416), clock 30, endpoint 53854490 + 129140163 z. -/
def route992 : Chain :=
  ⟨⟨4029980626, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4029980626 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 3498407 (mod 8388608): B = 4030164946 (mod 9663676416), clock 30, endpoint 484712570 + 1162261467 z. -/
def route993 : Chain :=
  ⟨⟨4030164946, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4030164946 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 3498458 (mod 8388608): B = 4030223698 (mod 9663676416), clock 30, endpoint 1454158907 + 3486784401 z. -/
def route994 : Chain :=
  ⟨⟨4030223698, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4030223698 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 3498831 (mod 8388608): B = 4030653394 (mod 9663676416), clock 30, endpoint 53863481 + 129140163 z. -/
def route995 : Chain :=
  ⟨⟨4030653394, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4030653394 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 3498863 (mod 8388608): B = 4030690258 (mod 9663676416), clock 30, endpoint 484775750 + 1162261467 z. -/
def route996 : Chain :=
  ⟨⟨4030690258, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4030690258 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 3499352 (mod 8388608): B = 4031253586 (mod 9663676416), clock 30, endpoint 4363591520 + 10460353203 z. -/
def route997 : Chain :=
  ⟨⟨4031253586, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4031253586 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 3499411 (mod 8388608): B = 4031321554 (mod 9663676416), clock 30, endpoint 53872409 + 129140163 z. -/
def route998 : Chain :=
  ⟨⟨4031321554, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4031321554 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 3499720 (mod 8388608): B = 4031677522 (mod 9663676416), clock 30, endpoint 161631497 + 387420489 z. -/
def route999 : Chain :=
  ⟨⟨4031677522, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4031677522 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 3499753 (mod 8388608): B = 4031715538 (mod 9663676416), clock 30, endpoint 53877674 + 129140163 z. -/
def route1000 : Chain :=
  ⟨⟨4031715538, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4031715538 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 3499879 (mod 8388608): B = 4031860690 (mod 9663676416), clock 30, endpoint 161638841 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨4031860690, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4031860690 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 3500458 (mod 8388608): B = 4032527698 (mod 9663676416), clock 30, endpoint 1454990222 + 3486784401 z. -/
def route1002 : Chain :=
  ⟨⟨4032527698, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4032527698 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 3500466 (mod 8388608): B = 4032536914 (mod 9663676416), clock 30, endpoint 484997849 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨4032536914, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4032536914 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 3500527 (mod 8388608): B = 4032607186 (mod 9663676416), clock 30, endpoint 53889590 + 129140163 z. -/
def route1004 : Chain :=
  ⟨⟨4032607186, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4032607186 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 3500697 (mod 8388608): B = 4032803026 (mod 9663676416), clock 30, endpoint 485029856 + 1162261467 z. -/
def route1005 : Chain :=
  ⟨⟨4032803026, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4032803026 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 3501316 (mod 8388608): B = 4033516114 (mod 9663676416), clock 30, endpoint 161705207 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨4033516114, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4033516114 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 3501354 (mod 8388608): B = 4033559890 (mod 9663676416), clock 30, endpoint 161706962 + 387420489 z. -/
def route1007 : Chain :=
  ⟨⟨4033559890, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4033559890 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 3501556 (mod 8388608): B = 4033792594 (mod 9663676416), clock 30, endpoint 485148872 + 1162261467 z. -/
def route1008 : Chain :=
  ⟨⟨4033792594, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4033792594 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 3501778 (mod 8388608): B = 4034048338 (mod 9663676416), clock 30, endpoint 1455538889 + 3486784401 z. -/
def route1009 : Chain :=
  ⟨⟨4034048338, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4034048338 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 3501810 (mod 8388608): B = 4034085202 (mod 9663676416), clock 30, endpoint 161728022 + 387420489 z. -/
def route1010 : Chain :=
  ⟨⟨4034085202, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4034085202 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 3501954 (mod 8388608): B = 4034251090 (mod 9663676416), clock 30, endpoint 485204015 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨4034251090, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4034251090 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 3502101 (mod 8388608): B = 4034420434 (mod 9663676416), clock 30, endpoint 17971274 + 43046721 z. -/
def route1012 : Chain :=
  ⟨⟨4034420434, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4034420434 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 3502263 (mod 8388608): B = 4034607058 (mod 9663676416), clock 30, endpoint 485246828 + 1162261467 z. -/
def route1013 : Chain :=
  ⟨⟨4034607058, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4034607058 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 3502388 (mod 8388608): B = 4034751058 (mod 9663676416), clock 30, endpoint 161754716 + 387420489 z. -/
def route1014 : Chain :=
  ⟨⟨4034751058, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4034751058 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 3502494 (mod 8388608): B = 4034873170 (mod 9663676416), clock 30, endpoint 161759612 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨4034873170, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4034873170 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 3502529 (mod 8388608): B = 4034913490 (mod 9663676416), clock 30, endpoint 485283683 + 1162261467 z. -/
def route1016 : Chain :=
  ⟨⟨4034913490, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4034913490 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 3502555 (mod 8388608): B = 4034943442 (mod 9663676416), clock 30, endpoint 161762429 + 387420489 z. -/
def route1017 : Chain :=
  ⟨⟨4034943442, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4034943442 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 3502643 (mod 8388608): B = 4035044818 (mod 9663676416), clock 30, endpoint 485299478 + 1162261467 z. -/
def route1018 : Chain :=
  ⟨⟨4035044818, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4035044818 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 3502806 (mod 8388608): B = 4035232594 (mod 9663676416), clock 30, endpoint 161774021 + 387420489 z. -/
def route1019 : Chain :=
  ⟨⟨4035232594, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4035232594 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 3503251 (mod 8388608): B = 4035745234 (mod 9663676416), clock 30, endpoint 485383718 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨4035745234, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4035745234 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 3503566 (mod 8388608): B = 4036108114 (mod 9663676416), clock 30, endpoint 161809121 + 387420489 z. -/
def route1021 : Chain :=
  ⟨⟨4036108114, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4036108114 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 3504056 (mod 8388608): B = 4036672594 (mod 9663676416), clock 30, endpoint 485495252 + 1162261467 z. -/
def route1022 : Chain :=
  ⟨⟨4036672594, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4036672594 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 3504710 (mod 8388608): B = 4037426002 (mod 9663676416), clock 30, endpoint 485585867 + 1162261467 z. -/
def route1023 : Chain :=
  ⟨⟨4037426002, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4037426002 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 3505218 (mod 8388608): B = 4038011218 (mod 9663676416), clock 30, endpoint 53961806 + 129140163 z. -/
def route1024 : Chain :=
  ⟨⟨4038011218, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4038011218 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 3505983 (mod 8388608): B = 4038892498 (mod 9663676416), clock 30, endpoint 161920748 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨4038892498, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4038892498 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 3506011 (mod 8388608): B = 4038924754 (mod 9663676416), clock 30, endpoint 161922041 + 387420489 z. -/
def route1026 : Chain :=
  ⟨⟨4038924754, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4038924754 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 3506033 (mod 8388608): B = 4038950098 (mod 9663676416), clock 30, endpoint 4371922532 + 10460353203 z. -/
def route1027 : Chain :=
  ⟨⟨4038950098, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4038950098 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 3506078 (mod 8388608): B = 4039001938 (mod 9663676416), clock 30, endpoint 485775407 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨4039001938, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4039001938 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 3506196 (mod 8388608): B = 4039137874 (mod 9663676416), clock 30, endpoint 161930585 + 387420489 z. -/
def route1029 : Chain :=
  ⟨⟨4039137874, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4039137874 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 3507673 (mod 8388608): B = 4040839378 (mod 9663676416), clock 30, endpoint 17999867 + 43046721 z. -/
def route1030 : Chain :=
  ⟨⟨4040839378, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4040839378 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 3507731 (mod 8388608): B = 4040906194 (mod 9663676416), clock 30, endpoint 1458013304 + 3486784401 z. -/
def route1031 : Chain :=
  ⟨⟨4040906194, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4040906194 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 3507776 (mod 8388608): B = 4040958034 (mod 9663676416), clock 30, endpoint 486010667 + 1162261467 z. -/
def route1032 : Chain :=
  ⟨⟨4040958034, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4040958034 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 3508592 (mod 8388608): B = 4041898066 (mod 9663676416), clock 30, endpoint 18004583 + 43046721 z. -/
def route1033 : Chain :=
  ⟨⟨4041898066, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4041898066 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 3509049 (mod 8388608): B = 4042424530 (mod 9663676416), clock 30, endpoint 486187049 + 1162261467 z. -/
def route1034 : Chain :=
  ⟨⟨4042424530, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4042424530 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 3509177 (mod 8388608): B = 4042571986 (mod 9663676416), clock 30, endpoint 54022754 + 129140163 z. -/
def route1035 : Chain :=
  ⟨⟨4042571986, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4042571986 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 3510057 (mod 8388608): B = 4043585746 (mod 9663676416), clock 30, endpoint 162108902 + 387420489 z. -/
def route1036 : Chain :=
  ⟨⟨4043585746, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4043585746 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 3510239 (mod 8388608): B = 4043795410 (mod 9663676416), clock 30, endpoint 162117308 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨4043795410, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4043795410 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 3510251 (mod 8388608): B = 4043809234 (mod 9663676416), clock 30, endpoint 486353585 + 1162261467 z. -/
def route1038 : Chain :=
  ⟨⟨4043809234, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4043809234 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 3510399 (mod 8388608): B = 4043979730 (mod 9663676416), clock 30, endpoint 162124697 + 387420489 z. -/
def route1039 : Chain :=
  ⟨⟨4043979730, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4043979730 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 3510426 (mod 8388608): B = 4044010834 (mod 9663676416), clock 30, endpoint 486377831 + 1162261467 z. -/
def route1040 : Chain :=
  ⟨⟨4044010834, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4044010834 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 3510450 (mod 8388608): B = 4044038482 (mod 9663676416), clock 30, endpoint 1459143467 + 3486784401 z. -/
def route1041 : Chain :=
  ⟨⟨4044038482, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4044038482 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 3510523 (mod 8388608): B = 4044122578 (mod 9663676416), clock 30, endpoint 18014492 + 43046721 z. -/
def route1042 : Chain :=
  ⟨⟨4044122578, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4044122578 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 3510593 (mod 8388608): B = 4044203218 (mod 9663676416), clock 30, endpoint 486400970 + 1162261467 z. -/
def route1043 : Chain :=
  ⟨⟨4044203218, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4044203218 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 3510631 (mod 8388608): B = 4044246994 (mod 9663676416), clock 30, endpoint 486406235 + 1162261467 z. -/
def route1044 : Chain :=
  ⟨⟨4044246994, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4044246994 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 3510885 (mod 8388608): B = 4044539602 (mod 9663676416), clock 30, endpoint 162147143 + 387420489 z. -/
def route1045 : Chain :=
  ⟨⟨4044539602, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4044539602 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 3511051 (mod 8388608): B = 4044730834 (mod 9663676416), clock 30, endpoint 162154811 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨4044730834, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4044730834 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 3511342 (mod 8388608): B = 4045066066 (mod 9663676416), clock 30, endpoint 1459514234 + 3486784401 z. -/
def route1047 : Chain :=
  ⟨⟨4045066066, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4045066066 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 3511528 (mod 8388608): B = 4045280338 (mod 9663676416), clock 30, endpoint 486530516 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨4045280338, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4045280338 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 3511912 (mod 8388608): B = 4045722706 (mod 9663676416), clock 30, endpoint 1459751159 + 3486784401 z. -/
def route1049 : Chain :=
  ⟨⟨4045722706, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4045722706 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 3512134 (mod 8388608): B = 4045978450 (mod 9663676416), clock 30, endpoint 54068276 + 129140163 z. -/
def route1050 : Chain :=
  ⟨⟨4045978450, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4045978450 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 3512147 (mod 8388608): B = 4045993426 (mod 9663676416), clock 30, endpoint 162205427 + 387420489 z. -/
def route1051 : Chain :=
  ⟨⟨4045993426, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4045993426 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 3512375 (mod 8388608): B = 4046256082 (mod 9663676416), clock 30, endpoint 162215957 + 387420489 z. -/
def route1052 : Chain :=
  ⟨⟨4046256082, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4046256082 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 3512683 (mod 8388608): B = 4046610898 (mod 9663676416), clock 30, endpoint 486690545 + 1162261467 z. -/
def route1053 : Chain :=
  ⟨⟨4046610898, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4046610898 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 3512727 (mod 8388608): B = 4046661586 (mod 9663676416), clock 30, endpoint 1460089919 + 3486784401 z. -/
def route1054 : Chain :=
  ⟨⟨4046661586, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4046661586 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 3513322 (mod 8388608): B = 4047347026 (mod 9663676416), clock 30, endpoint 4381011704 + 10460353203 z. -/
def route1055 : Chain :=
  ⟨⟨4047347026, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4047347026 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 3514353 (mod 8388608): B = 4048534738 (mod 9663676416), clock 30, endpoint 486921926 + 1162261467 z. -/
def route1056 : Chain :=
  ⟨⟨4048534738, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4048534738 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 3514391 (mod 8388608): B = 4048578514 (mod 9663676416), clock 30, endpoint 486927191 + 1162261467 z. -/
def route1057 : Chain :=
  ⟨⟨4048578514, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4048578514 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 3514514 (mod 8388608): B = 4048720210 (mod 9663676416), clock 30, endpoint 1460832698 + 3486784401 z. -/
def route1058 : Chain :=
  ⟨⟨4048720210, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4048720210 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 3514571 (mod 8388608): B = 4048785874 (mod 9663676416), clock 30, endpoint 162317378 + 387420489 z. -/
def route1059 : Chain :=
  ⟨⟨4048785874, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4048785874 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 3514975 (mod 8388608): B = 4049251282 (mod 9663676416), clock 30, endpoint 1461024317 + 3486784401 z. -/
def route1060 : Chain :=
  ⟨⟨4049251282, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4049251282 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 3514991 (mod 8388608): B = 4049269714 (mod 9663676416), clock 30, endpoint 54112259 + 129140163 z. -/
def route1061 : Chain :=
  ⟨⟨4049269714, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4049269714 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 3515333 (mod 8388608): B = 4049663698 (mod 9663676416), clock 30, endpoint 54117524 + 129140163 z. -/
def route1062 : Chain :=
  ⟨⟨4049663698, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4049663698 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 3515537 (mod 8388608): B = 4049898706 (mod 9663676416), clock 30, endpoint 162361991 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨4049898706, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4049898706 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 3515763 (mod 8388608): B = 4050159058 (mod 9663676416), clock 30, endpoint 1461351854 + 3486784401 z. -/
def route1064 : Chain :=
  ⟨⟨4050159058, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4050159058 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 3515778 (mod 8388608): B = 4050176338 (mod 9663676416), clock 30, endpoint 1461358088 + 3486784401 z. -/
def route1065 : Chain :=
  ⟨⟨4050176338, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4050176338 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 3516350 (mod 8388608): B = 4050835282 (mod 9663676416), clock 30, endpoint 162399539 + 387420489 z. -/
def route1066 : Chain :=
  ⟨⟨4050835282, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4050835282 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 3516611 (mod 8388608): B = 4051135954 (mod 9663676416), clock 30, endpoint 54137198 + 129140163 z. -/
def route1067 : Chain :=
  ⟨⟨4051135954, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4051135954 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 3516737 (mod 8388608): B = 4051281106 (mod 9663676416), clock 30, endpoint 162417413 + 387420489 z. -/
def route1068 : Chain :=
  ⟨⟨4051281106, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4051281106 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 3516761 (mod 8388608): B = 4051308754 (mod 9663676416), clock 30, endpoint 1461766682 + 3486784401 z. -/
def route1069 : Chain :=
  ⟨⟨4051308754, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4051308754 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 3516958 (mod 8388608): B = 4051535698 (mod 9663676416), clock 30, endpoint 162427619 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨4051535698, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4051535698 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 3517445 (mod 8388608): B = 4052096722 (mod 9663676416), clock 30, endpoint 1462050992 + 3486784401 z. -/
def route1071 : Chain :=
  ⟨⟨4052096722, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052096722 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 3517573 (mod 8388608): B = 4052244178 (mod 9663676416), clock 30, endpoint 487368065 + 1162261467 z. -/
def route1072 : Chain :=
  ⟨⟨4052244178, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052244178 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 3517637 (mod 8388608): B = 4052317906 (mod 9663676416), clock 30, endpoint 54152993 + 129140163 z. -/
def route1073 : Chain :=
  ⟨⟨4052317906, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052317906 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 3517688 (mod 8388608): B = 4052376658 (mod 9663676416), clock 30, endpoint 162461333 + 387420489 z. -/
def route1074 : Chain :=
  ⟨⟨4052376658, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052376658 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 3517786 (mod 8388608): B = 4052489554 (mod 9663676416), clock 30, endpoint 487397576 + 1162261467 z. -/
def route1075 : Chain :=
  ⟨⟨4052489554, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052489554 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 3517802 (mod 8388608): B = 4052507986 (mod 9663676416), clock 30, endpoint 162466598 + 387420489 z. -/
def route1076 : Chain :=
  ⟨⟨4052507986, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052507986 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 3517806 (mod 8388608): B = 4052512594 (mod 9663676416), clock 30, endpoint 487400348 + 1162261467 z. -/
def route1077 : Chain :=
  ⟨⟨4052512594, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052512594 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 3517938 (mod 8388608): B = 4052664658 (mod 9663676416), clock 30, endpoint 487418636 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨4052664658, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052664658 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 3518055 (mod 8388608): B = 4052799442 (mod 9663676416), clock 30, endpoint 1462304540 + 3486784401 z. -/
def route1079 : Chain :=
  ⟨⟨4052799442, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052799442 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 3518075 (mod 8388608): B = 4052822482 (mod 9663676416), clock 30, endpoint 18053246 + 43046721 z. -/
def route1080 : Chain :=
  ⟨⟨4052822482, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052822482 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 3518105 (mod 8388608): B = 4052857042 (mod 9663676416), clock 30, endpoint 162480593 + 387420489 z. -/
def route1081 : Chain :=
  ⟨⟨4052857042, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052857042 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 3518296 (mod 8388608): B = 4053077074 (mod 9663676416), clock 30, endpoint 162489413 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨4053077074, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4053077074 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 3518630 (mod 8388608): B = 4053461842 (mod 9663676416), clock 30, endpoint 162504839 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨4053461842, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4053461842 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 3518736 (mod 8388608): B = 4053583954 (mod 9663676416), clock 30, endpoint 487529201 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨4053583954, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4053583954 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 3518790 (mod 8388608): B = 4053646162 (mod 9663676416), clock 30, endpoint 162512228 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨4053646162, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4053646162 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 3518959 (mod 8388608): B = 4053840850 (mod 9663676416), clock 30, endpoint 18057782 + 43046721 z. -/
def route1086 : Chain :=
  ⟨⟨4053840850, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4053840850 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 3519067 (mod 8388608): B = 4053965266 (mod 9663676416), clock 30, endpoint 487575065 + 1162261467 z. -/
def route1087 : Chain :=
  ⟨⟨4053965266, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4053965266 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 3519314 (mod 8388608): B = 4054249810 (mod 9663676416), clock 30, endpoint 162536429 + 387420489 z. -/
def route1088 : Chain :=
  ⟨⟨4054249810, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4054249810 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 3519413 (mod 8388608): B = 4054363858 (mod 9663676416), clock 30, endpoint 162541001 + 387420489 z. -/
def route1089 : Chain :=
  ⟨⟨4054363858, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4054363858 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 3519430 (mod 8388608): B = 4054383442 (mod 9663676416), clock 30, endpoint 54180596 + 129140163 z. -/
def route1090 : Chain :=
  ⟨⟨4054383442, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4054383442 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 3519626 (mod 8388608): B = 4054609234 (mod 9663676416), clock 30, endpoint 162550838 + 387420489 z. -/
def route1091 : Chain :=
  ⟨⟨4054609234, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4054609234 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 3519847 (mod 8388608): B = 4054863826 (mod 9663676416), clock 30, endpoint 1463049398 + 3486784401 z. -/
def route1092 : Chain :=
  ⟨⟨4054863826, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4054863826 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 3520120 (mod 8388608): B = 4055178322 (mod 9663676416), clock 30, endpoint 162573653 + 387420489 z. -/
def route1093 : Chain :=
  ⟨⟨4055178322, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4055178322 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 3520146 (mod 8388608): B = 4055208274 (mod 9663676416), clock 30, endpoint 1463173679 + 3486784401 z. -/
def route1094 : Chain :=
  ⟨⟨4055208274, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4055208274 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 3520512 (mod 8388608): B = 4055629906 (mod 9663676416), clock 30, endpoint 487775270 + 1162261467 z. -/
def route1095 : Chain :=
  ⟨⟨4055629906, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4055629906 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 3520561 (mod 8388608): B = 4055686354 (mod 9663676416), clock 30, endpoint 162594020 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨4055686354, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4055686354 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 3521490 (mod 8388608): B = 4056756562 (mod 9663676416), clock 30, endpoint 487910774 + 1162261467 z. -/
def route1097 : Chain :=
  ⟨⟨4056756562, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4056756562 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 3521587 (mod 8388608): B = 4056868306 (mod 9663676416), clock 30, endpoint 162641405 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨4056868306, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4056868306 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 3521922 (mod 8388608): B = 4057254226 (mod 9663676416), clock 30, endpoint 1463911886 + 3486784401 z. -/
def route1099 : Chain :=
  ⟨⟨4057254226, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4057254226 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 3522264 (mod 8388608): B = 4057648210 (mod 9663676416), clock 30, endpoint 1464054041 + 3486784401 z. -/
def route1100 : Chain :=
  ⟨⟨4057648210, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4057648210 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 3522516 (mod 8388608): B = 4057938514 (mod 9663676416), clock 30, endpoint 488052929 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨4057938514, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4057938514 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 3522606 (mod 8388608): B = 4058042194 (mod 9663676416), clock 30, endpoint 1464196196 + 3486784401 z. -/
def route1102 : Chain :=
  ⟨⟨4058042194, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4058042194 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 3522835 (mod 8388608): B = 4058306002 (mod 9663676416), clock 30, endpoint 18077672 + 43046721 z. -/
def route1103 : Chain :=
  ⟨⟨4058306002, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4058306002 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 3522929 (mod 8388608): B = 4058414290 (mod 9663676416), clock 30, endpoint 4392991361 + 10460353203 z. -/
def route1104 : Chain :=
  ⟨⟨4058414290, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4058414290 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 3523905 (mod 8388608): B = 4059538642 (mod 9663676416), clock 30, endpoint 162748460 + 387420489 z. -/
def route1105 : Chain :=
  ⟨⟨4059538642, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4059538642 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 3524240 (mod 8388608): B = 4059924562 (mod 9663676416), clock 30, endpoint 1464875381 + 3486784401 z. -/
def route1106 : Chain :=
  ⟨⟨4059924562, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4059924562 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 3524437 (mod 8388608): B = 4060151506 (mod 9663676416), clock 30, endpoint 162773030 + 387420489 z. -/
def route1107 : Chain :=
  ⟨⟨4060151506, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4060151506 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 3525250 (mod 8388608): B = 4061088082 (mod 9663676416), clock 30, endpoint 1465295192 + 3486784401 z. -/
def route1108 : Chain :=
  ⟨⟨4061088082, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4061088082 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 3525547 (mod 8388608): B = 4061430226 (mod 9663676416), clock 30, endpoint 162824294 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨4061430226, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4061430226 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 3526486 (mod 8388608): B = 4062511954 (mod 9663676416), clock 30, endpoint 488602982 + 1162261467 z. -/
def route1110 : Chain :=
  ⟨⟨4062511954, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4062511954 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 3526615 (mod 8388608): B = 4062660562 (mod 9663676416), clock 30, endpoint 488620856 + 1162261467 z. -/
def route1111 : Chain :=
  ⟨⟨4062660562, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4062660562 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 3526831 (mod 8388608): B = 4062909394 (mod 9663676416), clock 30, endpoint 162883595 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨4062909394, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4062909394 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 3527022 (mod 8388608): B = 4063129426 (mod 9663676416), clock 30, endpoint 1466031737 + 3486784401 z. -/
def route1113 : Chain :=
  ⟨⟨4063129426, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4063129426 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 3527059 (mod 8388608): B = 4063172050 (mod 9663676416), clock 30, endpoint 162894125 + 387420489 z. -/
def route1114 : Chain :=
  ⟨⟨4063172050, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4063172050 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 3527094 (mod 8388608): B = 4063212370 (mod 9663676416), clock 30, endpoint 488687222 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨4063212370, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4063212370 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 3527198 (mod 8388608): B = 4063332178 (mod 9663676416), clock 30, endpoint 488701631 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨4063332178, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4063332178 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 3527343 (mod 8388608): B = 4063499218 (mod 9663676416), clock 30, endpoint 6033602 + 14348907 z. -/
def route1117 : Chain :=
  ⟨⟨4063499218, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4063499218 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 3527599 (mod 8388608): B = 4063794130 (mod 9663676416), clock 30, endpoint 162919064 + 387420489 z. -/
def route1118 : Chain :=
  ⟨⟨4063794130, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4063794130 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 3528040 (mod 8388608): B = 4064302162 (mod 9663676416), clock 30, endpoint 162939431 + 387420489 z. -/
def route1119 : Chain :=
  ⟨⟨4064302162, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4064302162 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 3528131 (mod 8388608): B = 4064406994 (mod 9663676416), clock 30, endpoint 162943634 + 387420489 z. -/
def route1120 : Chain :=
  ⟨⟨4064406994, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4064406994 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 3528266 (mod 8388608): B = 4064562514 (mod 9663676416), clock 30, endpoint 1466548814 + 3486784401 z. -/
def route1121 : Chain :=
  ⟨⟨4064562514, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4064562514 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 3528515 (mod 8388608): B = 4064849362 (mod 9663676416), clock 30, endpoint 488884106 + 1162261467 z. -/
def route1122 : Chain :=
  ⟨⟨4064849362, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4064849362 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 3528574 (mod 8388608): B = 4064917330 (mod 9663676416), clock 30, endpoint 54321365 + 129140163 z. -/
def route1123 : Chain :=
  ⟨⟨4064917330, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4064917330 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 3528870 (mod 8388608): B = 4065258322 (mod 9663676416), clock 30, endpoint 488933291 + 1162261467 z. -/
def route1124 : Chain :=
  ⟨⟨4065258322, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4065258322 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 3530325 (mod 8388608): B = 4066934482 (mod 9663676416), clock 30, endpoint 163044962 + 387420489 z. -/
def route1125 : Chain :=
  ⟨⟨4066934482, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4066934482 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 3530775 (mod 8388608): B = 4067452882 (mod 9663676416), clock 30, endpoint 1467591698 + 3486784401 z. -/
def route1126 : Chain :=
  ⟨⟨4067452882, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4067452882 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 3531087 (mod 8388608): B = 4067812306 (mod 9663676416), clock 30, endpoint 163080155 + 387420489 z. -/
def route1127 : Chain :=
  ⟨⟨4067812306, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4067812306 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 3531543 (mod 8388608): B = 4068337618 (mod 9663676416), clock 30, endpoint 163101215 + 387420489 z. -/
def route1128 : Chain :=
  ⟨⟨4068337618, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4068337618 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 3532025 (mod 8388608): B = 4068892882 (mod 9663676416), clock 30, endpoint 54374492 + 129140163 z. -/
def route1129 : Chain :=
  ⟨⟨4068892882, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4068892882 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 3532692 (mod 8388608): B = 4069661266 (mod 9663676416), clock 30, endpoint 1468388513 + 3486784401 z. -/
def route1130 : Chain :=
  ⟨⟨4069661266, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4069661266 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 3532739 (mod 8388608): B = 4069715410 (mod 9663676416), clock 30, endpoint 18128495 + 43046721 z. -/
def route1131 : Chain :=
  ⟨⟨4069715410, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4069715410 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 3533058 (mod 8388608): B = 4070082898 (mod 9663676416), clock 30, endpoint 489513548 + 1162261467 z. -/
def route1132 : Chain :=
  ⟨⟨4070082898, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4070082898 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 3533410 (mod 8388608): B = 4070488402 (mod 9663676416), clock 30, endpoint 489562319 + 1162261467 z. -/
def route1133 : Chain :=
  ⟨⟨4070488402, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4070488402 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 3533442 (mod 8388608): B = 4070525266 (mod 9663676416), clock 30, endpoint 1468700255 + 3486784401 z. -/
def route1134 : Chain :=
  ⟨⟨4070525266, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4070525266 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 3533634 (mod 8388608): B = 4070746450 (mod 9663676416), clock 30, endpoint 163197785 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨4070746450, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4070746450 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 3533770 (mod 8388608): B = 4070903122 (mod 9663676416), clock 30, endpoint 489612197 + 1162261467 z. -/
def route1136 : Chain :=
  ⟨⟨4070903122, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4070903122 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 3533938 (mod 8388608): B = 4071096658 (mod 9663676416), clock 30, endpoint 163211825 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨4071096658, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071096658 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 3533976 (mod 8388608): B = 4071140434 (mod 9663676416), clock 30, endpoint 163213580 + 387420489 z. -/
def route1138 : Chain :=
  ⟨⟨4071140434, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071140434 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 3534039 (mod 8388608): B = 4071213010 (mod 9663676416), clock 30, endpoint 1468948403 + 3486784401 z. -/
def route1139 : Chain :=
  ⟨⟨4071213010, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071213010 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 3534221 (mod 8388608): B = 4071422674 (mod 9663676416), clock 30, endpoint 18136100 + 43046721 z. -/
def route1140 : Chain :=
  ⟨⟨4071422674, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071422674 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 3534419 (mod 8388608): B = 4071650770 (mod 9663676416), clock 30, endpoint 54411347 + 129140163 z. -/
def route1141 : Chain :=
  ⟨⟨4071650770, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071650770 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 3534462 (mod 8388608): B = 4071700306 (mod 9663676416), clock 30, endpoint 163236026 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨4071700306, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071700306 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 3534474 (mod 8388608): B = 4071714130 (mod 9663676416), clock 30, endpoint 489709739 + 1162261467 z. -/
def route1143 : Chain :=
  ⟨⟨4071714130, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071714130 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 3534563 (mod 8388608): B = 4071816658 (mod 9663676416), clock 30, endpoint 18137855 + 43046721 z. -/
def route1144 : Chain :=
  ⟨⟨4071816658, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071816658 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 3534687 (mod 8388608): B = 4071959506 (mod 9663676416), clock 30, endpoint 489739250 + 1162261467 z. -/
def route1145 : Chain :=
  ⟨⟨4071959506, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4071959506 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 3534918 (mod 8388608): B = 4072225618 (mod 9663676416), clock 30, endpoint 163257086 + 387420489 z. -/
def route1146 : Chain :=
  ⟨⟨4072225618, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4072225618 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 3535006 (mod 8388608): B = 4072326994 (mod 9663676416), clock 30, endpoint 489783449 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨4072326994, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4072326994 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 3535527 (mod 8388608): B = 4072927186 (mod 9663676416), clock 30, endpoint 1469566901 + 3486784401 z. -/
def route1148 : Chain :=
  ⟨⟨4072927186, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4072927186 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 3535679 (mod 8388608): B = 4073102290 (mod 9663676416), clock 30, endpoint 1469630081 + 3486784401 z. -/
def route1149 : Chain :=
  ⟨⟨4073102290, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4073102290 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 3535975 (mod 8388608): B = 4073443282 (mod 9663676416), clock 30, endpoint 1469753120 + 3486784401 z. -/
def route1150 : Chain :=
  ⟨⟨4073443282, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4073443282 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 3536127 (mod 8388608): B = 4073618386 (mod 9663676416), clock 30, endpoint 163312922 + 387420489 z. -/
def route1151 : Chain :=
  ⟨⟨4073618386, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4073618386 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 3536207 (mod 8388608): B = 4073710546 (mod 9663676416), clock 30, endpoint 489949850 + 1162261467 z. -/
def route1152 : Chain :=
  ⟨⟨4073710546, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4073710546 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 3536502 (mod 8388608): B = 4074050386 (mod 9663676416), clock 30, endpoint 54443414 + 129140163 z. -/
def route1153 : Chain :=
  ⟨⟨4074050386, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4074050386 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 3537142 (mod 8388608): B = 4074787666 (mod 9663676416), clock 30, endpoint 490079396 + 1162261467 z. -/
def route1154 : Chain :=
  ⟨⟨4074787666, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4074787666 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 3537816 (mod 8388608): B = 4075564114 (mod 9663676416), clock 30, endpoint 490172780 + 1162261467 z. -/
def route1155 : Chain :=
  ⟨⟨4075564114, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4075564114 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 3538026 (mod 8388608): B = 4075806034 (mod 9663676416), clock 30, endpoint 1470605627 + 3486784401 z. -/
def route1156 : Chain :=
  ⟨⟨4075806034, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4075806034 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 3538362 (mod 8388608): B = 4076193106 (mod 9663676416), clock 30, endpoint 1470745289 + 3486784401 z. -/
def route1157 : Chain :=
  ⟨⟨4076193106, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4076193106 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 3538666 (mod 8388608): B = 4076543314 (mod 9663676416), clock 30, endpoint 1470871649 + 3486784401 z. -/
def route1158 : Chain :=
  ⟨⟨4076543314, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4076543314 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 3539504 (mod 8388608): B = 4077508690 (mod 9663676416), clock 30, endpoint 54489629 + 129140163 z. -/
def route1159 : Chain :=
  ⟨⟨4077508690, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4077508690 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 3539668 (mod 8388608): B = 4077697618 (mod 9663676416), clock 30, endpoint 490429379 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨4077697618, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4077697618 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 3540200 (mod 8388608): B = 4078310482 (mod 9663676416), clock 30, endpoint 163501031 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨4078310482, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4078310482 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 3540471 (mod 8388608): B = 4078622674 (mod 9663676416), clock 30, endpoint 4414865735 + 10460353203 z. -/
def route1162 : Chain :=
  ⟨⟨4078622674, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4078622674 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 3540998 (mod 8388608): B = 4079229778 (mod 9663676416), clock 30, endpoint 163537886 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨4079229778, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4079229778 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 3541637 (mod 8388608): B = 4079965906 (mod 9663676416), clock 30, endpoint 163567397 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨4079965906, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4079965906 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 3541763 (mod 8388608): B = 4080111058 (mod 9663676416), clock 30, endpoint 490719647 + 1162261467 z. -/
def route1165 : Chain :=
  ⟨⟨4080111058, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4080111058 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 3542067 (mod 8388608): B = 4080461266 (mod 9663676416), clock 30, endpoint 490761767 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨4080461266, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4080461266 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 3542242 (mod 8388608): B = 4080662866 (mod 9663676416), clock 30, endpoint 490786013 + 1162261467 z. -/
def route1167 : Chain :=
  ⟨⟨4080662866, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4080662866 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 3542295 (mod 8388608): B = 4080723922 (mod 9663676416), clock 30, endpoint 490793357 + 1162261467 z. -/
def route1168 : Chain :=
  ⟨⟨4080723922, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4080723922 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 3542318 (mod 8388608): B = 4080750418 (mod 9663676416), clock 30, endpoint 490796543 + 1162261467 z. -/
def route1169 : Chain :=
  ⟨⟨4080750418, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4080750418 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 3542899 (mod 8388608): B = 4081419730 (mod 9663676416), clock 30, endpoint 163625681 + 387420489 z. -/
def route1170 : Chain :=
  ⟨⟨4081419730, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4081419730 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 3543078 (mod 8388608): B = 4081625938 (mod 9663676416), clock 30, endpoint 490901843 + 1162261467 z. -/
def route1171 : Chain :=
  ⟨⟨4081625938, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4081625938 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 3543213 (mod 8388608): B = 4081781458 (mod 9663676416), clock 30, endpoint 18182243 + 43046721 z. -/
def route1172 : Chain :=
  ⟨⟨4081781458, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4081781458 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 3543606 (mod 8388608): B = 4082234194 (mod 9663676416), clock 30, endpoint 163658333 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨4082234194, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4082234194 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 3543800 (mod 8388608): B = 4082457682 (mod 9663676416), clock 30, endpoint 491001878 + 1162261467 z. -/
def route1174 : Chain :=
  ⟨⟨4082457682, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4082457682 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 3543872 (mod 8388608): B = 4082540626 (mod 9663676416), clock 30, endpoint 163670618 + 387420489 z. -/
def route1175 : Chain :=
  ⟨⟨4082540626, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4082540626 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 3544018 (mod 8388608): B = 4082708818 (mod 9663676416), clock 30, endpoint 491032082 + 1162261467 z. -/
def route1176 : Chain :=
  ⟨⟨4082708818, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4082708818 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 3544275 (mod 8388608): B = 4083004882 (mod 9663676416), clock 30, endpoint 54563078 + 129140163 z. -/
def route1177 : Chain :=
  ⟨⟨4083004882, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083004882 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 3544692 (mod 8388608): B = 4083485266 (mod 9663676416), clock 30, endpoint 491125466 + 1162261467 z. -/
def route1178 : Chain :=
  ⟨⟨4083485266, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083485266 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 3544702 (mod 8388608): B = 4083496786 (mod 9663676416), clock 30, endpoint 491126852 + 1162261467 z. -/
def route1179 : Chain :=
  ⟨⟨4083496786, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083496786 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 3545153 (mod 8388608): B = 4084016338 (mod 9663676416), clock 30, endpoint 491189339 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨4084016338, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4084016338 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 3545457 (mod 8388608): B = 4084366546 (mod 9663676416), clock 30, endpoint 491231459 + 1162261467 z. -/
def route1181 : Chain :=
  ⟨⟨4084366546, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4084366546 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 3545518 (mod 8388608): B = 4084436818 (mod 9663676416), clock 30, endpoint 4421159192 + 10460353203 z. -/
def route1182 : Chain :=
  ⟨⟨4084436818, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4084436818 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 3546679 (mod 8388608): B = 4085774290 (mod 9663676416), clock 30, endpoint 54600086 + 129140163 z. -/
def route1183 : Chain :=
  ⟨⟨4085774290, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4085774290 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 3547152 (mod 8388608): B = 4086319186 (mod 9663676416), clock 30, endpoint 491466305 + 1162261467 z. -/
def route1184 : Chain :=
  ⟨⟨4086319186, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4086319186 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 3547627 (mod 8388608): B = 4086866386 (mod 9663676416), clock 30, endpoint 1474596353 + 3486784401 z. -/
def route1185 : Chain :=
  ⟨⟨4086866386, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4086866386 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 3547784 (mod 8388608): B = 4087047250 (mod 9663676416), clock 30, endpoint 1474661609 + 3486784401 z. -/
def route1186 : Chain :=
  ⟨⟨4087047250, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4087047250 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 3547826 (mod 8388608): B = 4087095634 (mod 9663676416), clock 30, endpoint 491559689 + 1162261467 z. -/
def route1187 : Chain :=
  ⟨⟨4087095634, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4087095634 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 3547845 (mod 8388608): B = 4087117522 (mod 9663676416), clock 30, endpoint 163854110 + 387420489 z. -/
def route1188 : Chain :=
  ⟨⟨4087117522, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4087117522 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 3547962 (mod 8388608): B = 4087252306 (mod 9663676416), clock 30, endpoint 491578532 + 1162261467 z. -/
def route1189 : Chain :=
  ⟨⟨4087252306, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4087252306 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 3548280 (mod 8388608): B = 4087618642 (mod 9663676416), clock 30, endpoint 163874198 + 387420489 z. -/
def route1190 : Chain :=
  ⟨⟨4087618642, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4087618642 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 3548400 (mod 8388608): B = 4087756882 (mod 9663676416), clock 30, endpoint 54626582 + 129140163 z. -/
def route1191 : Chain :=
  ⟨⟨4087756882, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4087756882 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 3548820 (mod 8388608): B = 4088240722 (mod 9663676416), clock 30, endpoint 163899137 + 387420489 z. -/
def route1192 : Chain :=
  ⟨⟨4088240722, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4088240722 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 3548824 (mod 8388608): B = 4088245330 (mod 9663676416), clock 30, endpoint 491697965 + 1162261467 z. -/
def route1193 : Chain :=
  ⟨⟨4088245330, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4088245330 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 3548874 (mod 8388608): B = 4088302930 (mod 9663676416), clock 30, endpoint 491704892 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨4088302930, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4088302930 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 3549027 (mod 8388608): B = 4088479186 (mod 9663676416), clock 30, endpoint 18212078 + 43046721 z. -/
def route1195 : Chain :=
  ⟨⟨4088479186, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4088479186 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 3549200 (mod 8388608): B = 4088678482 (mod 9663676416), clock 30, endpoint 163916687 + 387420489 z. -/
def route1196 : Chain :=
  ⟨⟨4088678482, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4088678482 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 3549216 (mod 8388608): B = 4088696914 (mod 9663676416), clock 30, endpoint 491752277 + 1162261467 z. -/
def route1197 : Chain :=
  ⟨⟨4088696914, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4088696914 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 3549622 (mod 8388608): B = 4089164626 (mod 9663676416), clock 30, endpoint 491808530 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨4089164626, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4089164626 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 3549698 (mod 8388608): B = 4089252178 (mod 9663676416), clock 30, endpoint 491819060 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨4089252178, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4089252178 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 3549960 (mod 8388608): B = 4089554002 (mod 9663676416), clock 30, endpoint 163951787 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨4089554002, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4089554002 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 3550150 (mod 8388608): B = 4089772882 (mod 9663676416), clock 30, endpoint 163960562 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨4089772882, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4089772882 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 3550264 (mod 8388608): B = 4089904210 (mod 9663676416), clock 30, endpoint 163965827 + 387420489 z. -/
def route1202 : Chain :=
  ⟨⟨4089904210, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4089904210 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 3550530 (mod 8388608): B = 4090210642 (mod 9663676416), clock 30, endpoint 163978112 + 387420489 z. -/
def route1203 : Chain :=
  ⟨⟨4090210642, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4090210642 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 3550606 (mod 8388608): B = 4090298194 (mod 9663676416), clock 30, endpoint 163981622 + 387420489 z. -/
def route1204 : Chain :=
  ⟨⟨4090298194, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4090298194 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 3550750 (mod 8388608): B = 4090464082 (mod 9663676416), clock 30, endpoint 163988273 + 387420489 z. -/
def route1205 : Chain :=
  ⟨⟨4090464082, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4090464082 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 3551283 (mod 8388608): B = 4091078098 (mod 9663676416), clock 30, endpoint 1476115994 + 3486784401 z. -/
def route1206 : Chain :=
  ⟨⟨4091078098, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4091078098 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 3551479 (mod 8388608): B = 4091303890 (mod 9663676416), clock 30, endpoint 164021942 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨4091303890, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4091303890 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 3551666 (mod 8388608): B = 4091519314 (mod 9663676416), clock 30, endpoint 492091730 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨4091519314, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4091519314 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 3552120 (mod 8388608): B = 4092042322 (mod 9663676416), clock 30, endpoint 54683849 + 129140163 z. -/
def route1209 : Chain :=
  ⟨⟨4092042322, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4092042322 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 3552295 (mod 8388608): B = 4092243922 (mod 9663676416), clock 30, endpoint 492178880 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨4092243922, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4092243922 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 3552974 (mod 8388608): B = 4093026130 (mod 9663676416), clock 30, endpoint 492272957 + 1162261467 z. -/
def route1211 : Chain :=
  ⟨⟨4093026130, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4093026130 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 3553344 (mod 8388608): B = 4093452370 (mod 9663676416), clock 30, endpoint 492324221 + 1162261467 z. -/
def route1212 : Chain :=
  ⟨⟨4093452370, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4093452370 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 3553359 (mod 8388608): B = 4093469650 (mod 9663676416), clock 30, endpoint 492326300 + 1162261467 z. -/
def route1213 : Chain :=
  ⟨⟨4093469650, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4093469650 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 3553374 (mod 8388608): B = 4093486930 (mod 9663676416), clock 30, endpoint 54703154 + 129140163 z. -/
def route1214 : Chain :=
  ⟨⟨4093486930, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4093486930 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 3554104 (mod 8388608): B = 4094327890 (mod 9663676416), clock 30, endpoint 492429521 + 1162261467 z. -/
def route1215 : Chain :=
  ⟨⟨4094327890, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4094327890 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 3554310 (mod 8388608): B = 4094565202 (mod 9663676416), clock 30, endpoint 54717563 + 129140163 z. -/
def route1216 : Chain :=
  ⟨⟨4094565202, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4094565202 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 3555210 (mod 8388608): B = 4095602002 (mod 9663676416), clock 30, endpoint 1477748279 + 3486784401 z. -/
def route1217 : Chain :=
  ⟨⟨4095602002, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4095602002 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 3555245 (mod 8388608): B = 4095642322 (mod 9663676416), clock 30, endpoint 6081329 + 14348907 z. -/
def route1218 : Chain :=
  ⟨⟨4095642322, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4095642322 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 3555344 (mod 8388608): B = 4095756370 (mod 9663676416), clock 30, endpoint 1477803977 + 3486784401 z. -/
def route1219 : Chain :=
  ⟨⟨4095756370, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4095756370 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 3556094 (mod 8388608): B = 4096620370 (mod 9663676416), clock 30, endpoint 1478115722 + 3486784401 z. -/
def route1220 : Chain :=
  ⟨⟨4096620370, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4096620370 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 3556139 (mod 8388608): B = 4096672210 (mod 9663676416), clock 30, endpoint 164237159 + 387420489 z. -/
def route1221 : Chain :=
  ⟨⟨4096672210, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4096672210 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 3556830 (mod 8388608): B = 4097468242 (mod 9663676416), clock 30, endpoint 164269073 + 387420489 z. -/
def route1222 : Chain :=
  ⟨⟨4097468242, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4097468242 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 3557324 (mod 8388608): B = 4098037330 (mod 9663676416), clock 30, endpoint 492875660 + 1162261467 z. -/
def route1223 : Chain :=
  ⟨⟨4098037330, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4098037330 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 3557439 (mod 8388608): B = 4098169810 (mod 9663676416), clock 30, endpoint 164297198 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨4098169810, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4098169810 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 3557697 (mod 8388608): B = 4098467026 (mod 9663676416), clock 30, endpoint 164309114 + 387420489 z. -/
def route1225 : Chain :=
  ⟨⟨4098467026, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4098467026 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 3557823 (mod 8388608): B = 4098612178 (mod 9663676416), clock 30, endpoint 492944798 + 1162261467 z. -/
def route1226 : Chain :=
  ⟨⟨4098612178, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4098612178 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 3557863 (mod 8388608): B = 4098658258 (mod 9663676416), clock 30, endpoint 164316782 + 387420489 z. -/
def route1227 : Chain :=
  ⟨⟨4098658258, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4098658258 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 3558526 (mod 8388608): B = 4099422034 (mod 9663676416), clock 30, endpoint 1479126602 + 3486784401 z. -/
def route1228 : Chain :=
  ⟨⟨4099422034, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099422034 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 3558579 (mod 8388608): B = 4099483090 (mod 9663676416), clock 30, endpoint 164349848 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨4099483090, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099483090 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 3558758 (mod 8388608): B = 4099689298 (mod 9663676416), clock 30, endpoint 493074344 + 1162261467 z. -/
def route1230 : Chain :=
  ⟨⟨4099689298, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099689298 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 3558807 (mod 8388608): B = 4099745746 (mod 9663676416), clock 30, endpoint 164360378 + 387420489 z. -/
def route1231 : Chain :=
  ⟨⟨4099745746, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099745746 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 3558910 (mod 8388608): B = 4099864402 (mod 9663676416), clock 30, endpoint 493095404 + 1162261467 z. -/
def route1232 : Chain :=
  ⟨⟨4099864402, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099864402 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 3558943 (mod 8388608): B = 4099902418 (mod 9663676416), clock 30, endpoint 493099976 + 1162261467 z. -/
def route1233 : Chain :=
  ⟨⟨4099902418, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099902418 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 3558959 (mod 8388608): B = 4099920850 (mod 9663676416), clock 30, endpoint 164367398 + 387420489 z. -/
def route1234 : Chain :=
  ⟨⟨4099920850, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099920850 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 3558973 (mod 8388608): B = 4099936978 (mod 9663676416), clock 30, endpoint 18263117 + 43046721 z. -/
def route1235 : Chain :=
  ⟨⟨4099936978, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099936978 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 3559039 (mod 8388608): B = 4100013010 (mod 9663676416), clock 30, endpoint 4438019504 + 10460353203 z. -/
def route1236 : Chain :=
  ⟨⟨4100013010, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4100013010 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 3559065 (mod 8388608): B = 4100042962 (mod 9663676416), clock 30, endpoint 164372294 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨4100042962, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4100042962 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 3559438 (mod 8388608): B = 4100472658 (mod 9663676416), clock 30, endpoint 164389520 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨4100472658, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4100472658 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 3559529 (mod 8388608): B = 4100577490 (mod 9663676416), clock 30, endpoint 164393723 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨4100577490, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4100577490 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 3559573 (mod 8388608): B = 4100628178 (mod 9663676416), clock 30, endpoint 164395757 + 387420489 z. -/
def route1240 : Chain :=
  ⟨⟨4100628178, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4100628178 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 3559907 (mod 8388608): B = 4101012946 (mod 9663676416), clock 30, endpoint 54803729 + 129140163 z. -/
def route1241 : Chain :=
  ⟨⟨4101012946, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4101012946 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 3561224 (mod 8388608): B = 4102530130 (mod 9663676416), clock 30, endpoint 164472005 + 387420489 z. -/
def route1242 : Chain :=
  ⟨⟨4102530130, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4102530130 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 3562022 (mod 8388608): B = 4103449426 (mod 9663676416), clock 30, endpoint 164508860 + 387420489 z. -/
def route1243 : Chain :=
  ⟨⟨4103449426, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4103449426 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 3562843 (mod 8388608): B = 4104395218 (mod 9663676416), clock 30, endpoint 54848927 + 129140163 z. -/
def route1244 : Chain :=
  ⟨⟨4104395218, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4104395218 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 3563924 (mod 8388608): B = 4105640530 (mod 9663676416), clock 30, endpoint 493790105 + 1162261467 z. -/
def route1245 : Chain :=
  ⟨⟨4105640530, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4105640530 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 3564494 (mod 8388608): B = 4106297170 (mod 9663676416), clock 30, endpoint 493869080 + 1162261467 z. -/
def route1246 : Chain :=
  ⟨⟨4106297170, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4106297170 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 3564791 (mod 8388608): B = 4106639314 (mod 9663676416), clock 30, endpoint 54878915 + 129140163 z. -/
def route1247 : Chain :=
  ⟨⟨4106639314, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4106639314 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 3565454 (mod 8388608): B = 4107403090 (mod 9663676416), clock 30, endpoint 494002091 + 1162261467 z. -/
def route1248 : Chain :=
  ⟨⟨4107403090, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4107403090 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 3565587 (mod 8388608): B = 4107556306 (mod 9663676416), clock 30, endpoint 1482061556 + 3486784401 z. -/
def route1249 : Chain :=
  ⟨⟨4107556306, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4107556306 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 3565589 (mod 8388608): B = 4107558610 (mod 9663676416), clock 30, endpoint 54891200 + 129140163 z. -/
def route1250 : Chain :=
  ⟨⟨4107558610, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4107558610 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 3565602 (mod 8388608): B = 4107573586 (mod 9663676416), clock 30, endpoint 164674199 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨4107573586, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4107573586 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 3565906 (mod 8388608): B = 4107923794 (mod 9663676416), clock 30, endpoint 164688239 + 387420489 z. -/
def route1252 : Chain :=
  ⟨⟨4107923794, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4107923794 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 3565982 (mod 8388608): B = 4108011346 (mod 9663676416), clock 30, endpoint 164691749 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨4108011346, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4108011346 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 3566134 (mod 8388608): B = 4108186450 (mod 9663676416), clock 30, endpoint 164698769 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨4108186450, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4108186450 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 3566552 (mod 8388608): B = 4108667986 (mod 9663676416), clock 30, endpoint 164718074 + 387420489 z. -/
def route1255 : Chain :=
  ⟨⟨4108667986, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4108667986 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 3567719 (mod 8388608): B = 4110012370 (mod 9663676416), clock 30, endpoint 494315912 + 1162261467 z. -/
def route1256 : Chain :=
  ⟨⟨4110012370, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4110012370 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 3567799 (mod 8388608): B = 4110104530 (mod 9663676416), clock 30, endpoint 1482980987 + 3486784401 z. -/
def route1257 : Chain :=
  ⟨⟨4110104530, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4110104530 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 3568023 (mod 8388608): B = 4110362578 (mod 9663676416), clock 30, endpoint 494358032 + 1162261467 z. -/
def route1258 : Chain :=
  ⟨⟨4110362578, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4110362578 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 3568435 (mod 8388608): B = 4110837202 (mod 9663676416), clock 30, endpoint 1483245344 + 3486784401 z. -/
def route1259 : Chain :=
  ⟨⟨4110837202, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4110837202 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 3568497 (mod 8388608): B = 4110908626 (mod 9663676416), clock 30, endpoint 494423705 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨4110908626, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4110908626 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 3568559 (mod 8388608): B = 4110980050 (mod 9663676416), clock 30, endpoint 1483296887 + 3486784401 z. -/
def route1261 : Chain :=
  ⟨⟨4110980050, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4110980050 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 3569176 (mod 8388608): B = 4111690834 (mod 9663676416), clock 30, endpoint 494517782 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨4111690834, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4111690834 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 3569392 (mod 8388608): B = 4111939666 (mod 9663676416), clock 30, endpoint 164849237 + 387420489 z. -/
def route1263 : Chain :=
  ⟨⟨4111939666, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4111939666 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 3569406 (mod 8388608): B = 4111955794 (mod 9663676416), clock 30, endpoint 494549651 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨4111955794, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4111955794 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 3570268 (mod 8388608): B = 4112948818 (mod 9663676416), clock 30, endpoint 164889695 + 387420489 z. -/
def route1265 : Chain :=
  ⟨⟨4112948818, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4112948818 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 3570311 (mod 8388608): B = 4112998354 (mod 9663676416), clock 30, endpoint 4452075353 + 10460353203 z. -/
def route1266 : Chain :=
  ⟨⟨4112998354, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4112998354 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 3570484 (mod 8388608): B = 4113197650 (mod 9663676416), clock 30, endpoint 54966557 + 129140163 z. -/
def route1267 : Chain :=
  ⟨⟨4113197650, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4113197650 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 3570606 (mod 8388608): B = 4113338194 (mod 9663676416), clock 30, endpoint 1484147735 + 3486784401 z. -/
def route1268 : Chain :=
  ⟨⟨4113338194, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4113338194 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 3570762 (mod 8388608): B = 4113517906 (mod 9663676416), clock 30, endpoint 494737526 + 1162261467 z. -/
def route1269 : Chain :=
  ⟨⟨4113517906, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4113517906 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 3570826 (mod 8388608): B = 4113591634 (mod 9663676416), clock 30, endpoint 54971822 + 129140163 z. -/
def route1270 : Chain :=
  ⟨⟨4113591634, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4113591634 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 3571234 (mod 8388608): B = 4114061650 (mod 9663676416), clock 30, endpoint 164934308 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨4114061650, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4114061650 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 3571971 (mod 8388608): B = 4114910674 (mod 9663676416), clock 30, endpoint 164968346 + 387420489 z. -/
def route1272 : Chain :=
  ⟨⟨4114910674, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4114910674 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 3573009 (mod 8388608): B = 4116106450 (mod 9663676416), clock 30, endpoint 495048854 + 1162261467 z. -/
def route1273 : Chain :=
  ⟨⟨4116106450, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4116106450 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 3573445 (mod 8388608): B = 4116608722 (mod 9663676416), clock 30, endpoint 55012142 + 129140163 z. -/
def route1274 : Chain :=
  ⟨⟨4116608722, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4116608722 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 3573567 (mod 8388608): B = 4116749266 (mod 9663676416), clock 30, endpoint 165042056 + 387420489 z. -/
def route1275 : Chain :=
  ⟨⟨4116749266, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4116749266 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 3574327 (mod 8388608): B = 4117624786 (mod 9663676416), clock 30, endpoint 165077156 + 387420489 z. -/
def route1276 : Chain :=
  ⟨⟨4117624786, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4117624786 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 3574563 (mod 8388608): B = 4117896658 (mod 9663676416), clock 30, endpoint 165088055 + 387420489 z. -/
def route1277 : Chain :=
  ⟨⟨4117896658, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4117896658 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 3575198 (mod 8388608): B = 4118628178 (mod 9663676416), clock 30, endpoint 495352145 + 1162261467 z. -/
def route1278 : Chain :=
  ⟨⟨4118628178, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4118628178 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 3575251 (mod 8388608): B = 4118689234 (mod 9663676416), clock 30, endpoint 495359489 + 1162261467 z. -/
def route1279 : Chain :=
  ⟨⟨4118689234, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4118689234 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 3576587 (mod 8388608): B = 4120228306 (mod 9663676416), clock 30, endpoint 18353504 + 43046721 z. -/
def route1280 : Chain :=
  ⟨⟨4120228306, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4120228306 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 3576815 (mod 8388608): B = 4120490962 (mod 9663676416), clock 30, endpoint 18354674 + 43046721 z. -/
def route1281 : Chain :=
  ⟨⟨4120490962, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4120490962 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 3577189 (mod 8388608): B = 4120921810 (mod 9663676416), clock 30, endpoint 495628004 + 1162261467 z. -/
def route1282 : Chain :=
  ⟨⟨4120921810, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4120921810 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 3577448 (mod 8388608): B = 4121220178 (mod 9663676416), clock 30, endpoint 4460974985 + 10460353203 z. -/
def route1283 : Chain :=
  ⟨⟨4121220178, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4121220178 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 3577963 (mod 8388608): B = 4121813458 (mod 9663676416), clock 30, endpoint 55081694 + 129140163 z. -/
def route1284 : Chain :=
  ⟨⟨4121813458, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4121813458 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 3578074 (mod 8388608): B = 4121941330 (mod 9663676416), clock 30, endpoint 1487251862 + 3486784401 z. -/
def route1285 : Chain :=
  ⟨⟨4121941330, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4121941330 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 3578291 (mod 8388608): B = 4122191314 (mod 9663676416), clock 30, endpoint 495780689 + 1162261467 z. -/
def route1286 : Chain :=
  ⟨⟨4122191314, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4122191314 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 3578419 (mod 8388608): B = 4122338770 (mod 9663676416), clock 30, endpoint 55088714 + 129140163 z. -/
def route1287 : Chain :=
  ⟨⟨4122338770, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4122338770 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 3578519 (mod 8388608): B = 4122453970 (mod 9663676416), clock 30, endpoint 495812279 + 1162261467 z. -/
def route1288 : Chain :=
  ⟨⟨4122453970, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4122453970 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 3578647 (mod 8388608): B = 4122601426 (mod 9663676416), clock 30, endpoint 55092224 + 129140163 z. -/
def route1289 : Chain :=
  ⟨⟨4122601426, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4122601426 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 3578935 (mod 8388608): B = 4122933202 (mod 9663676416), clock 30, endpoint 495869915 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨4122933202, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4122933202 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 3579939 (mod 8388608): B = 4124089810 (mod 9663676416), clock 30, endpoint 55112114 + 129140163 z. -/
def route1291 : Chain :=
  ⟨⟨4124089810, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4124089810 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 3580222 (mod 8388608): B = 4124415826 (mod 9663676416), clock 30, endpoint 4464434090 + 10460353203 z. -/
def route1292 : Chain :=
  ⟨⟨4124415826, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4124415826 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 3580530 (mod 8388608): B = 4124770642 (mod 9663676416), clock 30, endpoint 1488272717 + 3486784401 z. -/
def route1293 : Chain :=
  ⟨⟨4124770642, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4124770642 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 3580742 (mod 8388608): B = 4125014866 (mod 9663676416), clock 30, endpoint 165373427 + 387420489 z. -/
def route1294 : Chain :=
  ⟨⟨4125014866, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4125014866 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 3580788 (mod 8388608): B = 4125067858 (mod 9663676416), clock 30, endpoint 165375551 + 387420489 z. -/
def route1295 : Chain :=
  ⟨⟨4125067858, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4125067858 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 3581130 (mod 8388608): B = 4125461842 (mod 9663676416), clock 30, endpoint 165391346 + 387420489 z. -/
def route1296 : Chain :=
  ⟨⟨4125461842, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4125461842 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 3581698 (mod 8388608): B = 4126116178 (mod 9663676416), clock 30, endpoint 1488758204 + 3486784401 z. -/
def route1297 : Chain :=
  ⟨⟨4126116178, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4126116178 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 3582059 (mod 8388608): B = 4126532050 (mod 9663676416), clock 30, endpoint 18381584 + 43046721 z. -/
def route1298 : Chain :=
  ⟨⟨4126532050, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4126532050 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 3582194 (mod 8388608): B = 4126687570 (mod 9663676416), clock 30, endpoint 165440486 + 387420489 z. -/
def route1299 : Chain :=
  ⟨⟨4126687570, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4126687570 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 3582447 (mod 8388608): B = 4126979026 (mod 9663676416), clock 30, endpoint 55150724 + 129140163 z. -/
def route1300 : Chain :=
  ⟨⟨4126979026, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4126979026 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 3582616 (mod 8388608): B = 4127173714 (mod 9663676416), clock 30, endpoint 496379927 + 1162261467 z. -/
def route1301 : Chain :=
  ⟨⟨4127173714, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4127173714 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 3582758 (mod 8388608): B = 4127337298 (mod 9663676416), clock 30, endpoint 55155512 + 129140163 z. -/
def route1302 : Chain :=
  ⟨⟨4127337298, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4127337298 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 3582943 (mod 8388608): B = 4127550418 (mod 9663676416), clock 30, endpoint 496425233 + 1162261467 z. -/
def route1303 : Chain :=
  ⟨⟨4127550418, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4127550418 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 3583399 (mod 8388608): B = 4128075730 (mod 9663676416), clock 30, endpoint 496488413 + 1162261467 z. -/
def route1304 : Chain :=
  ⟨⟨4128075730, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4128075730 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 3583815 (mod 8388608): B = 4128554962 (mod 9663676416), clock 30, endpoint 55171784 + 129140163 z. -/
def route1305 : Chain :=
  ⟨⟨4128554962, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4128554962 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 3583870 (mod 8388608): B = 4128618322 (mod 9663676416), clock 30, endpoint 496553672 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨4128618322, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4128618322 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 3584158 (mod 8388608): B = 4128950098 (mod 9663676416), clock 30, endpoint 1489780721 + 3486784401 z. -/
def route1307 : Chain :=
  ⟨⟨4128950098, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4128950098 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 3585394 (mod 8388608): B = 4130373970 (mod 9663676416), clock 30, endpoint 55196093 + 129140163 z. -/
def route1308 : Chain :=
  ⟨⟨4130373970, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4130373970 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 3585860 (mod 8388608): B = 4130910802 (mod 9663676416), clock 30, endpoint 55203266 + 129140163 z. -/
def route1309 : Chain :=
  ⟨⟨4130910802, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4130910802 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 3585974 (mod 8388608): B = 4131042130 (mod 9663676416), clock 30, endpoint 55205021 + 129140163 z. -/
def route1310 : Chain :=
  ⟨⟨4131042130, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4131042130 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 3587342 (mod 8388608): B = 4132618066 (mod 9663676416), clock 30, endpoint 55226081 + 129140163 z. -/
def route1311 : Chain :=
  ⟨⟨4132618066, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4132618066 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 3587408 (mod 8388608): B = 4132694098 (mod 9663676416), clock 30, endpoint 165681290 + 387420489 z. -/
def route1312 : Chain :=
  ⟨⟨4132694098, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4132694098 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 3588739 (mod 8388608): B = 4134227410 (mod 9663676416), clock 30, endpoint 497228282 + 1162261467 z. -/
def route1313 : Chain :=
  ⟨⟨4134227410, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4134227410 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 3589591 (mod 8388608): B = 4135208914 (mod 9663676416), clock 30, endpoint 497346329 + 1162261467 z. -/
def route1314 : Chain :=
  ⟨⟨4135208914, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4135208914 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 3589867 (mod 8388608): B = 4135526866 (mod 9663676416), clock 30, endpoint 497384570 + 1162261467 z. -/
def route1315 : Chain :=
  ⟨⟨4135526866, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4135526866 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 3589890 (mod 8388608): B = 4135553362 (mod 9663676416), clock 30, endpoint 497387756 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨4135553362, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4135553362 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 3590194 (mod 8388608): B = 4135903570 (mod 9663676416), clock 30, endpoint 497429876 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨4135903570, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4135903570 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 3590336 (mod 8388608): B = 4136067154 (mod 9663676416), clock 30, endpoint 497449550 + 1162261467 z. -/
def route1318 : Chain :=
  ⟨⟨4136067154, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4136067154 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 3590357 (mod 8388608): B = 4136091346 (mod 9663676416), clock 30, endpoint 165817487 + 387420489 z. -/
def route1319 : Chain :=
  ⟨⟨4136091346, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4136091346 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 3590387 (mod 8388608): B = 4136125906 (mod 9663676416), clock 30, endpoint 165818873 + 387420489 z. -/
def route1320 : Chain :=
  ⟨⟨4136125906, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4136125906 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 3590399 (mod 8388608): B = 4136139730 (mod 9663676416), clock 30, endpoint 497458280 + 1162261467 z. -/
def route1321 : Chain :=
  ⟨⟨4136139730, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4136139730 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 3590802 (mod 8388608): B = 4136603986 (mod 9663676416), clock 30, endpoint 497514116 + 1162261467 z. -/
def route1322 : Chain :=
  ⟨⟨4136603986, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4136603986 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 3591220 (mod 8388608): B = 4137085522 (mod 9663676416), clock 30, endpoint 497572031 + 1162261467 z. -/
def route1323 : Chain :=
  ⟨⟨4137085522, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4137085522 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 3591615 (mod 8388608): B = 4137540562 (mod 9663676416), clock 30, endpoint 497626760 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨4137540562, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4137540562 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 3591634 (mod 8388608): B = 4137562450 (mod 9663676416), clock 30, endpoint 165876464 + 387420489 z. -/
def route1325 : Chain :=
  ⟨⟨4137562450, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4137562450 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 3592318 (mod 8388608): B = 4138350418 (mod 9663676416), clock 30, endpoint 165908054 + 387420489 z. -/
def route1326 : Chain :=
  ⟨⟨4138350418, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4138350418 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 3593166 (mod 8388608): B = 4139327314 (mod 9663676416), clock 30, endpoint 4480574879 + 10460353203 z. -/
def route1327 : Chain :=
  ⟨⟨4139327314, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4139327314 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 3593382 (mod 8388608): B = 4139576146 (mod 9663676416), clock 30, endpoint 165957194 + 387420489 z. -/
def route1328 : Chain :=
  ⟨⟨4139576146, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4139576146 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 3593667 (mod 8388608): B = 4139904466 (mod 9663676416), clock 30, endpoint 497911070 + 1162261467 z. -/
def route1329 : Chain :=
  ⟨⟨4139904466, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4139904466 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 3594344 (mod 8388608): B = 4140684370 (mod 9663676416), clock 30, endpoint 4482043814 + 10460353203 z. -/
def route1330 : Chain :=
  ⟨⟨4140684370, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4140684370 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 3594479 (mod 8388608): B = 4140839890 (mod 9663676416), clock 30, endpoint 55335953 + 129140163 z. -/
def route1331 : Chain :=
  ⟨⟨4140839890, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4140839890 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 3594591 (mod 8388608): B = 4140968914 (mod 9663676416), clock 30, endpoint 1494117272 + 3486784401 z. -/
def route1332 : Chain :=
  ⟨⟨4140968914, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4140968914 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 3594686 (mod 8388608): B = 4141078354 (mod 9663676416), clock 30, endpoint 4482470279 + 10460353203 z. -/
def route1333 : Chain :=
  ⟨⟨4141078354, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4141078354 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 3595429 (mod 8388608): B = 4141934290 (mod 9663676416), clock 30, endpoint 55350578 + 129140163 z. -/
def route1334 : Chain :=
  ⟨⟨4141934290, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4141934290 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 3595735 (mod 8388608): B = 4142286802 (mod 9663676416), clock 30, endpoint 4483778348 + 10460353203 z. -/
def route1335 : Chain :=
  ⟨⟨4142286802, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4142286802 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 3596434 (mod 8388608): B = 4143092050 (mod 9663676416), clock 30, endpoint 498294443 + 1162261467 z. -/
def route1336 : Chain :=
  ⟨⟨4143092050, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4143092050 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 3596536 (mod 8388608): B = 4143209554 (mod 9663676416), clock 30, endpoint 166102859 + 387420489 z. -/
def route1337 : Chain :=
  ⟨⟨4143209554, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4143209554 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 3596728 (mod 8388608): B = 4143430738 (mod 9663676416), clock 30, endpoint 498335177 + 1162261467 z. -/
def route1338 : Chain :=
  ⟨⟨4143430738, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4143430738 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 3596924 (mod 8388608): B = 4143656530 (mod 9663676416), clock 30, endpoint 166120778 + 387420489 z. -/
def route1339 : Chain :=
  ⟨⟨4143656530, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4143656530 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 3597194 (mod 8388608): B = 4143967570 (mod 9663676416), clock 30, endpoint 498399743 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨4143967570, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4143967570 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 3597201 (mod 8388608): B = 4143975634 (mod 9663676416), clock 30, endpoint 498400715 + 1162261467 z. -/
def route1341 : Chain :=
  ⟨⟨4143975634, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4143975634 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 3597253 (mod 8388608): B = 4144035538 (mod 9663676416), clock 30, endpoint 55378658 + 129140163 z. -/
def route1342 : Chain :=
  ⟨⟨4144035538, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4144035538 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 3597402 (mod 8388608): B = 4144207186 (mod 9663676416), clock 30, endpoint 498428561 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨4144207186, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4144207186 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 3597450 (mod 8388608): B = 4144262482 (mod 9663676416), clock 30, endpoint 498435212 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨4144262482, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4144262482 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 3597646 (mod 8388608): B = 4144488274 (mod 9663676416), clock 30, endpoint 166154123 + 387420489 z. -/
def route1345 : Chain :=
  ⟨⟨4144488274, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4144488274 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 3597700 (mod 8388608): B = 4144550482 (mod 9663676416), clock 30, endpoint 498469850 + 1162261467 z. -/
def route1346 : Chain :=
  ⟨⟨4144550482, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4144550482 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 3598482 (mod 8388608): B = 4145451346 (mod 9663676416), clock 30, endpoint 166192733 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨4145451346, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4145451346 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 3598580 (mod 8388608): B = 4145564242 (mod 9663676416), clock 30, endpoint 498591776 + 1162261467 z. -/
def route1348 : Chain :=
  ⟨⟨4145564242, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4145564242 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 3599366 (mod 8388608): B = 4146469714 (mod 9663676416), clock 30, endpoint 18470396 + 43046721 z. -/
def route1349 : Chain :=
  ⟨⟨4146469714, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4146469714 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 3599502 (mod 8388608): B = 4146626386 (mod 9663676416), clock 30, endpoint 55413281 + 129140163 z. -/
def route1350 : Chain :=
  ⟨⟨4146626386, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4146626386 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 3599637 (mod 8388608): B = 4146781906 (mod 9663676416), clock 30, endpoint 55415360 + 129140163 z. -/
def route1351 : Chain :=
  ⟨⟨4146781906, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4146781906 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 3599979 (mod 8388608): B = 4147175890 (mod 9663676416), clock 30, endpoint 55420625 + 129140163 z. -/
def route1352 : Chain :=
  ⟨⟨4147175890, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4147175890 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 3600279 (mod 8388608): B = 4147521490 (mod 9663676416), clock 30, endpoint 498827180 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨4147521490, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4147521490 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 3600500 (mod 8388608): B = 4147776082 (mod 9663676416), clock 30, endpoint 498857798 + 1162261467 z. -/
def route1354 : Chain :=
  ⟨⟨4147776082, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4147776082 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 3600627 (mod 8388608): B = 4147922386 (mod 9663676416), clock 30, endpoint 498875393 + 1162261467 z. -/
def route1355 : Chain :=
  ⟨⟨4147922386, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4147922386 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 3600751 (mod 8388608): B = 4148065234 (mod 9663676416), clock 30, endpoint 498892574 + 1162261467 z. -/
def route1356 : Chain :=
  ⟨⟨4148065234, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4148065234 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 3600778 (mod 8388608): B = 4148096338 (mod 9663676416), clock 30, endpoint 13470200471 + 31381059609 z. -/
def route1357 : Chain :=
  ⟨⟨4148096338, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4148096338 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 3601431 (mod 8388608): B = 4148848594 (mod 9663676416), clock 30, endpoint 166328930 + 387420489 z. -/
def route1358 : Chain :=
  ⟨⟨4148848594, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4148848594 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 3601590 (mod 8388608): B = 4149031762 (mod 9663676416), clock 30, endpoint 166336274 + 387420489 z. -/
def route1359 : Chain :=
  ⟨⟨4149031762, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4149031762 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 3602822 (mod 8388608): B = 4150451026 (mod 9663676416), clock 30, endpoint 166393172 + 387420489 z. -/
def route1360 : Chain :=
  ⟨⟨4150451026, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4150451026 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 3603174 (mod 8388608): B = 4150856530 (mod 9663676416), clock 30, endpoint 55469810 + 129140163 z. -/
def route1361 : Chain :=
  ⟨⟨4150856530, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4150856530 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 3603307 (mod 8388608): B = 4151009746 (mod 9663676416), clock 30, endpoint 166415573 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨4151009746, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4151009746 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 3603349 (mod 8388608): B = 4151058130 (mod 9663676416), clock 30, endpoint 18490835 + 43046721 z. -/
def route1363 : Chain :=
  ⟨⟨4151058130, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4151058130 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 3603799 (mod 8388608): B = 4151576530 (mod 9663676416), clock 30, endpoint 4493833931 + 10460353203 z. -/
def route1364 : Chain :=
  ⟨⟨4151576530, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4151576530 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 3603934 (mod 8388608): B = 4151732050 (mod 9663676416), clock 30, endpoint 55481510 + 129140163 z. -/
def route1365 : Chain :=
  ⟨⟨4151732050, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4151732050 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 3604395 (mod 8388608): B = 4152263122 (mod 9663676416), clock 30, endpoint 166465820 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨4152263122, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4152263122 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 3604680 (mod 8388608): B = 4152591442 (mod 9663676416), clock 30, endpoint 499436945 + 1162261467 z. -/
def route1367 : Chain :=
  ⟨⟨4152591442, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4152591442 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 3604737 (mod 8388608): B = 4152657106 (mod 9663676416), clock 30, endpoint 166481615 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨4152657106, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4152657106 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 3605340 (mod 8388608): B = 4153351762 (mod 9663676416), clock 30, endpoint 55503155 + 129140163 z. -/
def route1369 : Chain :=
  ⟨⟨4153351762, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4153351762 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 3605630 (mod 8388608): B = 4153685842 (mod 9663676416), clock 30, endpoint 499568573 + 1162261467 z. -/
def route1370 : Chain :=
  ⟨⟨4153685842, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4153685842 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 3605743 (mod 8388608): B = 4153816018 (mod 9663676416), clock 30, endpoint 18503120 + 43046721 z. -/
def route1371 : Chain :=
  ⟨⟨4153816018, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4153816018 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 3606117 (mod 8388608): B = 4154246866 (mod 9663676416), clock 30, endpoint 499636046 + 1162261467 z. -/
def route1372 : Chain :=
  ⟨⟨4154246866, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4154246866 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 3606227 (mod 8388608): B = 4154373586 (mod 9663676416), clock 30, endpoint 166550429 + 387420489 z. -/
def route1373 : Chain :=
  ⟨⟨4154373586, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4154373586 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 3606520 (mod 8388608): B = 4154711122 (mod 9663676416), clock 30, endpoint 499691882 + 1162261467 z. -/
def route1374 : Chain :=
  ⟨⟨4154711122, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4154711122 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 3607139 (mod 8388608): B = 4155424210 (mod 9663676416), clock 30, endpoint 166592549 + 387420489 z. -/
def route1375 : Chain :=
  ⟨⟨4155424210, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4155424210 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 3607599 (mod 8388608): B = 4155954130 (mod 9663676416), clock 30, endpoint 499841381 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨4155954130, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4155954130 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 3607931 (mod 8388608): B = 4156336594 (mod 9663676416), clock 30, endpoint 55543043 + 129140163 z. -/
def route1377 : Chain :=
  ⟨⟨4156336594, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4156336594 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 3607941 (mod 8388608): B = 4156348114 (mod 9663676416), clock 30, endpoint 499888766 + 1162261467 z. -/
def route1378 : Chain :=
  ⟨⟨4156348114, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4156348114 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 3608834 (mod 8388608): B = 4157376850 (mod 9663676416), clock 30, endpoint 166670831 + 387420489 z. -/
def route1379 : Chain :=
  ⟨⟨4157376850, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4157376850 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 3609071 (mod 8388608): B = 4157649874 (mod 9663676416), clock 30, endpoint 55560593 + 129140163 z. -/
def route1380 : Chain :=
  ⟨⟨4157649874, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4157649874 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 3609937 (mod 8388608): B = 4158647506 (mod 9663676416), clock 30, endpoint 500165315 + 1162261467 z. -/
def route1381 : Chain :=
  ⟨⟨4158647506, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4158647506 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 3609989 (mod 8388608): B = 4158707410 (mod 9663676416), clock 30, endpoint 166724174 + 387420489 z. -/
def route1382 : Chain :=
  ⟨⟨4158707410, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4158707410 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 3610325 (mod 8388608): B = 4159094482 (mod 9663676416), clock 30, endpoint 55579898 + 129140163 z. -/
def route1383 : Chain :=
  ⟨⟨4159094482, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4159094482 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 3610931 (mod 8388608): B = 4159792594 (mod 9663676416), clock 30, endpoint 500303036 + 1162261467 z. -/
def route1384 : Chain :=
  ⟨⟨4159792594, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4159792594 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 3611033 (mod 8388608): B = 4159910098 (mod 9663676416), clock 30, endpoint 55590797 + 129140163 z. -/
def route1385 : Chain :=
  ⟨⟨4159910098, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4159910098 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 3611147 (mod 8388608): B = 4160041426 (mod 9663676416), clock 30, endpoint 55592552 + 129140163 z. -/
def route1386 : Chain :=
  ⟨⟨4160041426, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4160041426 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 3611603 (mod 8388608): B = 4160566738 (mod 9663676416), clock 30, endpoint 55599572 + 129140163 z. -/
def route1387 : Chain :=
  ⟨⟨4160566738, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4160566738 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 3611691 (mod 8388608): B = 4160668114 (mod 9663676416), clock 30, endpoint 500408336 + 1162261467 z. -/
def route1388 : Chain :=
  ⟨⟨4160668114, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4160668114 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 3611886 (mod 8388608): B = 4160892754 (mod 9663676416), clock 30, endpoint 4503918188 + 10460353203 z. -/
def route1389 : Chain :=
  ⟨⟨4160892754, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4160892754 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 3612287 (mod 8388608): B = 4161354706 (mod 9663676416), clock 30, endpoint 55610102 + 129140163 z. -/
def route1390 : Chain :=
  ⟨⟨4161354706, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161354706 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 3612308 (mod 8388608): B = 4161378898 (mod 9663676416), clock 30, endpoint 1501481468 + 3486784401 z. -/
def route1391 : Chain :=
  ⟨⟨4161378898, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161378898 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 3612598 (mod 8388608): B = 4161712978 (mod 9663676416), clock 30, endpoint 55614890 + 129140163 z. -/
def route1392 : Chain :=
  ⟨⟨4161712978, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161712978 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 3612674 (mod 8388608): B = 4161800530 (mod 9663676416), clock 30, endpoint 500544533 + 1162261467 z. -/
def route1393 : Chain :=
  ⟨⟨4161800530, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161800530 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 3612710 (mod 8388608): B = 4161842002 (mod 9663676416), clock 30, endpoint 166849841 + 387420489 z. -/
def route1394 : Chain :=
  ⟨⟨4161842002, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161842002 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 3612755 (mod 8388608): B = 4161893842 (mod 9663676416), clock 30, endpoint 166851920 + 387420489 z. -/
def route1395 : Chain :=
  ⟨⟨4161893842, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161893842 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 3613381 (mod 8388608): B = 4162614994 (mod 9663676416), clock 30, endpoint 18542315 + 43046721 z. -/
def route1396 : Chain :=
  ⟨⟨4162614994, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4162614994 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 3613478 (mod 8388608): B = 4162726738 (mod 9663676416), clock 30, endpoint 166885310 + 387420489 z. -/
def route1397 : Chain :=
  ⟨⟨4162726738, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4162726738 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 3613712 (mod 8388608): B = 4162996306 (mod 9663676416), clock 30, endpoint 500688350 + 1162261467 z. -/
def route1398 : Chain :=
  ⟨⟨4162996306, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4162996306 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 3613748 (mod 8388608): B = 4163037778 (mod 9663676416), clock 30, endpoint 500693339 + 1162261467 z. -/
def route1399 : Chain :=
  ⟨⟨4163037778, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163037778 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 3614014 (mod 8388608): B = 4163344210 (mod 9663676416), clock 30, endpoint 500730194 + 1162261467 z. -/
def route1400 : Chain :=
  ⟨⟨4163344210, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163344210 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 3614379 (mod 8388608): B = 4163764690 (mod 9663676416), clock 30, endpoint 500780765 + 1162261467 z. -/
def route1401 : Chain :=
  ⟨⟨4163764690, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163764690 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 3614569 (mod 8388608): B = 4163983570 (mod 9663676416), clock 30, endpoint 500807090 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨4163983570, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163983570 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 3615023 (mod 8388608): B = 4164506578 (mod 9663676416), clock 30, endpoint 55652222 + 129140163 z. -/
def route1403 : Chain :=
  ⟨⟨4164506578, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4164506578 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 3616004 (mod 8388608): B = 4165636690 (mod 9663676416), clock 30, endpoint 55667324 + 129140163 z. -/
def route1404 : Chain :=
  ⟨⟨4165636690, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4165636690 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 3616688 (mod 8388608): B = 4166424658 (mod 9663676416), clock 30, endpoint 55677854 + 129140163 z. -/
def route1405 : Chain :=
  ⟨⟨4166424658, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4166424658 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 3616726 (mod 8388608): B = 4166468434 (mod 9663676416), clock 30, endpoint 55678439 + 129140163 z. -/
def route1406 : Chain :=
  ⟨⟨4166468434, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4166468434 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 3616807 (mod 8388608): B = 4166561746 (mod 9663676416), clock 30, endpoint 167039057 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨4166561746, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4166561746 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 3616872 (mod 8388608): B = 4166636626 (mod 9663676416), clock 30, endpoint 501126176 + 1162261467 z. -/
def route1408 : Chain :=
  ⟨⟨4166636626, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4166636626 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 3617214 (mod 8388608): B = 4167030610 (mod 9663676416), clock 30, endpoint 501173561 + 1162261467 z. -/
def route1409 : Chain :=
  ⟨⟨4167030610, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4167030610 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 3617432 (mod 8388608): B = 4167281746 (mod 9663676416), clock 30, endpoint 501203765 + 1162261467 z. -/
def route1410 : Chain :=
  ⟨⟨4167281746, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4167281746 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 3617650 (mod 8388608): B = 4167532882 (mod 9663676416), clock 30, endpoint 167077991 + 387420489 z. -/
def route1411 : Chain :=
  ⟨⟨4167532882, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4167532882 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 3618130 (mod 8388608): B = 4168085842 (mod 9663676416), clock 30, endpoint 1503901424 + 3486784401 z. -/
def route1412 : Chain :=
  ⟨⟨4168085842, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4168085842 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 3618573 (mod 8388608): B = 4168596178 (mod 9663676416), clock 30, endpoint 6189653 + 14348907 z. -/
def route1413 : Chain :=
  ⟨⟨4168596178, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4168596178 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 3618880 (mod 8388608): B = 4168949842 (mod 9663676416), clock 30, endpoint 1504213166 + 3486784401 z. -/
def route1414 : Chain :=
  ⟨⟨4168949842, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4168949842 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 3619181 (mod 8388608): B = 4169296594 (mod 9663676416), clock 30, endpoint 18572078 + 43046721 z. -/
def route1415 : Chain :=
  ⟨⟨4169296594, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4169296594 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 3619315 (mod 8388608): B = 4169450962 (mod 9663676416), clock 30, endpoint 167154887 + 387420489 z. -/
def route1416 : Chain :=
  ⟨⟨4169450962, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4169450962 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 3619418 (mod 8388608): B = 4169569618 (mod 9663676416), clock 30, endpoint 1504436789 + 3486784401 z. -/
def route1417 : Chain :=
  ⟨⟨4169569618, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4169569618 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 3619422 (mod 8388608): B = 4169574226 (mod 9663676416), clock 30, endpoint 1504438454 + 3486784401 z. -/
def route1418 : Chain :=
  ⟨⟨4169574226, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4169574226 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 3620158 (mod 8388608): B = 4170422098 (mod 9663676416), clock 30, endpoint 167193821 + 387420489 z. -/
def route1419 : Chain :=
  ⟨⟨4170422098, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4170422098 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 3620600 (mod 8388608): B = 4170931282 (mod 9663676416), clock 30, endpoint 1504928099 + 3486784401 z. -/
def route1420 : Chain :=
  ⟨⟨4170931282, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4170931282 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 3620806 (mod 8388608): B = 4171168594 (mod 9663676416), clock 30, endpoint 55741250 + 129140163 z. -/
def route1421 : Chain :=
  ⟨⟨4171168594, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4171168594 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 3621253 (mod 8388608): B = 4171683538 (mod 9663676416), clock 30, endpoint 167244392 + 387420489 z. -/
def route1422 : Chain :=
  ⟨⟨4171683538, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4171683538 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 3621367 (mod 8388608): B = 4171814866 (mod 9663676416), clock 30, endpoint 167249657 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨4171814866, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4171814866 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 3621440 (mod 8388608): B = 4171898962 (mod 9663676416), clock 30, endpoint 501759083 + 1162261467 z. -/
def route1424 : Chain :=
  ⟨⟨4171898962, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4171898962 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 3621747 (mod 8388608): B = 4172252626 (mod 9663676416), clock 30, endpoint 167267207 + 387420489 z. -/
def route1425 : Chain :=
  ⟨⟨4172252626, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172252626 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 3621911 (mod 8388608): B = 4172441554 (mod 9663676416), clock 30, endpoint 501824342 + 1162261467 z. -/
def route1426 : Chain :=
  ⟨⟨4172441554, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172441554 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 3621934 (mod 8388608): B = 4172468050 (mod 9663676416), clock 30, endpoint 501827528 + 1162261467 z. -/
def route1427 : Chain :=
  ⟨⟨4172468050, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172468050 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 3622051 (mod 8388608): B = 4172602834 (mod 9663676416), clock 30, endpoint 167281247 + 387420489 z. -/
def route1428 : Chain :=
  ⟨⟨4172602834, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172602834 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 3622165 (mod 8388608): B = 4172734162 (mod 9663676416), clock 30, endpoint 167286512 + 387420489 z. -/
def route1429 : Chain :=
  ⟨⟨4172734162, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172734162 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 3622200 (mod 8388608): B = 4172774482 (mod 9663676416), clock 30, endpoint 501864383 + 1162261467 z. -/
def route1430 : Chain :=
  ⟨⟨4172774482, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172774482 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 3622211 (mod 8388608): B = 4172787154 (mod 9663676416), clock 30, endpoint 167288636 + 387420489 z. -/
def route1431 : Chain :=
  ⟨⟨4172787154, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4172787154 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 3622515 (mod 8388608): B = 4173137362 (mod 9663676416), clock 30, endpoint 167302676 + 387420489 z. -/
def route1432 : Chain :=
  ⟨⟨4173137362, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4173137362 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 3622538 (mod 8388608): B = 4173163858 (mod 9663676416), clock 30, endpoint 1505733644 + 3486784401 z. -/
def route1433 : Chain :=
  ⟨⟨4173163858, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4173163858 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 3622629 (mod 8388608): B = 4173268690 (mod 9663676416), clock 30, endpoint 167307941 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨4173268690, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4173268690 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 3622735 (mod 8388608): B = 4173390802 (mod 9663676416), clock 30, endpoint 167312837 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨4173390802, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4173390802 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 3622851 (mod 8388608): B = 4173524434 (mod 9663676416), clock 30, endpoint 55772732 + 129140163 z. -/
def route1436 : Chain :=
  ⟨⟨4173524434, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4173524434 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 3623123 (mod 8388608): B = 4173837778 (mod 9663676416), clock 30, endpoint 167330756 + 387420489 z. -/
def route1437 : Chain :=
  ⟨⟨4173837778, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4173837778 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 3623146 (mod 8388608): B = 4173864274 (mod 9663676416), clock 30, endpoint 167331818 + 387420489 z. -/
def route1438 : Chain :=
  ⟨⟨4173864274, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4173864274 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 3623399 (mod 8388608): B = 4174155730 (mod 9663676416), clock 30, endpoint 18593723 + 43046721 z. -/
def route1439 : Chain :=
  ⟨⟨4174155730, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4174155730 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 3623710 (mod 8388608): B = 4174514002 (mod 9663676416), clock 30, endpoint 502073597 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨4174514002, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4174514002 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 3623938 (mod 8388608): B = 4174776658 (mod 9663676416), clock 30, endpoint 502105187 + 1162261467 z. -/
def route1441 : Chain :=
  ⟨⟨4174776658, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4174776658 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 3624261 (mod 8388608): B = 4175148754 (mod 9663676416), clock 30, endpoint 55794440 + 129140163 z. -/
def route1442 : Chain :=
  ⟨⟨4175148754, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4175148754 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 3624286 (mod 8388608): B = 4175177554 (mod 9663676416), clock 30, endpoint 167384468 + 387420489 z. -/
def route1443 : Chain :=
  ⟨⟨4175177554, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4175177554 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 3624471 (mod 8388608): B = 4175390674 (mod 9663676416), clock 30, endpoint 55797671 + 129140163 z. -/
def route1444 : Chain :=
  ⟨⟨4175390674, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4175390674 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 3624579 (mod 8388608): B = 4175515090 (mod 9663676416), clock 30, endpoint 502193999 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨4175515090, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4175515090 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 3624666 (mod 8388608): B = 4175615314 (mod 9663676416), clock 30, endpoint 167402018 + 387420489 z. -/
def route1446 : Chain :=
  ⟨⟨4175615314, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4175615314 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 3624746 (mod 8388608): B = 4175707474 (mod 9663676416), clock 30, endpoint 1506651410 + 3486784401 z. -/
def route1447 : Chain :=
  ⟨⟨4175707474, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4175707474 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 3625331 (mod 8388608): B = 4176381394 (mod 9663676416), clock 30, endpoint 502298192 + 1162261467 z. -/
def route1448 : Chain :=
  ⟨⟨4176381394, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4176381394 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 3625379 (mod 8388608): B = 4176436690 (mod 9663676416), clock 30, endpoint 18603884 + 43046721 z. -/
def route1449 : Chain :=
  ⟨⟨4176436690, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4176436690 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 3625487 (mod 8388608): B = 4176561106 (mod 9663676416), clock 30, endpoint 55813313 + 129140163 z. -/
def route1450 : Chain :=
  ⟨⟨4176561106, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4176561106 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 3627207 (mod 8388608): B = 4178542546 (mod 9663676416), clock 30, endpoint 55839791 + 129140163 z. -/
def route1451 : Chain :=
  ⟨⟨4178542546, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4178542546 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 3627442 (mod 8388608): B = 4178813266 (mod 9663676416), clock 30, endpoint 502590674 + 1162261467 z. -/
def route1452 : Chain :=
  ⟨⟨4178813266, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4178813266 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 3627891 (mod 8388608): B = 4179330514 (mod 9663676416), clock 30, endpoint 55850321 + 129140163 z. -/
def route1453 : Chain :=
  ⟨⟨4179330514, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4179330514 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 3628816 (mod 8388608): B = 4180396114 (mod 9663676416), clock 30, endpoint 167593682 + 387420489 z. -/
def route1454 : Chain :=
  ⟨⟨4180396114, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180396114 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 3628968 (mod 8388608): B = 4180571218 (mod 9663676416), clock 30, endpoint 167600702 + 387420489 z. -/
def route1455 : Chain :=
  ⟨⟨4180571218, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180571218 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 3629029 (mod 8388608): B = 4180641490 (mod 9663676416), clock 30, endpoint 1508431673 + 3486784401 z. -/
def route1456 : Chain :=
  ⟨⟨4180641490, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180641490 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 3629142 (mod 8388608): B = 4180771666 (mod 9663676416), clock 30, endpoint 502826213 + 1162261467 z. -/
def route1457 : Chain :=
  ⟨⟨4180771666, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180771666 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 3629256 (mod 8388608): B = 4180902994 (mod 9663676416), clock 30, endpoint 502842008 + 1162261467 z. -/
def route1458 : Chain :=
  ⟨⟨4180902994, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180902994 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 3629259 (mod 8388608): B = 4180906450 (mod 9663676416), clock 30, endpoint 55871381 + 129140163 z. -/
def route1459 : Chain :=
  ⟨⟨4180906450, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180906450 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 3629310 (mod 8388608): B = 4180965202 (mod 9663676416), clock 30, endpoint 167616497 + 387420489 z. -/
def route1460 : Chain :=
  ⟨⟨4180965202, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180965202 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 3629314 (mod 8388608): B = 4180969810 (mod 9663676416), clock 30, endpoint 502850045 + 1162261467 z. -/
def route1461 : Chain :=
  ⟨⟨4180969810, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180969810 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 3629335 (mod 8388608): B = 4180994002 (mod 9663676416), clock 30, endpoint 55872551 + 129140163 z. -/
def route1462 : Chain :=
  ⟨⟨4180994002, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180994002 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 3629364 (mod 8388608): B = 4181027410 (mod 9663676416), clock 30, endpoint 502856972 + 1162261467 z. -/
def route1463 : Chain :=
  ⟨⟨4181027410, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181027410 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 3629462 (mod 8388608): B = 4181140306 (mod 9663676416), clock 30, endpoint 167623517 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨4181140306, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181140306 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 3629560 (mod 8388608): B = 4181253202 (mod 9663676416), clock 30, endpoint 502884128 + 1162261467 z. -/
def route1465 : Chain :=
  ⟨⟨4181253202, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181253202 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 3629778 (mod 8388608): B = 4181504338 (mod 9663676416), clock 30, endpoint 4526228990 + 10460353203 z. -/
def route1466 : Chain :=
  ⟨⟨4181504338, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181504338 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 3629783 (mod 8388608): B = 4181510098 (mod 9663676416), clock 30, endpoint 18626483 + 43046721 z. -/
def route1467 : Chain :=
  ⟨⟨4181510098, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181510098 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 3629880 (mod 8388608): B = 4181621842 (mod 9663676416), clock 30, endpoint 167642822 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨4181621842, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181621842 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 3630146 (mod 8388608): B = 4181928274 (mod 9663676416), clock 30, endpoint 167655107 + 387420489 z. -/
def route1469 : Chain :=
  ⟨⟨4181928274, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181928274 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 3630602 (mod 8388608): B = 4182453586 (mod 9663676416), clock 30, endpoint 167676167 + 387420489 z. -/
def route1470 : Chain :=
  ⟨⟨4182453586, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4182453586 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 3630834 (mod 8388608): B = 4182720850 (mod 9663676416), clock 30, endpoint 503060645 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨4182720850, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4182720850 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 3631134 (mod 8388608): B = 4183066450 (mod 9663676416), clock 30, endpoint 167700737 + 387420489 z. -/
def route1472 : Chain :=
  ⟨⟨4183066450, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4183066450 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 3631237 (mod 8388608): B = 4183185106 (mod 9663676416), clock 30, endpoint 503116481 + 1162261467 z. -/
def route1473 : Chain :=
  ⟨⟨4183185106, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4183185106 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 3631311 (mod 8388608): B = 4183270354 (mod 9663676416), clock 30, endpoint 55902971 + 129140163 z. -/
def route1474 : Chain :=
  ⟨⟨4183270354, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4183270354 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 3631509 (mod 8388608): B = 4183498450 (mod 9663676416), clock 30, endpoint 55906019 + 129140163 z. -/
def route1475 : Chain :=
  ⟨⟨4183498450, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4183498450 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 3631768 (mod 8388608): B = 4183796818 (mod 9663676416), clock 30, endpoint 1509570155 + 3486784401 z. -/
def route1476 : Chain :=
  ⟨⟨4183796818, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4183796818 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 3631874 (mod 8388608): B = 4183918930 (mod 9663676416), clock 30, endpoint 55911638 + 129140163 z. -/
def route1477 : Chain :=
  ⟨⟨4183918930, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4183918930 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 3631943 (mod 8388608): B = 4183998418 (mod 9663676416), clock 30, endpoint 503214302 + 1162261467 z. -/
def route1478 : Chain :=
  ⟨⟨4183998418, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4183998418 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 3632194 (mod 8388608): B = 4184287570 (mod 9663676416), clock 30, endpoint 503249075 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨4184287570, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184287570 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 3632198 (mod 8388608): B = 4184292178 (mod 9663676416), clock 30, endpoint 167749877 + 387420489 z. -/
def route1480 : Chain :=
  ⟨⟨4184292178, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184292178 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 3632368 (mod 8388608): B = 4184488018 (mod 9663676416), clock 30, endpoint 55919243 + 129140163 z. -/
def route1481 : Chain :=
  ⟨⟨4184488018, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184488018 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 3633076 (mod 8388608): B = 4185303634 (mod 9663676416), clock 30, endpoint 503371280 + 1162261467 z. -/
def route1482 : Chain :=
  ⟨⟨4185303634, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4185303634 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 3633112 (mod 8388608): B = 4185345106 (mod 9663676416), clock 30, endpoint 503376266 + 1162261467 z. -/
def route1483 : Chain :=
  ⟨⟨4185345106, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4185345106 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 3633318 (mod 8388608): B = 4185582418 (mod 9663676416), clock 30, endpoint 55933868 + 129140163 z. -/
def route1484 : Chain :=
  ⟨⟨4185582418, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4185582418 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 3633470 (mod 8388608): B = 4185757522 (mod 9663676416), clock 30, endpoint 55936208 + 129140163 z. -/
def route1485 : Chain :=
  ⟨⟨4185757522, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4185757522 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 3633536 (mod 8388608): B = 4185833554 (mod 9663676416), clock 30, endpoint 167811671 + 387420489 z. -/
def route1486 : Chain :=
  ⟨⟨4185833554, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4185833554 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 3634002 (mod 8388608): B = 4186370386 (mod 9663676416), clock 30, endpoint 55944398 + 129140163 z. -/
def route1487 : Chain :=
  ⟨⟨4186370386, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4186370386 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 3634342 (mod 8388608): B = 4186762066 (mod 9663676416), clock 30, endpoint 1510640057 + 3486784401 z. -/
def route1488 : Chain :=
  ⟨⟨4186762066, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4186762066 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 3634443 (mod 8388608): B = 4186878418 (mod 9663676416), clock 30, endpoint 18650396 + 43046721 z. -/
def route1489 : Chain :=
  ⟨⟨4186878418, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4186878418 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 3634790 (mod 8388608): B = 4187278162 (mod 9663676416), clock 30, endpoint 167869586 + 387420489 z. -/
def route1490 : Chain :=
  ⟨⟨4187278162, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4187278162 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 3634798 (mod 8388608): B = 4187287378 (mod 9663676416), clock 30, endpoint 1510829597 + 3486784401 z. -/
def route1491 : Chain :=
  ⟨⟨4187287378, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4187287378 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 3634838 (mod 8388608): B = 4187333458 (mod 9663676416), clock 30, endpoint 55957268 + 129140163 z. -/
def route1492 : Chain :=
  ⟨⟨4187333458, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4187333458 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 3635588 (mod 8388608): B = 4188197458 (mod 9663676416), clock 30, endpoint 167906441 + 387420489 z. -/
def route1493 : Chain :=
  ⟨⟨4188197458, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4188197458 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 3635636 (mod 8388608): B = 4188252754 (mod 9663676416), clock 30, endpoint 55969553 + 129140163 z. -/
def route1494 : Chain :=
  ⟨⟨4188252754, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4188252754 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 3636147 (mod 8388608): B = 4188841426 (mod 9663676416), clock 30, endpoint 4534170959 + 10460353203 z. -/
def route1495 : Chain :=
  ⟨⟨4188841426, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4188841426 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 3636517 (mod 8388608): B = 4189267666 (mod 9663676416), clock 30, endpoint 55983116 + 129140163 z. -/
def route1496 : Chain :=
  ⟨⟨4189267666, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4189267666 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 3636738 (mod 8388608): B = 4189522258 (mod 9663676416), clock 30, endpoint 55986518 + 129140163 z. -/
def route1497 : Chain :=
  ⟨⟨4189522258, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4189522258 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 3637097 (mod 8388608): B = 4189935826 (mod 9663676416), clock 30, endpoint 503928398 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨4189935826, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4189935826 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 3637232 (mod 8388608): B = 4190091346 (mod 9663676416), clock 30, endpoint 55994123 + 129140163 z. -/
def route1499 : Chain :=
  ⟨⟨4190091346, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4190091346 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 3637359 (mod 8388608): B = 4190237650 (mod 9663676416), clock 30, endpoint 167988233 + 387420489 z. -/
def route1500 : Chain :=
  ⟨⟨4190237650, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4190237650 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 3637375 (mod 8388608): B = 4190256082 (mod 9663676416), clock 30, endpoint 503966915 + 1162261467 z. -/
def route1501 : Chain :=
  ⟨⟨4190256082, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4190256082 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 3637574 (mod 8388608): B = 4190485330 (mod 9663676416), clock 30, endpoint 55999388 + 129140163 z. -/
def route1502 : Chain :=
  ⟨⟨4190485330, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4190485330 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 3637686 (mod 8388608): B = 4190614354 (mod 9663676416), clock 30, endpoint 1512030017 + 3486784401 z. -/
def route1503 : Chain :=
  ⟨⟨4190614354, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4190614354 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 3637745 (mod 8388608): B = 4190682322 (mod 9663676416), clock 30, endpoint 504018179 + 1162261467 z. -/
def route1504 : Chain :=
  ⟨⟨4190682322, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4190682322 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 3638070 (mod 8388608): B = 4191056722 (mod 9663676416), clock 30, endpoint 504063209 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨4191056722, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4191056722 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 3638423 (mod 8388608): B = 4191463378 (mod 9663676416), clock 30, endpoint 168037373 + 387420489 z. -/
def route1506 : Chain :=
  ⟨⟨4191463378, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4191463378 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 3638530 (mod 8388608): B = 4191586642 (mod 9663676416), clock 30, endpoint 1512380828 + 3486784401 z. -/
def route1507 : Chain :=
  ⟨⟨4191586642, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4191586642 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 3638567 (mod 8388608): B = 4191629266 (mod 9663676416), clock 30, endpoint 168044024 + 387420489 z. -/
def route1508 : Chain :=
  ⟨⟨4191629266, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4191629266 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 3638693 (mod 8388608): B = 4191774418 (mod 9663676416), clock 30, endpoint 504149528 + 1162261467 z. -/
def route1509 : Chain :=
  ⟨⟨4191774418, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4191774418 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 3638911 (mod 8388608): B = 4192025554 (mod 9663676416), clock 30, endpoint 56019971 + 129140163 z. -/
def route1510 : Chain :=
  ⟨⟨4192025554, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4192025554 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 3639206 (mod 8388608): B = 4192365394 (mod 9663676416), clock 30, endpoint 168073535 + 387420489 z. -/
def route1511 : Chain :=
  ⟨⟨4192365394, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4192365394 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 3639694 (mod 8388608): B = 4192927570 (mod 9663676416), clock 30, endpoint 504288218 + 1162261467 z. -/
def route1512 : Chain :=
  ⟨⟨4192927570, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4192927570 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 3639698 (mod 8388608): B = 4192932178 (mod 9663676416), clock 30, endpoint 1512866315 + 3486784401 z. -/
def route1513 : Chain :=
  ⟨⟨4192932178, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4192932178 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 3639733 (mod 8388608): B = 4192972498 (mod 9663676416), clock 30, endpoint 56032625 + 129140163 z. -/
def route1514 : Chain :=
  ⟨⟨4192972498, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4192972498 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 3639939 (mod 8388608): B = 4193209810 (mod 9663676416), clock 30, endpoint 504322163 + 1162261467 z. -/
def route1515 : Chain :=
  ⟨⟨4193209810, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4193209810 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 3639951 (mod 8388608): B = 4193223634 (mod 9663676416), clock 30, endpoint 56035982 + 129140163 z. -/
def route1516 : Chain :=
  ⟨⟨4193223634, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4193223634 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 3640041 (mod 8388608): B = 4193327314 (mod 9663676416), clock 30, endpoint 504336296 + 1162261467 z. -/
def route1517 : Chain :=
  ⟨⟨4193327314, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4193327314 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 3640941 (mod 8388608): B = 4194364114 (mod 9663676416), clock 30, endpoint 18683741 + 43046721 z. -/
def route1518 : Chain :=
  ⟨⟨4194364114, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4194364114 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 3641007 (mod 8388608): B = 4194440146 (mod 9663676416), clock 30, endpoint 168156713 + 387420489 z. -/
def route1519 : Chain :=
  ⟨⟨4194440146, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4194440146 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 3641747 (mod 8388608): B = 4195292626 (mod 9663676416), clock 30, endpoint 56063630 + 129140163 z. -/
def route1520 : Chain :=
  ⟨⟨4195292626, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4195292626 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 3641785 (mod 8388608): B = 4195336402 (mod 9663676416), clock 30, endpoint 56064215 + 129140163 z. -/
def route1521 : Chain :=
  ⟨⟨4195336402, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4195336402 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 3641791 (mod 8388608): B = 4195343314 (mod 9663676416), clock 30, endpoint 504578762 + 1162261467 z. -/
def route1522 : Chain :=
  ⟨⟨4195343314, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4195343314 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 3641847 (mod 8388608): B = 4195407826 (mod 9663676416), clock 30, endpoint 504586523 + 1162261467 z. -/
def route1523 : Chain :=
  ⟨⟨4195407826, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4195407826 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 3643051 (mod 8388608): B = 4196794834 (mod 9663676416), clock 30, endpoint 504753338 + 1162261467 z. -/
def route1524 : Chain :=
  ⟨⟨4196794834, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4196794834 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 3644047 (mod 8388608): B = 4197942226 (mod 9663676416), clock 30, endpoint 18699680 + 43046721 z. -/
def route1525 : Chain :=
  ⟨⟨4197942226, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4197942226 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 3644122 (mod 8388608): B = 4198028626 (mod 9663676416), clock 30, endpoint 4544115545 + 10460353203 z. -/
def route1526 : Chain :=
  ⟨⟨4198028626, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4198028626 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 3644293 (mod 8388608): B = 4198225618 (mod 9663676416), clock 30, endpoint 56102825 + 129140163 z. -/
def route1527 : Chain :=
  ⟨⟨4198225618, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4198225618 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 3644946 (mod 8388608): B = 4198977874 (mod 9663676416), clock 30, endpoint 505015895 + 1162261467 z. -/
def route1528 : Chain :=
  ⟨⟨4198977874, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4198977874 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 3645167 (mod 8388608): B = 4199232466 (mod 9663676416), clock 30, endpoint 56116280 + 129140163 z. -/
def route1529 : Chain :=
  ⟨⟨4199232466, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4199232466 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 3645331 (mod 8388608): B = 4199421394 (mod 9663676416), clock 30, endpoint 168356414 + 387420489 z. -/
def route1530 : Chain :=
  ⟨⟨4199421394, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4199421394 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 3645368 (mod 8388608): B = 4199464018 (mod 9663676416), clock 30, endpoint 1515223091 + 3486784401 z. -/
def route1531 : Chain :=
  ⟨⟨4199464018, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4199464018 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 3645663 (mod 8388608): B = 4199803858 (mod 9663676416), clock 30, endpoint 505115237 + 1162261467 z. -/
def route1532 : Chain :=
  ⟨⟨4199803858, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4199803858 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 3645775 (mod 8388608): B = 4199932882 (mod 9663676416), clock 30, endpoint 56125640 + 129140163 z. -/
def route1533 : Chain :=
  ⟨⟨4199932882, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4199932882 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 3645787 (mod 8388608): B = 4199946706 (mod 9663676416), clock 30, endpoint 168377474 + 387420489 z. -/
def route1534 : Chain :=
  ⟨⟨4199946706, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4199946706 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 3646435 (mod 8388608): B = 4200693202 (mod 9663676416), clock 30, endpoint 56135801 + 129140163 z. -/
def route1535 : Chain :=
  ⟨⟨4200693202, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4200693202 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 3646522 (mod 8388608): B = 4200793426 (mod 9663676416), clock 30, endpoint 505234253 + 1162261467 z. -/
def route1536 : Chain :=
  ⟨⟨4200793426, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4200793426 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 3646776 (mod 8388608): B = 4201086034 (mod 9663676416), clock 30, endpoint 168423149 + 387420489 z. -/
def route1537 : Chain :=
  ⟨⟨4201086034, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4201086034 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 3646799 (mod 8388608): B = 4201112530 (mod 9663676416), clock 30, endpoint 1515817901 + 3486784401 z. -/
def route1538 : Chain :=
  ⟨⟨4201112530, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4201112530 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 3646894 (mod 8388608): B = 4201221970 (mod 9663676416), clock 30, endpoint 505285796 + 1162261467 z. -/
def route1539 : Chain :=
  ⟨⟨4201221970, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4201221970 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 3647080 (mod 8388608): B = 4201436242 (mod 9663676416), clock 30, endpoint 168437189 + 387420489 z. -/
def route1540 : Chain :=
  ⟨⟨4201436242, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4201436242 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 3648019 (mod 8388608): B = 4202517970 (mod 9663676416), clock 30, endpoint 505441667 + 1162261467 z. -/
def route1541 : Chain :=
  ⟨⟨4202517970, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4202517970 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 3648337 (mod 8388608): B = 4202884306 (mod 9663676416), clock 30, endpoint 1516457177 + 3486784401 z. -/
def route1542 : Chain :=
  ⟨⟨4202884306, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4202884306 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 3648338 (mod 8388608): B = 4202885458 (mod 9663676416), clock 30, endpoint 505485866 + 1162261467 z. -/
def route1543 : Chain :=
  ⟨⟨4202885458, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4202885458 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 3648906 (mod 8388608): B = 4203539794 (mod 9663676416), clock 30, endpoint 505564562 + 1162261467 z. -/
def route1544 : Chain :=
  ⟨⟨4203539794, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4203539794 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 3648982 (mod 8388608): B = 4203627346 (mod 9663676416), clock 30, endpoint 505575092 + 1162261467 z. -/
def route1545 : Chain :=
  ⟨⟨4203627346, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4203627346 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 3649150 (mod 8388608): B = 4203820882 (mod 9663676416), clock 30, endpoint 56177597 + 129140163 z. -/
def route1546 : Chain :=
  ⟨⟨4203820882, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4203820882 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 3649172 (mod 8388608): B = 4203846226 (mod 9663676416), clock 30, endpoint 505601417 + 1162261467 z. -/
def route1547 : Chain :=
  ⟨⟨4203846226, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4203846226 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 3649346 (mod 8388608): B = 4204046674 (mod 9663676416), clock 30, endpoint 505625525 + 1162261467 z. -/
def route1548 : Chain :=
  ⟨⟨4204046674, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4204046674 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 3649650 (mod 8388608): B = 4204396882 (mod 9663676416), clock 30, endpoint 505667645 + 1162261467 z. -/
def route1549 : Chain :=
  ⟨⟨4204396882, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4204396882 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 3650378 (mod 8388608): B = 4205235538 (mod 9663676416), clock 30, endpoint 505768511 + 1162261467 z. -/
def route1550 : Chain :=
  ⟨⟨4205235538, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4205235538 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 3650516 (mod 8388608): B = 4205394514 (mod 9663676416), clock 30, endpoint 1517362895 + 3486784401 z. -/
def route1551 : Chain :=
  ⟨⟨4205394514, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4205394514 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 3650875 (mod 8388608): B = 4205808082 (mod 9663676416), clock 30, endpoint 56204153 + 129140163 z. -/
def route1552 : Chain :=
  ⟨⟨4205808082, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4205808082 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 3651010 (mod 8388608): B = 4205963602 (mod 9663676416), clock 30, endpoint 1517568230 + 3486784401 z. -/
def route1553 : Chain :=
  ⟨⟨4205963602, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4205963602 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 3651245 (mod 8388608): B = 4206234322 (mod 9663676416), clock 30, endpoint 1517665916 + 3486784401 z. -/
def route1554 : Chain :=
  ⟨⟨4206234322, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4206234322 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 3651764 (mod 8388608): B = 4206832210 (mod 9663676416), clock 30, endpoint 18739280 + 43046721 z. -/
def route1555 : Chain :=
  ⟨⟨4206832210, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4206832210 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 3652038 (mod 8388608): B = 4207147858 (mod 9663676416), clock 30, endpoint 56222057 + 129140163 z. -/
def route1556 : Chain :=
  ⟨⟨4207147858, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4207147858 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 3652590 (mod 8388608): B = 4207783762 (mod 9663676416), clock 30, endpoint 1518224966 + 3486784401 z. -/
def route1557 : Chain :=
  ⟨⟨4207783762, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4207783762 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 3652739 (mod 8388608): B = 4207955410 (mod 9663676416), clock 30, endpoint 506095634 + 1162261467 z. -/
def route1558 : Chain :=
  ⟨⟨4207955410, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4207955410 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 3652855 (mod 8388608): B = 4208089042 (mod 9663676416), clock 30, endpoint 168703904 + 387420489 z. -/
def route1559 : Chain :=
  ⟨⟨4208089042, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208089042 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 3653043 (mod 8388608): B = 4208305618 (mod 9663676416), clock 30, endpoint 506137754 + 1162261467 z. -/
def route1560 : Chain :=
  ⟨⟨4208305618, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208305618 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 3653190 (mod 8388608): B = 4208474962 (mod 9663676416), clock 30, endpoint 168719375 + 387420489 z. -/
def route1561 : Chain :=
  ⟨⟨4208474962, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208474962 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 3653487 (mod 8388608): B = 4208817106 (mod 9663676416), clock 30, endpoint 168733091 + 387420489 z. -/
def route1562 : Chain :=
  ⟨⟨4208817106, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208817106 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 3653560 (mod 8388608): B = 4208901202 (mod 9663676416), clock 30, endpoint 506209385 + 1162261467 z. -/
def route1563 : Chain :=
  ⟨⟨4208901202, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208901202 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 3653571 (mod 8388608): B = 4208913874 (mod 9663676416), clock 30, endpoint 168736970 + 387420489 z. -/
def route1564 : Chain :=
  ⟨⟨4208913874, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208913874 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 3653609 (mod 8388608): B = 4208957650 (mod 9663676416), clock 30, endpoint 168738725 + 387420489 z. -/
def route1565 : Chain :=
  ⟨⟨4208957650, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208957650 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 3653826 (mod 8388608): B = 4209207634 (mod 9663676416), clock 30, endpoint 506246240 + 1162261467 z. -/
def route1566 : Chain :=
  ⟨⟨4209207634, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4209207634 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 3653864 (mod 8388608): B = 4209251410 (mod 9663676416), clock 30, endpoint 506251505 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨4209251410, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4209251410 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 3653951 (mod 8388608): B = 4209351634 (mod 9663676416), clock 30, endpoint 168754520 + 387420489 z. -/
def route1568 : Chain :=
  ⟨⟨4209351634, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4209351634 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 3653989 (mod 8388608): B = 4209395410 (mod 9663676416), clock 30, endpoint 168756275 + 387420489 z. -/
def route1569 : Chain :=
  ⟨⟨4209395410, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4209395410 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 3654399 (mod 8388608): B = 4209867730 (mod 9663676416), clock 30, endpoint 168775211 + 387420489 z. -/
def route1570 : Chain :=
  ⟨⟨4209867730, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4209867730 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 3654776 (mod 8388608): B = 4210302034 (mod 9663676416), clock 30, endpoint 506377865 + 1162261467 z. -/
def route1571 : Chain :=
  ⟨⟨4210302034, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4210302034 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 3655095 (mod 8388608): B = 4210669522 (mod 9663676416), clock 30, endpoint 506422064 + 1162261467 z. -/
def route1572 : Chain :=
  ⟨⟨4210669522, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4210669522 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 3655266 (mod 8388608): B = 4210866514 (mod 9663676416), clock 30, endpoint 168815252 + 387420489 z. -/
def route1573 : Chain :=
  ⟨⟨4210866514, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4210866514 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 3656558 (mod 8388608): B = 4212354898 (mod 9663676416), clock 30, endpoint 168874922 + 387420489 z. -/
def route1574 : Chain :=
  ⟨⟨4212354898, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212354898 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 3656591 (mod 8388608): B = 4212392914 (mod 9663676416), clock 30, endpoint 56292149 + 129140163 z. -/
def route1575 : Chain :=
  ⟨⟨4212392914, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212392914 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 3656819 (mod 8388608): B = 4212655570 (mod 9663676416), clock 30, endpoint 56295659 + 129140163 z. -/
def route1576 : Chain :=
  ⟨⟨4212655570, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212655570 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 3657102 (mod 8388608): B = 4212981586 (mod 9663676416), clock 30, endpoint 4560301235 + 10460353203 z. -/
def route1577 : Chain :=
  ⟨⟨4212981586, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212981586 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 3657561 (mod 8388608): B = 4213510354 (mod 9663676416), clock 30, endpoint 168921245 + 387420489 z. -/
def route1578 : Chain :=
  ⟨⟨4213510354, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4213510354 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 3657679 (mod 8388608): B = 4213646290 (mod 9663676416), clock 30, endpoint 506780084 + 1162261467 z. -/
def route1579 : Chain :=
  ⟨⟨4213646290, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4213646290 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 3658073 (mod 8388608): B = 4214100178 (mod 9663676416), clock 30, endpoint 56314964 + 129140163 z. -/
def route1580 : Chain :=
  ⟨⟨4214100178, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4214100178 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 3658085 (mod 8388608): B = 4214114002 (mod 9663676416), clock 30, endpoint 168945446 + 387420489 z. -/
def route1581 : Chain :=
  ⟨⟨4214114002, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4214114002 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 3658709 (mod 8388608): B = 4214832850 (mod 9663676416), clock 30, endpoint 168974264 + 387420489 z. -/
def route1582 : Chain :=
  ⟨⟨4214832850, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4214832850 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 3658757 (mod 8388608): B = 4214888146 (mod 9663676416), clock 30, endpoint 56325494 + 129140163 z. -/
def route1583 : Chain :=
  ⟨⟨4214888146, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4214888146 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 3658993 (mod 8388608): B = 4215160018 (mod 9663676416), clock 30, endpoint 1520886419 + 3486784401 z. -/
def route1584 : Chain :=
  ⟨⟨4215160018, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4215160018 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 3659099 (mod 8388608): B = 4215282130 (mod 9663676416), clock 30, endpoint 56330759 + 129140163 z. -/
def route1585 : Chain :=
  ⟨⟨4215282130, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4215282130 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 3659142 (mod 8388608): B = 4215331666 (mod 9663676416), clock 30, endpoint 168994262 + 387420489 z. -/
def route1586 : Chain :=
  ⟨⟨4215331666, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4215331666 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 3659408 (mod 8388608): B = 4215638098 (mod 9663676416), clock 30, endpoint 169006547 + 387420489 z. -/
def route1587 : Chain :=
  ⟨⟨4215638098, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4215638098 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 3659631 (mod 8388608): B = 4215894994 (mod 9663676416), clock 30, endpoint 56338949 + 129140163 z. -/
def route1588 : Chain :=
  ⟨⟨4215894994, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4215894994 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 3659719 (mod 8388608): B = 4215996370 (mod 9663676416), clock 30, endpoint 507062729 + 1162261467 z. -/
def route1589 : Chain :=
  ⟨⟨4215996370, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4215996370 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 3659902 (mod 8388608): B = 4216207186 (mod 9663676416), clock 30, endpoint 169029362 + 387420489 z. -/
def route1590 : Chain :=
  ⟨⟨4216207186, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4216207186 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 3659909 (mod 8388608): B = 4216215250 (mod 9663676416), clock 30, endpoint 507089054 + 1162261467 z. -/
def route1591 : Chain :=
  ⟨⟨4216215250, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4216215250 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 3660170 (mod 8388608): B = 4216515922 (mod 9663676416), clock 30, endpoint 507125216 + 1162261467 z. -/
def route1592 : Chain :=
  ⟨⟨4216515922, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4216515922 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 3660208 (mod 8388608): B = 4216559698 (mod 9663676416), clock 30, endpoint 56347832 + 129140163 z. -/
def route1593 : Chain :=
  ⟨⟨4216559698, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4216559698 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 3660421 (mod 8388608): B = 4216805074 (mod 9663676416), clock 30, endpoint 18783704 + 43046721 z. -/
def route1594 : Chain :=
  ⟨⟨4216805074, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4216805074 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 3660557 (mod 8388608): B = 4216961746 (mod 9663676416), clock 30, endpoint 56353205 + 129140163 z. -/
def route1595 : Chain :=
  ⟨⟨4216961746, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4216961746 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 3660610 (mod 8388608): B = 4217022802 (mod 9663676416), clock 30, endpoint 507186179 + 1162261467 z. -/
def route1596 : Chain :=
  ⟨⟨4217022802, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217022802 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 3660671 (mod 8388608): B = 4217093074 (mod 9663676416), clock 30, endpoint 56354960 + 129140163 z. -/
def route1597 : Chain :=
  ⟨⟨4217093074, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217093074 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 3660750 (mod 8388608): B = 4217184082 (mod 9663676416), clock 30, endpoint 507205577 + 1162261467 z. -/
def route1598 : Chain :=
  ⟨⟨4217184082, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217184082 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 3660782 (mod 8388608): B = 4217220946 (mod 9663676416), clock 30, endpoint 1521630029 + 3486784401 z. -/
def route1599 : Chain :=
  ⟨⟨4217220946, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217220946 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 3660864 (mod 8388608): B = 4217315410 (mod 9663676416), clock 30, endpoint 507221372 + 1162261467 z. -/
def route1600 : Chain :=
  ⟨⟨4217315410, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217315410 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 3660892 (mod 8388608): B = 4217347666 (mod 9663676416), clock 30, endpoint 56358362 + 129140163 z. -/
def route1601 : Chain :=
  ⟨⟨4217347666, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217347666 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 3661118 (mod 8388608): B = 4217608018 (mod 9663676416), clock 30, endpoint 169085522 + 387420489 z. -/
def route1602 : Chain :=
  ⟨⟨4217608018, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217608018 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 3661589 (mod 8388608): B = 4218150610 (mod 9663676416), clock 30, endpoint 18789698 + 43046721 z. -/
def route1603 : Chain :=
  ⟨⟨4218150610, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4218150610 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 3661784 (mod 8388608): B = 4218375250 (mod 9663676416), clock 30, endpoint 4566139553 + 10460353203 z. -/
def route1604 : Chain :=
  ⟨⟨4218375250, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4218375250 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 3661875 (mod 8388608): B = 4218480082 (mod 9663676416), clock 30, endpoint 507361448 + 1162261467 z. -/
def route1605 : Chain :=
  ⟨⟨4218480082, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4218480082 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 3662456 (mod 8388608): B = 4219149394 (mod 9663676416), clock 30, endpoint 169147316 + 387420489 z. -/
def route1606 : Chain :=
  ⟨⟨4219149394, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4219149394 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 3662635 (mod 8388608): B = 4219355602 (mod 9663676416), clock 30, endpoint 507466748 + 1162261467 z. -/
def route1607 : Chain :=
  ⟨⟨4219355602, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4219355602 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 3663887 (mod 8388608): B = 4220797906 (mod 9663676416), clock 30, endpoint 56404469 + 129140163 z. -/
def route1608 : Chain :=
  ⟨⟨4220797906, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4220797906 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 3663927 (mod 8388608): B = 4220843986 (mod 9663676416), clock 30, endpoint 507645758 + 1162261467 z. -/
def route1609 : Chain :=
  ⟨⟨4220843986, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4220843986 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 3664151 (mod 8388608): B = 4221102034 (mod 9663676416), clock 30, endpoint 169225598 + 387420489 z. -/
def route1610 : Chain :=
  ⟨⟨4221102034, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4221102034 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 3664639 (mod 8388608): B = 4221664210 (mod 9663676416), clock 30, endpoint 507744407 + 1162261467 z. -/
def route1611 : Chain :=
  ⟨⟨4221664210, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4221664210 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 3665134 (mod 8388608): B = 4222234450 (mod 9663676416), clock 30, endpoint 56423666 + 129140163 z. -/
def route1612 : Chain :=
  ⟨⟨4222234450, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4222234450 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 3665139 (mod 8388608): B = 4222240210 (mod 9663676416), clock 30, endpoint 169271228 + 387420489 z. -/
def route1613 : Chain :=
  ⟨⟨4222240210, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4222240210 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 3665167 (mod 8388608): B = 4222272466 (mod 9663676416), clock 30, endpoint 169272524 + 387420489 z. -/
def route1614 : Chain :=
  ⟨⟨4222272466, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4222272466 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 3665265 (mod 8388608): B = 4222385362 (mod 9663676416), clock 30, endpoint 4570480262 + 10460353203 z. -/
def route1615 : Chain :=
  ⟨⟨4222385362, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4222385362 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 3666462 (mod 8388608): B = 4223764306 (mod 9663676416), clock 30, endpoint 1523990963 + 3486784401 z. -/
def route1616 : Chain :=
  ⟨⟨4223764306, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4223764306 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 3666502 (mod 8388608): B = 4223810386 (mod 9663676416), clock 30, endpoint 56444726 + 129140163 z. -/
def route1617 : Chain :=
  ⟨⟨4223810386, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4223810386 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 3667252 (mod 8388608): B = 4224674386 (mod 9663676416), clock 30, endpoint 169368815 + 387420489 z. -/
def route1618 : Chain :=
  ⟨⟨4224674386, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4224674386 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 3667844 (mod 8388608): B = 4225356370 (mod 9663676416), clock 30, endpoint 508188467 + 1162261467 z. -/
def route1619 : Chain :=
  ⟨⟨4225356370, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4225356370 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 3668024 (mod 8388608): B = 4225563730 (mod 9663676416), clock 30, endpoint 508213406 + 1162261467 z. -/
def route1620 : Chain :=
  ⟨⟨4225563730, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4225563730 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 3668409 (mod 8388608): B = 4226007250 (mod 9663676416), clock 30, endpoint 56474084 + 129140163 z. -/
def route1621 : Chain :=
  ⟨⟨4226007250, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4226007250 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 3668637 (mod 8388608): B = 4226269906 (mod 9663676416), clock 30, endpoint 56477594 + 129140163 z. -/
def route1622 : Chain :=
  ⟨⟨4226269906, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4226269906 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 3668843 (mod 8388608): B = 4226507218 (mod 9663676416), clock 30, endpoint 18826922 + 43046721 z. -/
def route1623 : Chain :=
  ⟨⟨4226507218, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4226507218 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 3668977 (mod 8388608): B = 4226661586 (mod 9663676416), clock 30, endpoint 169448483 + 387420489 z. -/
def route1624 : Chain :=
  ⟨⟨4226661586, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4226661586 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 3669207 (mod 8388608): B = 4226926546 (mod 9663676416), clock 30, endpoint 508377314 + 1162261467 z. -/
def route1625 : Chain :=
  ⟨⟨4226926546, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4226926546 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 3669319 (mod 8388608): B = 4227055570 (mod 9663676416), clock 30, endpoint 169464278 + 387420489 z. -/
def route1626 : Chain :=
  ⟨⟨4227055570, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4227055570 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 3669354 (mod 8388608): B = 4227095890 (mod 9663676416), clock 30, endpoint 508397681 + 1162261467 z. -/
def route1627 : Chain :=
  ⟨⟨4227095890, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4227095890 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 3669371 (mod 8388608): B = 4227115474 (mod 9663676416), clock 30, endpoint 169466681 + 387420489 z. -/
def route1628 : Chain :=
  ⟨⟨4227115474, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4227115474 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 3669658 (mod 8388608): B = 4227446098 (mod 9663676416), clock 30, endpoint 508439801 + 1162261467 z. -/
def route1629 : Chain :=
  ⟨⟨4227446098, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4227446098 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 3670023 (mod 8388608): B = 4227866578 (mod 9663676416), clock 30, endpoint 4576413350 + 10460353203 z. -/
def route1630 : Chain :=
  ⟨⟨4227866578, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4227866578 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 3670066 (mod 8388608): B = 4227916114 (mod 9663676416), clock 30, endpoint 508496330 + 1162261467 z. -/
def route1631 : Chain :=
  ⟨⟨4227916114, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4227916114 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 3670346 (mod 8388608): B = 4228238674 (mod 9663676416), clock 30, endpoint 1525605374 + 3486784401 z. -/
def route1632 : Chain :=
  ⟨⟨4228238674, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228238674 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 3670353 (mod 8388608): B = 4228246738 (mod 9663676416), clock 30, endpoint 169512032 + 387420489 z. -/
def route1633 : Chain :=
  ⟨⟨4228246738, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228246738 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 3670574 (mod 8388608): B = 4228501330 (mod 9663676416), clock 30, endpoint 1525700144 + 3486784401 z. -/
def route1634 : Chain :=
  ⟨⟨4228501330, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228501330 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 3670575 (mod 8388608): B = 4228502482 (mod 9663676416), clock 30, endpoint 56507429 + 129140163 z. -/
def route1635 : Chain :=
  ⟨⟨4228502482, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228502482 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 3670618 (mod 8388608): B = 4228552018 (mod 9663676416), clock 30, endpoint 1525718432 + 3486784401 z. -/
def route1636 : Chain :=
  ⟨⟨4228552018, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228552018 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 3670999 (mod 8388608): B = 4228990930 (mod 9663676416), clock 30, endpoint 169541867 + 387420489 z. -/
def route1637 : Chain :=
  ⟨⟨4228990930, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228990930 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 3671269 (mod 8388608): B = 4229301970 (mod 9663676416), clock 30, endpoint 508663010 + 1162261467 z. -/
def route1638 : Chain :=
  ⟨⟨4229301970, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4229301970 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 3671363 (mod 8388608): B = 4229410258 (mod 9663676416), clock 30, endpoint 508676033 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨4229410258, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4229410258 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 3671379 (mod 8388608): B = 4229428690 (mod 9663676416), clock 30, endpoint 169559417 + 387420489 z. -/
def route1640 : Chain :=
  ⟨⟨4229428690, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4229428690 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 3671423 (mod 8388608): B = 4229479378 (mod 9663676416), clock 30, endpoint 169561451 + 387420489 z. -/
def route1641 : Chain :=
  ⟨⟨4229479378, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4229479378 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 3671478 (mod 8388608): B = 4229542738 (mod 9663676416), clock 30, endpoint 169563989 + 387420489 z. -/
def route1642 : Chain :=
  ⟨⟨4229542738, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4229542738 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 3671493 (mod 8388608): B = 4229560018 (mod 9663676416), clock 30, endpoint 169564682 + 387420489 z. -/
def route1643 : Chain :=
  ⟨⟨4229560018, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4229560018 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 3671554 (mod 8388608): B = 4229630290 (mod 9663676416), clock 30, endpoint 169567499 + 387420489 z. -/
def route1644 : Chain :=
  ⟨⟨4229630290, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4229630290 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 3672385 (mod 8388608): B = 4230587602 (mod 9663676416), clock 30, endpoint 56535293 + 129140163 z. -/
def route1645 : Chain :=
  ⟨⟨4230587602, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4230587602 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 3672485 (mod 8388608): B = 4230702802 (mod 9663676416), clock 30, endpoint 508831490 + 1162261467 z. -/
def route1646 : Chain :=
  ⟨⟨4230702802, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4230702802 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 3672504 (mod 8388608): B = 4230724690 (mod 9663676416), clock 30, endpoint 169611374 + 387420489 z. -/
def route1647 : Chain :=
  ⟨⟨4230724690, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4230724690 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 3672599 (mod 8388608): B = 4230834130 (mod 9663676416), clock 30, endpoint 508847285 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨4230834130, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4230834130 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 3673048 (mod 8388608): B = 4231351378 (mod 9663676416), clock 30, endpoint 4580185439 + 10460353203 z. -/
def route1649 : Chain :=
  ⟨⟨4231351378, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4231351378 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 3673753 (mod 8388608): B = 4232163538 (mod 9663676416), clock 30, endpoint 56556353 + 129140163 z. -/
def route1650 : Chain :=
  ⟨⟨4232163538, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4232163538 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 3674247 (mod 8388608): B = 4232732626 (mod 9663676416), clock 30, endpoint 56563958 + 129140163 z. -/
def route1651 : Chain :=
  ⟨⟨4232732626, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4232732626 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 3674655 (mod 8388608): B = 4233202642 (mod 9663676416), clock 30, endpoint 169710716 + 387420489 z. -/
def route1652 : Chain :=
  ⟨⟨4233202642, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233202642 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 3674715 (mod 8388608): B = 4233271762 (mod 9663676416), clock 30, endpoint 169713488 + 387420489 z. -/
def route1653 : Chain :=
  ⟨⟨4233271762, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233271762 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 3674737 (mod 8388608): B = 4233297106 (mod 9663676416), clock 30, endpoint 509143508 + 1162261467 z. -/
def route1654 : Chain :=
  ⟨⟨4233297106, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233297106 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 3674784 (mod 8388608): B = 4233351250 (mod 9663676416), clock 30, endpoint 169716674 + 387420489 z. -/
def route1655 : Chain :=
  ⟨⟨4233351250, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233351250 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 3675010 (mod 8388608): B = 4233611602 (mod 9663676416), clock 30, endpoint 1527543998 + 3486784401 z. -/
def route1656 : Chain :=
  ⟨⟨4233611602, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233611602 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 3675121 (mod 8388608): B = 4233739474 (mod 9663676416), clock 30, endpoint 56577413 + 129140163 z. -/
def route1657 : Chain :=
  ⟨⟨4233739474, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233739474 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 3675463 (mod 8388608): B = 4234133458 (mod 9663676416), clock 30, endpoint 56582678 + 129140163 z. -/
def route1658 : Chain :=
  ⟨⟨4234133458, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4234133458 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 3675575 (mod 8388608): B = 4234262482 (mod 9663676416), clock 30, endpoint 1527778847 + 3486784401 z. -/
def route1659 : Chain :=
  ⟨⟨4234262482, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4234262482 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 3675606 (mod 8388608): B = 4234298194 (mod 9663676416), clock 30, endpoint 509263910 + 1162261467 z. -/
def route1660 : Chain :=
  ⟨⟨4234298194, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4234298194 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 3675810 (mod 8388608): B = 4234533202 (mod 9663676416), clock 30, endpoint 169764059 + 387420489 z. -/
def route1661 : Chain :=
  ⟨⟨4234533202, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4234533202 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 3676160 (mod 8388608): B = 4234936402 (mod 9663676416), clock 30, endpoint 169780223 + 387420489 z. -/
def route1662 : Chain :=
  ⟨⟨4234936402, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4234936402 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 3676168 (mod 8388608): B = 4234945618 (mod 9663676416), clock 30, endpoint 1528025330 + 3486784401 z. -/
def route1663 : Chain :=
  ⟨⟨4234945618, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4234945618 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 3676176 (mod 8388608): B = 4234954834 (mod 9663676416), clock 30, endpoint 509342885 + 1162261467 z. -/
def route1664 : Chain :=
  ⟨⟨4234954834, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4234954834 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 3676306 (mod 8388608): B = 4235104594 (mod 9663676416), clock 30, endpoint 509360897 + 1162261467 z. -/
def route1665 : Chain :=
  ⟨⟨4235104594, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4235104594 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 3677038 (mod 8388608): B = 4235947858 (mod 9663676416), clock 30, endpoint 509462318 + 1162261467 z. -/
def route1666 : Chain :=
  ⟨⟨4235947858, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4235947858 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 3677110 (mod 8388608): B = 4236030802 (mod 9663676416), clock 30, endpoint 169824098 + 387420489 z. -/
def route1667 : Chain :=
  ⟨⟨4236030802, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4236030802 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 3677330 (mod 8388608): B = 4236284242 (mod 9663676416), clock 30, endpoint 169834259 + 387420489 z. -/
def route1668 : Chain :=
  ⟨⟨4236284242, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4236284242 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 3677406 (mod 8388608): B = 4236371794 (mod 9663676416), clock 30, endpoint 169837769 + 387420489 z. -/
def route1669 : Chain :=
  ⟨⟨4236371794, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4236371794 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 3677646 (mod 8388608): B = 4236648274 (mod 9663676416), clock 30, endpoint 509546558 + 1162261467 z. -/
def route1670 : Chain :=
  ⟨⟨4236648274, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4236648274 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 3677733 (mod 8388608): B = 4236748498 (mod 9663676416), clock 30, endpoint 169852871 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨4236748498, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4236748498 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 3678558 (mod 8388608): B = 4237698898 (mod 9663676416), clock 30, endpoint 509672918 + 1162261467 z. -/
def route1672 : Chain :=
  ⟨⟨4237698898, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4237698898 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 3678789 (mod 8388608): B = 4237965010 (mod 9663676416), clock 30, endpoint 18877961 + 43046721 z. -/
def route1673 : Chain :=
  ⟨⟨4237965010, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4237965010 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 3678961 (mod 8388608): B = 4238163154 (mod 9663676416), clock 30, endpoint 509728754 + 1162261467 z. -/
def route1674 : Chain :=
  ⟨⟨4238163154, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4238163154 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 3679103 (mod 8388608): B = 4238326738 (mod 9663676416), clock 30, endpoint 18879572 + 43046721 z. -/
def route1675 : Chain :=
  ⟨⟨4238326738, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4238326738 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 3679149 (mod 8388608): B = 4238379730 (mod 9663676416), clock 30, endpoint 56639423 + 129140163 z. -/
def route1676 : Chain :=
  ⟨⟨4238379730, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4238379730 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 3679792 (mod 8388608): B = 4239120466 (mod 9663676416), clock 30, endpoint 509843891 + 1162261467 z. -/
def route1677 : Chain :=
  ⟨⟨4239120466, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4239120466 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 3679888 (mod 8388608): B = 4239231058 (mod 9663676416), clock 30, endpoint 509857193 + 1162261467 z. -/
def route1678 : Chain :=
  ⟨⟨4239231058, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4239231058 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 3680722 (mod 8388608): B = 4240191826 (mod 9663676416), clock 30, endpoint 509972744 + 1162261467 z. -/
def route1679 : Chain :=
  ⟨⟨4240191826, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4240191826 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 3680819 (mod 8388608): B = 4240303570 (mod 9663676416), clock 30, endpoint 169995395 + 387420489 z. -/
def route1680 : Chain :=
  ⟨⟨4240303570, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4240303570 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 3681102 (mod 8388608): B = 4240629586 (mod 9663676416), clock 30, endpoint 510025394 + 1162261467 z. -/
def route1681 : Chain :=
  ⟨⟨4240629586, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4240629586 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 3681314 (mod 8388608): B = 4240873810 (mod 9663676416), clock 30, endpoint 510054767 + 1162261467 z. -/
def route1682 : Chain :=
  ⟨⟨4240873810, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4240873810 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 3681464 (mod 8388608): B = 4241046610 (mod 9663676416), clock 30, endpoint 1530226649 + 3486784401 z. -/
def route1683 : Chain :=
  ⟨⟨4241046610, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4241046610 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 3681686 (mod 8388608): B = 4241302354 (mod 9663676416), clock 30, endpoint 1530318926 + 3486784401 z. -/
def route1684 : Chain :=
  ⟨⟨4241302354, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4241302354 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 3681861 (mod 8388608): B = 4241503954 (mod 9663676416), clock 30, endpoint 56681174 + 129140163 z. -/
def route1685 : Chain :=
  ⟨⟨4241503954, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4241503954 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 3682252 (mod 8388608): B = 4241954386 (mod 9663676416), clock 30, endpoint 510184730 + 1162261467 z. -/
def route1686 : Chain :=
  ⟨⟨4241954386, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4241954386 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 3682415 (mod 8388608): B = 4242142162 (mod 9663676416), clock 30, endpoint 170069105 + 387420489 z. -/
def route1687 : Chain :=
  ⟨⟨4242142162, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4242142162 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 3683118 (mod 8388608): B = 4242952018 (mod 9663676416), clock 30, endpoint 4592742437 + 10460353203 z. -/
def route1688 : Chain :=
  ⟨⟨4242952018, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4242952018 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 3683807 (mod 8388608): B = 4243745746 (mod 9663676416), clock 30, endpoint 510400178 + 1162261467 z. -/
def route1689 : Chain :=
  ⟨⟨4243745746, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4243745746 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 3684255 (mod 8388608): B = 4244261842 (mod 9663676416), clock 30, endpoint 1531386749 + 3486784401 z. -/
def route1690 : Chain :=
  ⟨⟨4244261842, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4244261842 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 3684483 (mod 8388608): B = 4244524498 (mod 9663676416), clock 30, endpoint 1531481519 + 3486784401 z. -/
def route1691 : Chain :=
  ⟨⟨4244524498, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4244524498 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 3684529 (mod 8388608): B = 4244577490 (mod 9663676416), clock 30, endpoint 510500213 + 1162261467 z. -/
def route1692 : Chain :=
  ⟨⟨4244577490, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4244577490 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 3684728 (mod 8388608): B = 4244806738 (mod 9663676416), clock 30, endpoint 56725310 + 129140163 z. -/
def route1693 : Chain :=
  ⟨⟨4244806738, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4244806738 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 3685203 (mod 8388608): B = 4245353938 (mod 9663676416), clock 30, endpoint 170197868 + 387420489 z. -/
def route1694 : Chain :=
  ⟨⟨4245353938, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4245353938 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 3685235 (mod 8388608): B = 4245390802 (mod 9663676416), clock 30, endpoint 170199344 + 387420489 z. -/
def route1695 : Chain :=
  ⟨⟨4245390802, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4245390802 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 3685253 (mod 8388608): B = 4245411538 (mod 9663676416), clock 30, endpoint 510600530 + 1162261467 z. -/
def route1696 : Chain :=
  ⟨⟨4245411538, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4245411538 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 3685721 (mod 8388608): B = 4245950674 (mod 9663676416), clock 30, endpoint 170221790 + 387420489 z. -/
def route1697 : Chain :=
  ⟨⟨4245950674, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4245950674 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 3685855 (mod 8388608): B = 4246105042 (mod 9663676416), clock 30, endpoint 4596155399 + 10460353203 z. -/
def route1698 : Chain :=
  ⟨⟨4246105042, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4246105042 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 3686106 (mod 8388608): B = 4246394194 (mod 9663676416), clock 30, endpoint 1532156129 + 3486784401 z. -/
def route1699 : Chain :=
  ⟨⟨4246394194, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4246394194 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 3686279 (mod 8388608): B = 4246593490 (mod 9663676416), clock 30, endpoint 510742685 + 1162261467 z. -/
def route1700 : Chain :=
  ⟨⟨4246593490, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4246593490 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 3686747 (mod 8388608): B = 4247132626 (mod 9663676416), clock 30, endpoint 170269175 + 387420489 z. -/
def route1701 : Chain :=
  ⟨⟨4247132626, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4247132626 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 3686759 (mod 8388608): B = 4247146450 (mod 9663676416), clock 30, endpoint 510809186 + 1162261467 z. -/
def route1702 : Chain :=
  ⟨⟨4247146450, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4247146450 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 3686968 (mod 8388608): B = 4247387218 (mod 9663676416), clock 30, endpoint 170279381 + 387420489 z. -/
def route1703 : Chain :=
  ⟨⟨4247387218, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4247387218 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 3687443 (mod 8388608): B = 4247934418 (mod 9663676416), clock 30, endpoint 510903956 + 1162261467 z. -/
def route1704 : Chain :=
  ⟨⟨4247934418, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4247934418 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 3687656 (mod 8388608): B = 4248179794 (mod 9663676416), clock 30, endpoint 510933467 + 1162261467 z. -/
def route1705 : Chain :=
  ⟨⟨4248179794, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4248179794 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 3687688 (mod 8388608): B = 4248216658 (mod 9663676416), clock 30, endpoint 1532813699 + 3486784401 z. -/
def route1706 : Chain :=
  ⟨⟨4248216658, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4248216658 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 3688146 (mod 8388608): B = 4248744274 (mod 9663676416), clock 30, endpoint 170333786 + 387420489 z. -/
def route1707 : Chain :=
  ⟨⟨4248744274, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4248744274 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 3688262 (mod 8388608): B = 4248877906 (mod 9663676416), clock 30, endpoint 56779715 + 129140163 z. -/
def route1708 : Chain :=
  ⟨⟨4248877906, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4248877906 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 3688515 (mod 8388608): B = 4249169362 (mod 9663676416), clock 30, endpoint 511052483 + 1162261467 z. -/
def route1709 : Chain :=
  ⟨⟨4249169362, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4249169362 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 3688659 (mod 8388608): B = 4249335250 (mod 9663676416), clock 30, endpoint 511072436 + 1162261467 z. -/
def route1710 : Chain :=
  ⟨⟨4249335250, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4249335250 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 3688792 (mod 8388608): B = 4249488466 (mod 9663676416), clock 30, endpoint 170363621 + 387420489 z. -/
def route1711 : Chain :=
  ⟨⟨4249488466, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4249488466 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 3689055 (mod 8388608): B = 4249791442 (mod 9663676416), clock 30, endpoint 1533381902 + 3486784401 z. -/
def route1712 : Chain :=
  ⟨⟨4249791442, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4249791442 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 3689225 (mod 8388608): B = 4249987282 (mod 9663676416), clock 30, endpoint 170383619 + 387420489 z. -/
def route1713 : Chain :=
  ⟨⟨4249987282, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4249987282 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 3689286 (mod 8388608): B = 4250057554 (mod 9663676416), clock 30, endpoint 1533477926 + 3486784401 z. -/
def route1714 : Chain :=
  ⟨⟨4250057554, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4250057554 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 3689395 (mod 8388608): B = 4250183122 (mod 9663676416), clock 30, endpoint 56797157 + 129140163 z. -/
def route1715 : Chain :=
  ⟨⟨4250183122, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4250183122 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 3689407 (mod 8388608): B = 4250196946 (mod 9663676416), clock 30, endpoint 170392025 + 387420489 z. -/
def route1716 : Chain :=
  ⟨⟨4250196946, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4250196946 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 3689471 (mod 8388608): B = 4250270674 (mod 9663676416), clock 30, endpoint 56798327 + 129140163 z. -/
def route1717 : Chain :=
  ⟨⟨4250270674, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4250270674 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 3689678 (mod 8388608): B = 4250509138 (mod 9663676416), clock 30, endpoint 4600922573 + 10460353203 z. -/
def route1718 : Chain :=
  ⟨⟨4250509138, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4250509138 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 3689887 (mod 8388608): B = 4250749906 (mod 9663676416), clock 30, endpoint 1533727730 + 3486784401 z. -/
def route1719 : Chain :=
  ⟨⟨4250749906, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4250749906 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 3690453 (mod 8388608): B = 4251401938 (mod 9663676416), clock 30, endpoint 511320998 + 1162261467 z. -/
def route1720 : Chain :=
  ⟨⟨4251401938, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4251401938 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 3690511 (mod 8388608): B = 4251468754 (mod 9663676416), clock 30, endpoint 56814338 + 129140163 z. -/
def route1721 : Chain :=
  ⟨⟨4251468754, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4251468754 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 3690649 (mod 8388608): B = 4251627730 (mod 9663676416), clock 30, endpoint 56816462 + 129140163 z. -/
def route1722 : Chain :=
  ⟨⟨4251627730, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4251627730 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 3690711 (mod 8388608): B = 4251699154 (mod 9663676416), clock 30, endpoint 511356746 + 1162261467 z. -/
def route1723 : Chain :=
  ⟨⟨4251699154, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4251699154 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 3690730 (mod 8388608): B = 4251721042 (mod 9663676416), clock 30, endpoint 170453126 + 387420489 z. -/
def route1724 : Chain :=
  ⟨⟨4251721042, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4251721042 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 3690775 (mod 8388608): B = 4251772882 (mod 9663676416), clock 30, endpoint 170455205 + 387420489 z. -/
def route1725 : Chain :=
  ⟨⟨4251772882, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4251772882 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 3690839 (mod 8388608): B = 4251846610 (mod 9663676416), clock 30, endpoint 56819387 + 129140163 z. -/
def route1726 : Chain :=
  ⟨⟨4251846610, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4251846610 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 3691506 (mod 8388608): B = 4252614994 (mod 9663676416), clock 30, endpoint 1534400678 + 3486784401 z. -/
def route1727 : Chain :=
  ⟨⟨4252614994, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4252614994 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 3692062 (mod 8388608): B = 4253255506 (mod 9663676416), clock 30, endpoint 511543928 + 1162261467 z. -/
def route1728 : Chain :=
  ⟨⟨4253255506, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4253255506 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 3692245 (mod 8388608): B = 4253466322 (mod 9663676416), clock 30, endpoint 56841032 + 129140163 z. -/
def route1729 : Chain :=
  ⟨⟨4253466322, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4253466322 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 3692566 (mod 8388608): B = 4253836114 (mod 9663676416), clock 30, endpoint 511613759 + 1162261467 z. -/
def route1730 : Chain :=
  ⟨⟨4253836114, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4253836114 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 3692866 (mod 8388608): B = 4254181714 (mod 9663676416), clock 30, endpoint 170551775 + 387420489 z. -/
def route1731 : Chain :=
  ⟨⟨4254181714, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4254181714 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 3692984 (mod 8388608): B = 4254317650 (mod 9663676416), clock 30, endpoint 511671674 + 1162261467 z. -/
def route1732 : Chain :=
  ⟨⟨4254317650, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4254317650 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 3693271 (mod 8388608): B = 4254648274 (mod 9663676416), clock 30, endpoint 56856827 + 129140163 z. -/
def route1733 : Chain :=
  ⟨⟨4254648274, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4254648274 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 3693592 (mod 8388608): B = 4255018066 (mod 9663676416), clock 30, endpoint 1535267738 + 3486784401 z. -/
def route1734 : Chain :=
  ⟨⟨4255018066, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4255018066 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 3693810 (mod 8388608): B = 4255269202 (mod 9663676416), clock 30, endpoint 56865125 + 129140163 z. -/
def route1735 : Chain :=
  ⟨⟨4255269202, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4255269202 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 3693816 (mod 8388608): B = 4255276114 (mod 9663676416), clock 30, endpoint 170595650 + 387420489 z. -/
def route1736 : Chain :=
  ⟨⟨4255276114, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4255276114 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 3694641 (mod 8388608): B = 4256226514 (mod 9663676416), clock 30, endpoint 511901255 + 1162261467 z. -/
def route1737 : Chain :=
  ⟨⟨4256226514, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4256226514 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 3694751 (mod 8388608): B = 4256353234 (mod 9663676416), clock 30, endpoint 170638832 + 387420489 z. -/
def route1738 : Chain :=
  ⟨⟨4256353234, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4256353234 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 3694762 (mod 8388608): B = 4256365906 (mod 9663676416), clock 30, endpoint 4607262170 + 10460353203 z. -/
def route1739 : Chain :=
  ⟨⟨4256365906, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4256365906 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 3694971 (mod 8388608): B = 4256606674 (mod 9663676416), clock 30, endpoint 56882999 + 129140163 z. -/
def route1740 : Chain :=
  ⟨⟨4256606674, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4256606674 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 3695335 (mod 8388608): B = 4257026002 (mod 9663676416), clock 30, endpoint 170665805 + 387420489 z. -/
def route1741 : Chain :=
  ⟨⟨4257026002, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4257026002 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 3695544 (mod 8388608): B = 4257266770 (mod 9663676416), clock 30, endpoint 56891819 + 129140163 z. -/
def route1742 : Chain :=
  ⟨⟨4257266770, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4257266770 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 3695847 (mod 8388608): B = 4257615826 (mod 9663676416), clock 30, endpoint 512068349 + 1162261467 z. -/
def route1743 : Chain :=
  ⟨⟨4257615826, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4257615826 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 3696047 (mod 8388608): B = 4257846226 (mod 9663676416), clock 30, endpoint 512096060 + 1162261467 z. -/
def route1744 : Chain :=
  ⟨⟨4257846226, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4257846226 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 3696710 (mod 8388608): B = 4258610002 (mod 9663676416), clock 30, endpoint 170729309 + 387420489 z. -/
def route1745 : Chain :=
  ⟨⟨4258610002, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4258610002 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 3696842 (mod 8388608): B = 4258762066 (mod 9663676416), clock 30, endpoint 512206208 + 1162261467 z. -/
def route1746 : Chain :=
  ⟨⟨4258762066, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4258762066 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 3696902 (mod 8388608): B = 4258831186 (mod 9663676416), clock 30, endpoint 56912726 + 129140163 z. -/
def route1747 : Chain :=
  ⟨⟨4258831186, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4258831186 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 3697716 (mod 8388608): B = 4259768914 (mod 9663676416), clock 30, endpoint 512327303 + 1162261467 z. -/
def route1748 : Chain :=
  ⟨⟨4259768914, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4259768914 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 3697974 (mod 8388608): B = 4260066130 (mod 9663676416), clock 30, endpoint 1537089149 + 3486784401 z. -/
def route1749 : Chain :=
  ⟨⟨4260066130, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4260066130 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 3698126 (mod 8388608): B = 4260241234 (mod 9663676416), clock 30, endpoint 1537152329 + 3486784401 z. -/
def route1750 : Chain :=
  ⟨⟨4260241234, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4260241234 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 3698178 (mod 8388608): B = 4260301138 (mod 9663676416), clock 30, endpoint 170797106 + 387420489 z. -/
def route1751 : Chain :=
  ⟨⟨4260301138, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4260301138 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 3698734 (mod 8388608): B = 4260941650 (mod 9663676416), clock 30, endpoint 1537405049 + 3486784401 z. -/
def route1752 : Chain :=
  ⟨⟨4260941650, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4260941650 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 3698786 (mod 8388608): B = 4261001554 (mod 9663676416), clock 30, endpoint 512475554 + 1162261467 z. -/
def route1753 : Chain :=
  ⟨⟨4261001554, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4261001554 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 3700059 (mod 8388608): B = 4262468050 (mod 9663676416), clock 30, endpoint 512651936 + 1162261467 z. -/
def route1754 : Chain :=
  ⟨⟨4262468050, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4262468050 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 3700187 (mod 8388608): B = 4262615506 (mod 9663676416), clock 30, endpoint 56963297 + 129140163 z. -/
def route1755 : Chain :=
  ⟨⟨4262615506, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4262615506 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 3700263 (mod 8388608): B = 4262703058 (mod 9663676416), clock 30, endpoint 512680196 + 1162261467 z. -/
def route1756 : Chain :=
  ⟨⟨4262703058, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4262703058 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 3700293 (mod 8388608): B = 4262737618 (mod 9663676416), clock 30, endpoint 18988310 + 43046721 z. -/
def route1757 : Chain :=
  ⟨⟨4262737618, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4262737618 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 3700351 (mod 8388608): B = 4262804434 (mod 9663676416), clock 30, endpoint 170897465 + 387420489 z. -/
def route1758 : Chain :=
  ⟨⟨4262804434, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4262804434 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 3700735 (mod 8388608): B = 4263246802 (mod 9663676416), clock 30, endpoint 18990578 + 43046721 z. -/
def route1759 : Chain :=
  ⟨⟨4263246802, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4263246802 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 3700902 (mod 8388608): B = 4263439186 (mod 9663676416), clock 30, endpoint 56974304 + 129140163 z. -/
def route1760 : Chain :=
  ⟨⟨4263439186, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4263439186 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 3700995 (mod 8388608): B = 4263546322 (mod 9663676416), clock 30, endpoint 512781617 + 1162261467 z. -/
def route1761 : Chain :=
  ⟨⟨4263546322, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4263546322 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 3701208 (mod 8388608): B = 4263791698 (mod 9663676416), clock 30, endpoint 512811128 + 1162261467 z. -/
def route1762 : Chain :=
  ⟨⟨4263791698, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4263791698 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 3701295 (mod 8388608): B = 4263891922 (mod 9663676416), clock 30, endpoint 170941061 + 387420489 z. -/
def route1763 : Chain :=
  ⟨⟨4263891922, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4263891922 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 3701495 (mod 8388608): B = 4264122322 (mod 9663676416), clock 30, endpoint 6331493 + 14348907 z. -/
def route1764 : Chain :=
  ⟨⟨4264122322, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4264122322 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 3701816 (mod 8388608): B = 4264492114 (mod 9663676416), clock 30, endpoint 512895368 + 1162261467 z. -/
def route1765 : Chain :=
  ⟨⟨4264492114, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4264492114 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 3702082 (mod 8388608): B = 4264798546 (mod 9663676416), clock 30, endpoint 512932223 + 1162261467 z. -/
def route1766 : Chain :=
  ⟨⟨4264798546, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4264798546 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 3702200 (mod 8388608): B = 4264934482 (mod 9663676416), clock 30, endpoint 1538845715 + 3486784401 z. -/
def route1767 : Chain :=
  ⟨⟨4264934482, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4264934482 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 3702351 (mod 8388608): B = 4265108434 (mod 9663676416), clock 30, endpoint 170989832 + 387420489 z. -/
def route1768 : Chain :=
  ⟨⟨4265108434, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4265108434 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 3702395 (mod 8388608): B = 4265159122 (mod 9663676416), clock 30, endpoint 56997290 + 129140163 z. -/
def route1769 : Chain :=
  ⟨⟨4265159122, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4265159122 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 3702726 (mod 8388608): B = 4265540434 (mod 9663676416), clock 30, endpoint 57002384 + 129140163 z. -/
def route1770 : Chain :=
  ⟨⟨4265540434, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4265540434 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 3702761 (mod 8388608): B = 4265580754 (mod 9663676416), clock 30, endpoint 513026300 + 1162261467 z. -/
def route1771 : Chain :=
  ⟨⟨4265580754, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4265580754 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 3702990 (mod 8388608): B = 4265844562 (mod 9663676416), clock 30, endpoint 171019343 + 387420489 z. -/
def route1772 : Chain :=
  ⟨⟨4265844562, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4265844562 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 3703250 (mod 8388608): B = 4266144082 (mod 9663676416), clock 30, endpoint 513094052 + 1162261467 z. -/
def route1773 : Chain :=
  ⟨⟨4266144082, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4266144082 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 3703379 (mod 8388608): B = 4266292690 (mod 9663676416), clock 30, endpoint 57012437 + 129140163 z. -/
def route1774 : Chain :=
  ⟨⟨4266292690, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4266292690 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 3703924 (mod 8388608): B = 4266920530 (mod 9663676416), clock 30, endpoint 513187436 + 1162261467 z. -/
def route1775 : Chain :=
  ⟨⟨4266920530, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4266920530 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 3704195 (mod 8388608): B = 4267232722 (mod 9663676416), clock 30, endpoint 513224984 + 1162261467 z. -/
def route1776 : Chain :=
  ⟨⟨4267232722, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4267232722 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 3704263 (mod 8388608): B = 4267311058 (mod 9663676416), clock 30, endpoint 513234407 + 1162261467 z. -/
def route1777 : Chain :=
  ⟨⟨4267311058, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4267311058 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 3704543 (mod 8388608): B = 4267633618 (mod 9663676416), clock 30, endpoint 57030356 + 129140163 z. -/
def route1778 : Chain :=
  ⟨⟨4267633618, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4267633618 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 3704975 (mod 8388608): B = 4268131282 (mod 9663676416), clock 30, endpoint 57037007 + 129140163 z. -/
def route1779 : Chain :=
  ⟨⟨4268131282, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4268131282 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 3705075 (mod 8388608): B = 4268246482 (mod 9663676416), clock 30, endpoint 57038546 + 129140163 z. -/
def route1780 : Chain :=
  ⟨⟨4268246482, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4268246482 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 3706099 (mod 8388608): B = 4269426130 (mod 9663676416), clock 30, endpoint 1540466363 + 3486784401 z. -/
def route1781 : Chain :=
  ⟨⟨4269426130, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4269426130 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 3706343 (mod 8388608): B = 4269707218 (mod 9663676416), clock 30, endpoint 57058067 + 129140163 z. -/
def route1782 : Chain :=
  ⟨⟨4269707218, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4269707218 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 3706543 (mod 8388608): B = 4269937618 (mod 9663676416), clock 30, endpoint 513550307 + 1162261467 z. -/
def route1783 : Chain :=
  ⟨⟨4269937618, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4269937618 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 3706671 (mod 8388608): B = 4270085074 (mod 9663676416), clock 30, endpoint 57063116 + 129140163 z. -/
def route1784 : Chain :=
  ⟨⟨4270085074, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4270085074 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 3706935 (mod 8388608): B = 4270389202 (mod 9663676416), clock 30, endpoint 1540813853 + 3486784401 z. -/
def route1785 : Chain :=
  ⟨⟨4270389202, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4270389202 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 3707279 (mod 8388608): B = 4270785490 (mod 9663676416), clock 30, endpoint 57072476 + 129140163 z. -/
def route1786 : Chain :=
  ⟨⟨4270785490, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4270785490 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 3707286 (mod 8388608): B = 4270793554 (mod 9663676416), clock 30, endpoint 513653249 + 1162261467 z. -/
def route1787 : Chain :=
  ⟨⟨4270793554, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4270793554 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 3707338 (mod 8388608): B = 4270853458 (mod 9663676416), clock 30, endpoint 1540981361 + 3486784401 z. -/
def route1788 : Chain :=
  ⟨⟨4270853458, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4270853458 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 3707405 (mod 8388608): B = 4270930642 (mod 9663676416), clock 30, endpoint 171223247 + 387420489 z. -/
def route1789 : Chain :=
  ⟨⟨4270930642, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4270930642 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 3707528 (mod 8388608): B = 4271072338 (mod 9663676416), clock 30, endpoint 1541060336 + 3486784401 z. -/
def route1790 : Chain :=
  ⟨⟨4271072338, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4271072338 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 3707621 (mod 8388608): B = 4271179474 (mod 9663676416), clock 30, endpoint 57077741 + 129140163 z. -/
def route1791 : Chain :=
  ⟨⟨4271179474, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4271179474 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 3707633 (mod 8388608): B = 4271193298 (mod 9663676416), clock 30, endpoint 171233777 + 387420489 z. -/
def route1792 : Chain :=
  ⟨⟨4271193298, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4271193298 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 3707702 (mod 8388608): B = 4271272786 (mod 9663676416), clock 30, endpoint 171236963 + 387420489 z. -/
def route1793 : Chain :=
  ⟨⟨4271272786, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4271272786 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 3707816 (mod 8388608): B = 4271404114 (mod 9663676416), clock 30, endpoint 171242228 + 387420489 z. -/
def route1794 : Chain :=
  ⟨⟨4271404114, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4271404114 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 3707840 (mod 8388608): B = 4271431762 (mod 9663676416), clock 30, endpoint 513730007 + 1162261467 z. -/
def route1795 : Chain :=
  ⟨⟨4271431762, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4271431762 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23H
