import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 Q: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23Q
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 7460457 (mod 8388608): B = 8594446546 (mod 9663676416), clock 30, endpoint 38283851 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨8594446546, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8594446546 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 7460850 (mod 8388608): B = 8594899282 (mod 9663676416), clock 30, endpoint 344572805 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨8594899282, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8594899282 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 7461445 (mod 8388608): B = 8595584722 (mod 9663676416), clock 30, endpoint 12762974 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨8595584722, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8595584722 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 7461496 (mod 8388608): B = 8595643474 (mod 9663676416), clock 30, endpoint 344602640 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨8595643474, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8595643474 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 7461683 (mod 8388608): B = 8595858898 (mod 9663676416), clock 30, endpoint 3101501483 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨8595858898, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8595858898 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 7461855 (mod 8388608): B = 8596057042 (mod 9663676416), clock 30, endpoint 1033857659 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨8596057042, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8596057042 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 7461983 (mod 8388608): B = 8596204498 (mod 9663676416), clock 30, endpoint 3101626181 + 3486784401 z. -/
def route6 : Chain :=
  ⟨⟨8596204498, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8596204498 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 7462408 (mod 8388608): B = 8596694098 (mod 9663676416), clock 30, endpoint 344644760 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨8596694098, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8596694098 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 7462447 (mod 8388608): B = 8596739026 (mod 9663676416), clock 30, endpoint 1033939682 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨8596739026, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8596739026 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 7463077 (mod 8388608): B = 8597464786 (mod 9663676416), clock 30, endpoint 344675657 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨8597464786, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8597464786 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 7463125 (mod 8388608): B = 8597520082 (mod 9663676416), clock 30, endpoint 114892625 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨8597520082, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8597520082 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 7463351 (mod 8388608): B = 8597780434 (mod 9663676416), clock 30, endpoint 3102194801 + 3486784401 z. -/
def route11 : Chain :=
  ⟨⟨8597780434, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8597780434 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 7463479 (mod 8388608): B = 8597927890 (mod 9663676416), clock 30, endpoint 344694224 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨8597927890, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8597927890 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 7463845 (mod 8388608): B = 8598349522 (mod 9663676416), clock 30, endpoint 3102400136 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨8598349522, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8598349522 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 7463890 (mod 8388608): B = 8598401362 (mod 9663676416), clock 30, endpoint 344713205 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨8598401362, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8598401362 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 7463914 (mod 8388608): B = 8598429010 (mod 9663676416), clock 30, endpoint 1034142938 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨8598429010, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8598429010 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 7464574 (mod 8388608): B = 8599189330 (mod 9663676416), clock 30, endpoint 344744795 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨8599189330, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8599189330 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 7464814 (mod 8388608): B = 8599465810 (mod 9663676416), clock 30, endpoint 1034267636 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨8599465810, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8599465810 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 7465443 (mod 8388608): B = 8600190418 (mod 9663676416), clock 30, endpoint 114928310 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨8600190418, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8600190418 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7465570 (mod 8388608): B = 8600336722 (mod 9663676416), clock 30, endpoint 344790794 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨8600336722, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8600336722 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7465942 (mod 8388608): B = 8600765266 (mod 9663676416), clock 30, endpoint 344807975 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨8600765266, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8600765266 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7466634 (mod 8388608): B = 8601562450 (mod 9663676416), clock 30, endpoint 344839934 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨8601562450, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8601562450 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 7466671 (mod 8388608): B = 8601605074 (mod 9663676416), clock 30, endpoint 344841644 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨8601605074, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8601605074 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 7466887 (mod 8388608): B = 8601853906 (mod 9663676416), clock 30, endpoint 114950540 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨8601853906, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8601853906 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7467031 (mod 8388608): B = 8602019794 (mod 9663676416), clock 30, endpoint 1034574806 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨8602019794, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8602019794 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7467166 (mod 8388608): B = 8602175314 (mod 9663676416), clock 30, endpoint 344864504 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨8602175314, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8602175314 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7467455 (mod 8388608): B = 8602508242 (mod 9663676416), clock 30, endpoint 344877851 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨8602508242, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8602508242 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7468878 (mod 8388608): B = 8604147538 (mod 9663676416), clock 30, endpoint 1034830712 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨8604147538, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8604147538 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7469106 (mod 8388608): B = 8604410194 (mod 9663676416), clock 30, endpoint 1034862302 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨8604410194, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8604410194 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7469364 (mod 8388608): B = 8604707410 (mod 9663676416), clock 30, endpoint 114988673 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨8604707410, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8604707410 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7469658 (mod 8388608): B = 8605046098 (mod 9663676416), clock 30, endpoint 3104816348 + 3486784401 z. -/
def route30 : Chain :=
  ⟨⟨8605046098, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8605046098 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7470312 (mod 8388608): B = 8605799506 (mod 9663676416), clock 30, endpoint 345009800 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨8605799506, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8605799506 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7470744 (mod 8388608): B = 8606297170 (mod 9663676416), clock 30, endpoint 3105267752 + 3486784401 z. -/
def route32 : Chain :=
  ⟨⟨8606297170, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8606297170 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7470822 (mod 8388608): B = 8606387026 (mod 9663676416), clock 30, endpoint 345033353 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨8606387026, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8606387026 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7471429 (mod 8388608): B = 8607086290 (mod 9663676416), clock 30, endpoint 38340155 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨8607086290, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8607086290 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7471587 (mod 8388608): B = 8607268306 (mod 9663676416), clock 30, endpoint 345068687 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨8607268306, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8607268306 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7472392 (mod 8388608): B = 8608195666 (mod 9663676416), clock 30, endpoint 1035317585 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨8608195666, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8608195666 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7472516 (mod 8388608): B = 8608338514 (mod 9663676416), clock 30, endpoint 1035334766 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨8608338514, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8608338514 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7472763 (mod 8388608): B = 8608623058 (mod 9663676416), clock 30, endpoint 1035368993 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨8608623058, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8608623058 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 7472777 (mod 8388608): B = 8608639186 (mod 9663676416), clock 30, endpoint 115041215 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨8608639186, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8608639186 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7472939 (mod 8388608): B = 8608825810 (mod 9663676416), clock 30, endpoint 1035393374 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨8608825810, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8608825810 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7473003 (mod 8388608): B = 8608899538 (mod 9663676416), clock 30, endpoint 345134081 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨8608899538, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8608899538 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 7473407 (mod 8388608): B = 8609364946 (mod 9663676416), clock 30, endpoint 1035458216 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨8609364946, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8609364946 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7473471 (mod 8388608): B = 8609438674 (mod 9663676416), clock 30, endpoint 1035467084 + 1162261467 z. -/
def route43 : Chain :=
  ⟨⟨8609438674, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8609438674 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7473606 (mod 8388608): B = 8609594194 (mod 9663676416), clock 30, endpoint 115053977 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨8609594194, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8609594194 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7473687 (mod 8388608): B = 8609687506 (mod 9663676416), clock 30, endpoint 345165671 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨8609687506, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8609687506 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7473718 (mod 8388608): B = 8609723218 (mod 9663676416), clock 30, endpoint 3106503920 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨8609723218, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8609723218 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7473923 (mod 8388608): B = 8609959378 (mod 9663676416), clock 30, endpoint 345176570 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨8609959378, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8609959378 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7474227 (mod 8388608): B = 8610309586 (mod 9663676416), clock 30, endpoint 345190610 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨8610309586, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8610309586 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7474434 (mod 8388608): B = 8610548050 (mod 9663676416), clock 30, endpoint 1035600509 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨8610548050, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8610548050 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7474455 (mod 8388608): B = 8610572242 (mod 9663676416), clock 30, endpoint 345201140 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨8610572242, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8610572242 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7474520 (mod 8388608): B = 8610647122 (mod 9663676416), clock 30, endpoint 1035612425 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨8610647122, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8610647122 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7474523 (mod 8388608): B = 8610650578 (mod 9663676416), clock 30, endpoint 3106838531 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨8610650578, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8610650578 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 7474562 (mod 8388608): B = 8610695506 (mod 9663676416), clock 30, endpoint 3106854731 + 3486784401 z. -/
def route53 : Chain :=
  ⟨⟨8610695506, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8610695506 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 7474611 (mod 8388608): B = 8610751954 (mod 9663676416), clock 30, endpoint 1035625034 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨8610751954, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8610751954 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 7474943 (mod 8388608): B = 8611134418 (mod 9663676416), clock 30, endpoint 115074560 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨8611134418, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8611134418 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7474986 (mod 8388608): B = 8611183954 (mod 9663676416), clock 30, endpoint 3107030969 + 3486784401 z. -/
def route56 : Chain :=
  ⟨⟨8611183954, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8611183954 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7475314 (mod 8388608): B = 8611561810 (mod 9663676416), clock 30, endpoint 345240812 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨8611561810, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8611561810 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 7475352 (mod 8388608): B = 8611605586 (mod 9663676416), clock 30, endpoint 345242567 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨8611605586, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8611605586 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 7475367 (mod 8388608): B = 8611622866 (mod 9663676416), clock 30, endpoint 345243260 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨8611622866, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8611622866 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 7475954 (mod 8388608): B = 8612299090 (mod 9663676416), clock 30, endpoint 1035811109 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨8612299090, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8612299090 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 7476335 (mod 8388608): B = 8612738002 (mod 9663676416), clock 30, endpoint 115095989 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨8612738002, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8612738002 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 7476682 (mod 8388608): B = 8613137746 (mod 9663676416), clock 30, endpoint 345303992 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨8613137746, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8613137746 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 7476903 (mod 8388608): B = 8613392338 (mod 9663676416), clock 30, endpoint 27970450058 + 31381059609 z. -/
def route63 : Chain :=
  ⟨⟨8613392338, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8613392338 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 7476905 (mod 8388608): B = 8613394642 (mod 9663676416), clock 30, endpoint 115104764 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨8613394642, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8613394642 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 7477247 (mod 8388608): B = 8613788626 (mod 9663676416), clock 30, endpoint 115110029 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨8613788626, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8613788626 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 7477769 (mod 8388608): B = 8614389970 (mod 9663676416), clock 30, endpoint 345354194 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨8614389970, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8614389970 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 7477843 (mod 8388608): B = 8614475218 (mod 9663676416), clock 30, endpoint 345357614 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨8614475218, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8614475218 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 7478021 (mod 8388608): B = 8614680274 (mod 9663676416), clock 30, endpoint 115121945 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨8614680274, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8614680274 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7478615 (mod 8388608): B = 8615364562 (mod 9663676416), clock 30, endpoint 115131089 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨8615364562, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8615364562 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7478957 (mod 8388608): B = 8615758546 (mod 9663676416), clock 30, endpoint 115136354 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨8615758546, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8615758546 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7479061 (mod 8388608): B = 8615878354 (mod 9663676416), clock 30, endpoint 115137956 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨8615878354, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8615878354 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7479071 (mod 8388608): B = 8615889874 (mod 9663676416), clock 30, endpoint 115138109 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨8615889874, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8615889874 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 7479437 (mod 8388608): B = 8616311506 (mod 9663676416), clock 30, endpoint 1036293689 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨8616311506, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8616311506 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 7479582 (mod 8388608): B = 8616478546 (mod 9663676416), clock 30, endpoint 9326823995 + 10460353203 z. -/
def route74 : Chain :=
  ⟨⟨8616478546, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8616478546 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 7479641 (mod 8388608): B = 8616546514 (mod 9663676416), clock 30, endpoint 115146884 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨8616546514, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8616546514 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 7479700 (mod 8388608): B = 8616614482 (mod 9663676416), clock 30, endpoint 3108990377 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨8616614482, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8616614482 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 7479767 (mod 8388608): B = 8616691666 (mod 9663676416), clock 30, endpoint 345446471 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨8616691666, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8616691666 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 7480102 (mod 8388608): B = 8617077586 (mod 9663676416), clock 30, endpoint 345461942 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨8617077586, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8617077586 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 7480116 (mod 8388608): B = 8617093714 (mod 9663676416), clock 30, endpoint 345462590 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨8617093714, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8617093714 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 7480325 (mod 8388608): B = 8617334482 (mod 9663676416), clock 30, endpoint 115157414 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨8617334482, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8617334482 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 7480370 (mod 8388608): B = 8617386322 (mod 9663676416), clock 30, endpoint 1036422956 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨8617386322, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8617386322 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 7480976 (mod 8388608): B = 8618084434 (mod 9663676416), clock 30, endpoint 345502307 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨8618084434, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8618084434 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 7480978 (mod 8388608): B = 8618086738 (mod 9663676416), clock 30, endpoint 1036507196 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨8618086738, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8618086738 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 7481220 (mod 8388608): B = 8618365522 (mod 9663676416), clock 30, endpoint 3109622177 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨8618365522, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8618365522 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 7481400 (mod 8388608): B = 8618572882 (mod 9663676416), clock 30, endpoint 3109696994 + 3486784401 z. -/
def route85 : Chain :=
  ⟨⟨8618572882, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8618572882 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 7481807 (mod 8388608): B = 8619041746 (mod 9663676416), clock 30, endpoint 115180229 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨8619041746, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8619041746 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 7481858 (mod 8388608): B = 8619100498 (mod 9663676416), clock 30, endpoint 345543041 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨8619100498, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8619100498 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 7482103 (mod 8388608): B = 8619382738 (mod 9663676416), clock 30, endpoint 38394929 + 43046721 z. -/
def route88 : Chain :=
  ⟨⟨8619382738, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8619382738 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 7482460 (mod 8388608): B = 8619794002 (mod 9663676416), clock 30, endpoint 115190282 + 129140163 z. -/
def route89 : Chain :=
  ⟨⟨8619794002, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8619794002 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 7482831 (mod 8388608): B = 8620221394 (mod 9663676416), clock 30, endpoint 3110291804 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨8620221394, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8620221394 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 7482835 (mod 8388608): B = 8620226002 (mod 9663676416), clock 30, endpoint 1036764488 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨8620226002, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8620226002 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 7482868 (mod 8388608): B = 8620264018 (mod 9663676416), clock 30, endpoint 1036769060 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨8620264018, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8620264018 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 7482926 (mod 8388608): B = 8620330834 (mod 9663676416), clock 30, endpoint 1036777097 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨8620330834, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8620330834 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 7483129 (mod 8388608): B = 8620564690 (mod 9663676416), clock 30, endpoint 38400194 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨8620564690, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8620564690 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 7483230 (mod 8388608): B = 8620681042 (mod 9663676416), clock 30, endpoint 1036819217 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨8620681042, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8620681042 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 7483374 (mod 8388608): B = 8620846930 (mod 9663676416), clock 30, endpoint 1036839167 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨8620846930, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8620846930 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 7483519 (mod 8388608): B = 8621013970 (mod 9663676416), clock 30, endpoint 1036859258 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨8621013970, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8621013970 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 7484009 (mod 8388608): B = 8621578450 (mod 9663676416), clock 30, endpoint 345642383 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨8621578450, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8621578450 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 7484275 (mod 8388608): B = 8621884882 (mod 9663676416), clock 30, endpoint 345654668 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨8621884882, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8621884882 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 7484404 (mod 8388608): B = 8622033490 (mod 9663676416), clock 30, endpoint 38406737 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨8622033490, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8622033490 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 7484824 (mod 8388608): B = 8622517330 (mod 9663676416), clock 30, endpoint 1037040068 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨8622517330, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8622517330 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 7485182 (mod 8388608): B = 8622929746 (mod 9663676416), clock 30, endpoint 115232186 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨8622929746, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8622929746 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 7485432 (mod 8388608): B = 8623217746 (mod 9663676416), clock 30, endpoint 1037124308 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨8623217746, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8623217746 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 7485682 (mod 8388608): B = 8623505746 (mod 9663676416), clock 30, endpoint 1037158946 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨8623505746, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8623505746 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 7485752 (mod 8388608): B = 8623586386 (mod 9663676416), clock 30, endpoint 115240961 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨8623586386, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8623586386 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 7486486 (mod 8388608): B = 8624431954 (mod 9663676416), clock 30, endpoint 1037270342 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨8624431954, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8624431954 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 7486702 (mod 8388608): B = 8624680786 (mod 9663676416), clock 30, endpoint 115255586 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨8624680786, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8624680786 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 7486728 (mod 8388608): B = 8624710738 (mod 9663676416), clock 30, endpoint 3111911615 + 3486784401 z. -/
def route108 : Chain :=
  ⟨⟨8624710738, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8624710738 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 7486766 (mod 8388608): B = 8624754514 (mod 9663676416), clock 30, endpoint 3111927410 + 3486784401 z. -/
def route109 : Chain :=
  ⟨⟨8624754514, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8624754514 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 7486991 (mod 8388608): B = 8625013714 (mod 9663676416), clock 30, endpoint 38420012 + 43046721 z. -/
def route110 : Chain :=
  ⟨⟨8625013714, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8625013714 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 7487219 (mod 8388608): B = 8625276370 (mod 9663676416), clock 30, endpoint 38421182 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨8625276370, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8625276370 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 7487809 (mod 8388608): B = 8625956050 (mod 9663676416), clock 30, endpoint 345817883 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨8625956050, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8625956050 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 7488265 (mod 8388608): B = 8626481362 (mod 9663676416), clock 30, endpoint 345838943 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨8626481362, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8626481362 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 7488577 (mod 8388608): B = 8626840786 (mod 9663676416), clock 30, endpoint 345853352 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨8626840786, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8626840786 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 7488809 (mod 8388608): B = 8627108050 (mod 9663676416), clock 30, endpoint 1037592200 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨8627108050, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8627108050 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 7489075 (mod 8388608): B = 8627414482 (mod 9663676416), clock 30, endpoint 1037629055 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨8627414482, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8627414482 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 7489747 (mod 8388608): B = 8628188626 (mod 9663676416), clock 30, endpoint 345907388 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨8628188626, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8628188626 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 7489934 (mod 8388608): B = 8628404050 (mod 9663676416), clock 30, endpoint 1037748071 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨8628404050, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8628404050 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 7489983 (mod 8388608): B = 8628460498 (mod 9663676416), clock 30, endpoint 345918287 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨8628460498, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8628460498 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 7490069 (mod 8388608): B = 8628559570 (mod 9663676416), clock 30, endpoint 38435807 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨8628559570, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8628559570 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 7490135 (mod 8388608): B = 8628635602 (mod 9663676416), clock 30, endpoint 345925307 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨8628635602, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8628635602 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 7490808 (mod 8388608): B = 8629410898 (mod 9663676416), clock 30, endpoint 1037869166 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨8629410898, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8629410898 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 7490899 (mod 8388608): B = 8629515730 (mod 9663676416), clock 30, endpoint 1037881775 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨8629515730, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8629515730 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 7491323 (mod 8388608): B = 8630004178 (mod 9663676416), clock 30, endpoint 38442242 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨8630004178, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8630004178 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 7491336 (mod 8388608): B = 8630019154 (mod 9663676416), clock 30, endpoint 345980774 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨8630019154, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8630019154 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 7491412 (mod 8388608): B = 8630106706 (mod 9663676416), clock 30, endpoint 345984284 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨8630106706, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8630106706 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 7491563 (mod 8388608): B = 8630280658 (mod 9663676416), clock 30, endpoint 1037973773 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨8630280658, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8630280658 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 7491799 (mod 8388608): B = 8630552530 (mod 9663676416), clock 30, endpoint 346002158 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨8630552530, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8630552530 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 7491905 (mod 8388608): B = 8630674642 (mod 9663676416), clock 30, endpoint 1038021158 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨8630674642, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8630674642 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 7492585 (mod 8388608): B = 8631458002 (mod 9663676416), clock 30, endpoint 115346153 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨8631458002, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8631458002 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 7492590 (mod 8388608): B = 8631463762 (mod 9663676416), clock 30, endpoint 346038689 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨8631463762, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8631463762 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 7492818 (mod 8388608): B = 8631726418 (mod 9663676416), clock 30, endpoint 346049219 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨8631726418, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8631726418 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 7493421 (mod 8388608): B = 8632421074 (mod 9663676416), clock 30, endpoint 115359023 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨8632421074, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8632421074 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 7493747 (mod 8388608): B = 8632796626 (mod 9663676416), clock 30, endpoint 1038276371 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨8632796626, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8632796626 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 7494295 (mod 8388608): B = 8633427922 (mod 9663676416), clock 30, endpoint 115372478 + 129140163 z. -/
def route135 : Chain :=
  ⟨⟨8633427922, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8633427922 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 7494665 (mod 8388608): B = 8633854162 (mod 9663676416), clock 30, endpoint 346134521 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨8633854162, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8633854162 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 7494922 (mod 8388608): B = 8634150226 (mod 9663676416), clock 30, endpoint 346146392 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨8634150226, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8634150226 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 7495025 (mod 8388608): B = 8634268882 (mod 9663676416), clock 30, endpoint 3115360322 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨8634268882, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8634268882 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 7495083 (mod 8388608): B = 8634335698 (mod 9663676416), clock 30, endpoint 346153826 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨8634335698, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8634335698 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 7495091 (mod 8388608): B = 8634344914 (mod 9663676416), clock 30, endpoint 3115387757 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨8634344914, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8634344914 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 7495440 (mod 8388608): B = 8634746962 (mod 9663676416), clock 30, endpoint 346170314 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨8634746962, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8634746962 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 7495473 (mod 8388608): B = 8634784978 (mod 9663676416), clock 30, endpoint 115390613 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨8634784978, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8634784978 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 7495592 (mod 8388608): B = 8634922066 (mod 9663676416), clock 30, endpoint 346177334 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨8634922066, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8634922066 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 7495699 (mod 8388608): B = 8635045330 (mod 9663676416), clock 30, endpoint 3115640477 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨8635045330, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8635045330 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 7495874 (mod 8388608): B = 8635246930 (mod 9663676416), clock 30, endpoint 3115713215 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨8635246930, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8635246930 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 7495927 (mod 8388608): B = 8635307986 (mod 9663676416), clock 30, endpoint 28041617225 + 31381059609 z. -/
def route146 : Chain :=
  ⟨⟨8635307986, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8635307986 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 7495934 (mod 8388608): B = 8635316050 (mod 9663676416), clock 30, endpoint 346193129 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨8635316050, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8635316050 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 7496261 (mod 8388608): B = 8635692754 (mod 9663676416), clock 30, endpoint 115402745 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨8635692754, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8635692754 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 7496283 (mod 8388608): B = 8635718098 (mod 9663676416), clock 30, endpoint 346209248 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨8635718098, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8635718098 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 7496453 (mod 8388608): B = 8635913938 (mod 9663676416), clock 30, endpoint 38468567 + 43046721 z. -/
def route150 : Chain :=
  ⟨⟨8635913938, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8635913938 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 7496504 (mod 8388608): B = 8635972690 (mod 9663676416), clock 30, endpoint 346219454 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨8635972690, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8635972690 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 7496694 (mod 8388608): B = 8636191570 (mod 9663676416), clock 30, endpoint 346228229 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨8636191570, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8636191570 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 7496706 (mod 8388608): B = 8636205394 (mod 9663676416), clock 30, endpoint 1038686348 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨8636205394, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8636205394 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 7496743 (mod 8388608): B = 8636248018 (mod 9663676416), clock 30, endpoint 3116074421 + 3486784401 z. -/
def route154 : Chain :=
  ⟨⟨8636248018, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8636248018 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 7496931 (mod 8388608): B = 8636464594 (mod 9663676416), clock 30, endpoint 115413059 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨8636464594, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8636464594 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 7497031 (mod 8388608): B = 8636579794 (mod 9663676416), clock 30, endpoint 115414598 + 129140163 z. -/
def route156 : Chain :=
  ⟨⟨8636579794, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8636579794 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 7497614 (mod 8388608): B = 8637251410 (mod 9663676416), clock 30, endpoint 346270718 + 387420489 z. -/
def route157 : Chain :=
  ⟨⟨8637251410, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8637251410 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 7498488 (mod 8388608): B = 8638258258 (mod 9663676416), clock 30, endpoint 346311083 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨8638258258, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8638258258 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 7499247 (mod 8388608): B = 8639132626 (mod 9663676416), clock 30, endpoint 346346138 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨8639132626, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8639132626 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 7499667 (mod 8388608): B = 8639616466 (mod 9663676416), clock 30, endpoint 115455179 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨8639616466, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8639616466 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 7499806 (mod 8388608): B = 8639776594 (mod 9663676416), clock 30, endpoint 3117347579 + 3486784401 z. -/
def route161 : Chain :=
  ⟨⟨8639776594, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8639776594 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 7499836 (mod 8388608): B = 8639811154 (mod 9663676416), clock 30, endpoint 115457780 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨8639811154, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8639811154 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 7501283 (mod 8388608): B = 8641478098 (mod 9663676416), clock 30, endpoint 38493353 + 43046721 z. -/
def route163 : Chain :=
  ⟨⟨8641478098, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8641478098 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 7501514 (mod 8388608): B = 8641744210 (mod 9663676416), clock 30, endpoint 1039352507 + 1162261467 z. -/
def route164 : Chain :=
  ⟨⟨8641744210, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8641744210 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 7501778 (mod 8388608): B = 8642048338 (mod 9663676416), clock 30, endpoint 3118167254 + 3486784401 z. -/
def route165 : Chain :=
  ⟨⟨8642048338, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8642048338 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 7502394 (mod 8388608): B = 8642757970 (mod 9663676416), clock 30, endpoint 1039474433 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨8642757970, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8642757970 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 7502481 (mod 8388608): B = 8642858194 (mod 9663676416), clock 30, endpoint 38499500 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨8642858194, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8642858194 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 7502494 (mod 8388608): B = 8642873170 (mod 9663676416), clock 30, endpoint 3118464866 + 3486784401 z. -/
def route168 : Chain :=
  ⟨⟨8642873170, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8642873170 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 7502522 (mod 8388608): B = 8642905426 (mod 9663676416), clock 30, endpoint 3118476503 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨8642905426, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8642905426 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 7503054 (mod 8388608): B = 8643518290 (mod 9663676416), clock 30, endpoint 3118697633 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨8643518290, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8643518290 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 7503154 (mod 8388608): B = 8643633490 (mod 9663676416), clock 30, endpoint 1039579733 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨8643633490, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8643633490 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 7503218 (mod 8388608): B = 8643707218 (mod 9663676416), clock 30, endpoint 115509845 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨8643707218, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8643707218 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 7503230 (mod 8388608): B = 8643721042 (mod 9663676416), clock 30, endpoint 346530089 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨8643721042, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8643721042 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 7503686 (mod 8388608): B = 8644246354 (mod 9663676416), clock 30, endpoint 346551149 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨8644246354, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8644246354 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 7504056 (mod 8388608): B = 8644672594 (mod 9663676416), clock 30, endpoint 1039704707 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨8644672594, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8644672594 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 7504180 (mod 8388608): B = 8644815442 (mod 9663676416), clock 30, endpoint 1039721888 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨8644815442, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8644815442 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 7504719 (mod 8388608): B = 8645436370 (mod 9663676416), clock 30, endpoint 346598858 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨8645436370, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8645436370 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 7504935 (mod 8388608): B = 8645685202 (mod 9663676416), clock 30, endpoint 1039826495 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨8645685202, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8645685202 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 7505055 (mod 8388608): B = 8645823442 (mod 9663676416), clock 30, endpoint 346614374 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨8645823442, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8645823442 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 7505103 (mod 8388608): B = 8645878738 (mod 9663676416), clock 30, endpoint 38512955 + 43046721 z. -/
def route180 : Chain :=
  ⟨⟨8645878738, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8645878738 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 7505169 (mod 8388608): B = 8645954770 (mod 9663676416), clock 30, endpoint 346619639 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨8645954770, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8645954770 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 7505351 (mod 8388608): B = 8646164434 (mod 9663676416), clock 30, endpoint 346628045 + 387420489 z. -/
def route182 : Chain :=
  ⟨⟨8646164434, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8646164434 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 7505435 (mod 8388608): B = 8646261202 (mod 9663676416), clock 30, endpoint 346631924 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨8646261202, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8646261202 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 7505614 (mod 8388608): B = 8646467410 (mod 9663676416), clock 30, endpoint 1039920572 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨8646467410, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8646467410 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 7505842 (mod 8388608): B = 8646730066 (mod 9663676416), clock 30, endpoint 1039952162 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨8646730066, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8646730066 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 7505918 (mod 8388608): B = 8646817618 (mod 9663676416), clock 30, endpoint 1039962692 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨8646817618, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8646817618 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 7506035 (mod 8388608): B = 8646952402 (mod 9663676416), clock 30, endpoint 346659635 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨8646952402, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8646952402 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 7506047 (mod 8388608): B = 8646966226 (mod 9663676416), clock 30, endpoint 1039980566 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨8646966226, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8646966226 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 7506112 (mod 8388608): B = 8647041106 (mod 9663676416), clock 30, endpoint 3119968712 + 3486784401 z. -/
def route189 : Chain :=
  ⟨⟨8647041106, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8647041106 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 7506182 (mod 8388608): B = 8647121746 (mod 9663676416), clock 30, endpoint 115555475 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨8647121746, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8647121746 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 7506184 (mod 8388608): B = 8647124050 (mod 9663676416), clock 30, endpoint 1039999547 + 1162261467 z. -/
def route191 : Chain :=
  ⟨⟨8647124050, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8647124050 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 7506296 (mod 8388608): B = 8647253074 (mod 9663676416), clock 30, endpoint 115557230 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨8647253074, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8647253074 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 7506389 (mod 8388608): B = 8647360210 (mod 9663676416), clock 30, endpoint 1040027951 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨8647360210, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8647360210 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 7506927 (mod 8388608): B = 8647979986 (mod 9663676416), clock 30, endpoint 38522315 + 43046721 z. -/
def route194 : Chain :=
  ⟨⟨8647979986, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8647979986 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 7506978 (mod 8388608): B = 8648038738 (mod 9663676416), clock 30, endpoint 346703186 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨8648038738, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8648038738 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 7507301 (mod 8388608): B = 8648410834 (mod 9663676416), clock 30, endpoint 1040154311 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨8648410834, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8648410834 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 7507411 (mod 8388608): B = 8648537554 (mod 9663676416), clock 30, endpoint 346723184 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨8648537554, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8648537554 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 7507586 (mod 8388608): B = 8648739154 (mod 9663676416), clock 30, endpoint 346731266 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨8648739154, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8648739154 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 7507631 (mod 8388608): B = 8648790994 (mod 9663676416), clock 30, endpoint 346733345 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨8648790994, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8648790994 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 7509349 (mod 8388608): B = 8650770130 (mod 9663676416), clock 30, endpoint 346812689 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨8650770130, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8650770130 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 7509422 (mod 8388608): B = 8650854226 (mod 9663676416), clock 30, endpoint 9364033613 + 10460353203 z. -/
def route201 : Chain :=
  ⟨⟨8650854226, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8650854226 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 7509443 (mod 8388608): B = 8650878418 (mod 9663676416), clock 30, endpoint 115605677 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨8650878418, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8650878418 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 7510279 (mod 8388608): B = 8651841490 (mod 9663676416), clock 30, endpoint 115618547 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨8651841490, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8651841490 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 7510963 (mod 8388608): B = 8652629458 (mod 9663676416), clock 30, endpoint 115629077 + 129140163 z. -/
def route204 : Chain :=
  ⟨⟨8652629458, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8652629458 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 7511495 (mod 8388608): B = 8653242322 (mod 9663676416), clock 30, endpoint 115637267 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨8653242322, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8653242322 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 7511583 (mod 8388608): B = 8653343698 (mod 9663676416), clock 30, endpoint 1040747591 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨8653343698, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8653343698 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 7512082 (mod 8388608): B = 8653918546 (mod 9663676416), clock 30, endpoint 1040816729 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨8653918546, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8653918546 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 7512371 (mod 8388608): B = 8654251474 (mod 9663676416), clock 30, endpoint 1040856770 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨8654251474, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8654251474 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 7512883 (mod 8388608): B = 8654841298 (mod 9663676416), clock 30, endpoint 3122783126 + 3486784401 z. -/
def route209 : Chain :=
  ⟨⟨8654841298, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8654841298 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 7513027 (mod 8388608): B = 8655007186 (mod 9663676416), clock 30, endpoint 346982555 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨8655007186, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8655007186 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 7513142 (mod 8388608): B = 8655139666 (mod 9663676416), clock 30, endpoint 346987865 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨8655139666, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8655139666 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 7513471 (mod 8388608): B = 8655518674 (mod 9663676416), clock 30, endpoint 115667687 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨8655518674, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8655518674 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 7513813 (mod 8388608): B = 8655912658 (mod 9663676416), clock 30, endpoint 115672952 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨8655912658, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8655912658 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 7514119 (mod 8388608): B = 8656265170 (mod 9663676416), clock 30, endpoint 1041098960 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨8656265170, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8656265170 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 7514271 (mod 8388608): B = 8656440274 (mod 9663676416), clock 30, endpoint 1041120020 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨8656440274, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8656440274 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 7514776 (mod 8388608): B = 8657022034 (mod 9663676416), clock 30, endpoint 347063330 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨8657022034, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8657022034 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 7514879 (mod 8388608): B = 8657140690 (mod 9663676416), clock 30, endpoint 1041204260 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨8657140690, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8657140690 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 7515037 (mod 8388608): B = 8657322706 (mod 9663676416), clock 30, endpoint 115691795 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨8657322706, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8657322706 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 7515266 (mod 8388608): B = 8657586514 (mod 9663676416), clock 30, endpoint 1041257879 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨8657586514, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8657586514 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 7515274 (mod 8388608): B = 8657595730 (mod 9663676416), clock 30, endpoint 1041258989 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨8657595730, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8657595730 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 7515718 (mod 8388608): B = 8658107218 (mod 9663676416), clock 30, endpoint 347106836 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨8658107218, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8658107218 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 7516015 (mod 8388608): B = 8658449362 (mod 9663676416), clock 30, endpoint 347120552 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨8658449362, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8658449362 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 7516030 (mod 8388608): B = 8658466642 (mod 9663676416), clock 30, endpoint 347121245 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨8658466642, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8658466642 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 7516845 (mod 8388608): B = 8659405522 (mod 9663676416), clock 30, endpoint 38573210 + 43046721 z. -/
def route224 : Chain :=
  ⟨⟨8659405522, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8659405522 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 7516906 (mod 8388608): B = 8659475794 (mod 9663676416), clock 30, endpoint 1041485105 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨8659475794, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8659475794 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 7517079 (mod 8388608): B = 8659675090 (mod 9663676416), clock 30, endpoint 347169692 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨8659675090, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8659675090 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 7517134 (mod 8388608): B = 8659738450 (mod 9663676416), clock 30, endpoint 1041516695 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨8659738450, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8659738450 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 7517248 (mod 8388608): B = 8659869778 (mod 9663676416), clock 30, endpoint 1041532490 + 1162261467 z. -/
def route228 : Chain :=
  ⟨⟨8659869778, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8659869778 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 7517499 (mod 8388608): B = 8660158930 (mod 9663676416), clock 30, endpoint 115729697 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨8660158930, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8660158930 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 7517529 (mod 8388608): B = 8660193490 (mod 9663676416), clock 30, endpoint 1041571424 + 1162261467 z. -/
def route230 : Chain :=
  ⟨⟨8660193490, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8660193490 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 7517832 (mod 8388608): B = 8660542546 (mod 9663676416), clock 30, endpoint 3124840214 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨8660542546, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8660542546 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 7518098 (mod 8388608): B = 8660848978 (mod 9663676416), clock 30, endpoint 3124950779 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨8660848978, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8660848978 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 7518822 (mod 8388608): B = 8661683026 (mod 9663676416), clock 30, endpoint 115750064 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨8661683026, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8661683026 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 7519582 (mod 8388608): B = 8662558546 (mod 9663676416), clock 30, endpoint 115761764 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨8662558546, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8662558546 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 7520195 (mod 8388608): B = 8663264722 (mod 9663676416), clock 30, endpoint 347313602 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨8663264722, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8663264722 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 7520215 (mod 8388608): B = 8663287762 (mod 9663676416), clock 30, endpoint 3125830724 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨8663287762, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8663287762 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 7520499 (mod 8388608): B = 8663614930 (mod 9663676416), clock 30, endpoint 347327642 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨8663614930, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8663614930 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 7520613 (mod 8388608): B = 8663746258 (mod 9663676416), clock 30, endpoint 347332907 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨8663746258, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8663746258 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 7520872 (mod 8388608): B = 8664044626 (mod 9663676416), clock 30, endpoint 3126103814 + 3486784401 z. -/
def route239 : Chain :=
  ⟨⟨8664044626, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8664044626 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 7521075 (mod 8388608): B = 8664278482 (mod 9663676416), clock 30, endpoint 3126188189 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨8664278482, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8664278482 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 7521195 (mod 8388608): B = 8664416722 (mod 9663676416), clock 30, endpoint 1042079357 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨8664416722, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8664416722 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 7522027 (mod 8388608): B = 8665375186 (mod 9663676416), clock 30, endpoint 347398211 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨8665375186, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8665375186 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 7522439 (mod 8388608): B = 8665849810 (mod 9663676416), clock 30, endpoint 115805747 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨8665849810, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8665849810 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 7522551 (mod 8388608): B = 8665978834 (mod 9663676416), clock 30, endpoint 347422412 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨8665978834, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8665978834 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 7522553 (mod 8388608): B = 8665981138 (mod 9663676416), clock 30, endpoint 115807502 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨8665981138, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8665981138 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 7522559 (mod 8388608): B = 8665988050 (mod 9663676416), clock 30, endpoint 347422781 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨8665988050, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8665988050 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 7522905 (mod 8388608): B = 8666386642 (mod 9663676416), clock 30, endpoint 1042316282 + 1162261467 z. -/
def route247 : Chain :=
  ⟨⟨8666386642, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8666386642 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 7523775 (mod 8388608): B = 8667388882 (mod 9663676416), clock 30, endpoint 347478941 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨8667388882, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8667388882 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 7524013 (mod 8388608): B = 8667663058 (mod 9663676416), clock 30, endpoint 38609993 + 43046721 z. -/
def route249 : Chain :=
  ⟨⟨8667663058, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8667663058 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 7524185 (mod 8388608): B = 8667861202 (mod 9663676416), clock 30, endpoint 347497877 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨8667861202, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8667861202 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 7524463 (mod 8388608): B = 8668181458 (mod 9663676416), clock 30, endpoint 1042532147 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨8668181458, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8668181458 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 7524691 (mod 8388608): B = 8668444114 (mod 9663676416), clock 30, endpoint 1042563737 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨8668444114, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8668444114 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 7525318 (mod 8388608): B = 8669166418 (mod 9663676416), clock 30, endpoint 3127951829 + 3486784401 z. -/
def route253 : Chain :=
  ⟨⟨8669166418, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8669166418 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 7525325 (mod 8388608): B = 8669174482 (mod 9663676416), clock 30, endpoint 347550527 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨8669174482, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8669174482 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 7525375 (mod 8388608): B = 8669232082 (mod 9663676416), clock 30, endpoint 1042658507 + 1162261467 z. -/
def route255 : Chain :=
  ⟨⟨8669232082, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8669232082 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 7525503 (mod 8388608): B = 8669379538 (mod 9663676416), clock 30, endpoint 115852916 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨8669379538, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8669379538 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 7526045 (mod 8388608): B = 8670003922 (mod 9663676416), clock 30, endpoint 347583779 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨8670003922, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8670003922 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 7526201 (mod 8388608): B = 8670183634 (mod 9663676416), clock 30, endpoint 115863662 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨8670183634, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8670183634 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 7526567 (mod 8388608): B = 8670605266 (mod 9663676416), clock 30, endpoint 115869296 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨8670605266, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8670605266 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 7526641 (mod 8388608): B = 8670690514 (mod 9663676416), clock 30, endpoint 3128501738 + 3486784401 z. -/
def route260 : Chain :=
  ⟨⟨8670690514, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8670690514 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 7527135 (mod 8388608): B = 8671259602 (mod 9663676416), clock 30, endpoint 3128707073 + 3486784401 z. -/
def route261 : Chain :=
  ⟨⟨8671259602, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8671259602 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 7527887 (mod 8388608): B = 8672125906 (mod 9663676416), clock 30, endpoint 347668850 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨8672125906, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8672125906 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 7527948 (mod 8388608): B = 8672196178 (mod 9663676416), clock 30, endpoint 347671667 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨8672196178, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8672196178 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 7528094 (mod 8388608): B = 8672364370 (mod 9663676416), clock 30, endpoint 1043035229 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨8672364370, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8672364370 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 7528586 (mod 8388608): B = 8672931154 (mod 9663676416), clock 30, endpoint 347701133 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨8672931154, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8672931154 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 7529012 (mod 8388608): B = 8673421906 (mod 9663676416), clock 30, endpoint 347720807 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨8673421906, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8673421906 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 7529354 (mod 8388608): B = 8673815890 (mod 9663676416), clock 30, endpoint 347736602 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨8673815890, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8673815890 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 7529588 (mod 8388608): B = 8674085458 (mod 9663676416), clock 30, endpoint 1043242226 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨8674085458, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8674085458 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 7529797 (mod 8388608): B = 8674326226 (mod 9663676416), clock 30, endpoint 115919021 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨8674326226, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8674326226 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 7529842 (mod 8388608): B = 8674378066 (mod 9663676416), clock 30, endpoint 115919714 + 129140163 z. -/
def route270 : Chain :=
  ⟨⟨8674378066, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8674378066 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 7529951 (mod 8388608): B = 8674503634 (mod 9663676416), clock 30, endpoint 1043292521 + 1162261467 z. -/
def route271 : Chain :=
  ⟨⟨8674503634, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8674503634 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 7530296 (mod 8388608): B = 8674901074 (mod 9663676416), clock 30, endpoint 347780108 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨8674901074, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8674901074 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 7530494 (mod 8388608): B = 8675129170 (mod 9663676416), clock 30, endpoint 347789252 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨8675129170, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8675129170 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 7530559 (mod 8388608): B = 8675204050 (mod 9663676416), clock 30, endpoint 1043376761 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨8675204050, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8675204050 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 7530597 (mod 8388608): B = 8675247826 (mod 9663676416), clock 30, endpoint 1043382026 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨8675247826, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8675247826 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 7530619 (mod 8388608): B = 8675273170 (mod 9663676416), clock 30, endpoint 1043385077 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨8675273170, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8675273170 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 7531505 (mod 8388608): B = 8676293842 (mod 9663676416), clock 30, endpoint 347835944 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨8676293842, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8676293842 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 7532260 (mod 8388608): B = 8677163602 (mod 9663676416), clock 30, endpoint 115956938 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨8677163602, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8677163602 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 7533194 (mod 8388608): B = 8678239570 (mod 9663676416), clock 30, endpoint 1043741846 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨8678239570, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8678239570 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 7534006 (mod 8388608): B = 8679174994 (mod 9663676416), clock 30, endpoint 3131563052 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨8679174994, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8679174994 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 7534661 (mod 8388608): B = 8679929554 (mod 9663676416), clock 30, endpoint 115993901 + 129140163 z. -/
def route281 : Chain :=
  ⟨⟨8679929554, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8679929554 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 7535267 (mod 8388608): B = 8680627666 (mod 9663676416), clock 30, endpoint 348009689 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨8680627666, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8680627666 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 7535941 (mod 8388608): B = 8681404114 (mod 9663676416), clock 30, endpoint 348040820 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨8681404114, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8681404114 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 7536295 (mod 8388608): B = 8681811922 (mod 9663676416), clock 30, endpoint 1044171497 + 1162261467 z. -/
def route284 : Chain :=
  ⟨⟨8681811922, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8681811922 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 7536599 (mod 8388608): B = 8682162130 (mod 9663676416), clock 30, endpoint 1044213617 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨8682162130, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8682162130 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 7536689 (mod 8388608): B = 8682265810 (mod 9663676416), clock 30, endpoint 3132678260 + 3486784401 z. -/
def route286 : Chain :=
  ⟨⟨8682265810, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8682265810 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 7537123 (mod 8388608): B = 8682765778 (mod 9663676416), clock 30, endpoint 38677268 + 43046721 z. -/
def route287 : Chain :=
  ⟨⟨8682765778, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8682765778 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 7537565 (mod 8388608): B = 8683274962 (mod 9663676416), clock 30, endpoint 38679536 + 43046721 z. -/
def route288 : Chain :=
  ⟨⟨8683274962, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8683274962 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 7537623 (mod 8388608): B = 8683341778 (mod 9663676416), clock 30, endpoint 348118499 + 387420489 z. -/
def route289 : Chain :=
  ⟨⟨8683341778, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8683341778 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 7538104 (mod 8388608): B = 8683895890 (mod 9663676416), clock 30, endpoint 1044422138 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨8683895890, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8683895890 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 7538277 (mod 8388608): B = 8684095186 (mod 9663676416), clock 30, endpoint 348148703 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨8684095186, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8684095186 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 7538427 (mod 8388608): B = 8684267986 (mod 9663676416), clock 30, endpoint 116051879 + 129140163 z. -/
def route292 : Chain :=
  ⟨⟨8684267986, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8684267986 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 7538793 (mod 8388608): B = 8684689618 (mod 9663676416), clock 30, endpoint 1044517601 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨8684689618, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8684689618 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 7539022 (mod 8388608): B = 8684953426 (mod 9663676416), clock 30, endpoint 348183110 + 387420489 z. -/
def route294 : Chain :=
  ⟨⟨8684953426, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8684953426 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 7539282 (mod 8388608): B = 8685252946 (mod 9663676416), clock 30, endpoint 1044585353 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨8685252946, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8685252946 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 7539486 (mod 8388608): B = 8685487954 (mod 9663676416), clock 30, endpoint 3133840853 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨8685487954, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8685487954 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 7539579 (mod 8388608): B = 8685595090 (mod 9663676416), clock 30, endpoint 12896624 + 14348907 z. -/
def route297 : Chain :=
  ⟨⟨8685595090, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8685595090 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 7539759 (mod 8388608): B = 8685802450 (mod 9663676416), clock 30, endpoint 348217148 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨8685802450, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8685802450 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 7540101 (mod 8388608): B = 8686196434 (mod 9663676416), clock 30, endpoint 348232943 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨8686196434, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8686196434 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 7540651 (mod 8388608): B = 8686830034 (mod 9663676416), clock 30, endpoint 116086115 + 129140163 z. -/
def route300 : Chain :=
  ⟨⟨8686830034, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8686830034 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 7540798 (mod 8388608): B = 8686999378 (mod 9663676416), clock 30, endpoint 348265133 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨8686999378, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8686999378 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 7541107 (mod 8388608): B = 8687355346 (mod 9663676416), clock 30, endpoint 116093135 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨8687355346, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8687355346 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 7541151 (mod 8388608): B = 8687406034 (mod 9663676416), clock 30, endpoint 1044844307 + 1162261467 z. -/
def route303 : Chain :=
  ⟨⟨8687406034, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8687406034 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 7541335 (mod 8388608): B = 8687618002 (mod 9663676416), clock 30, endpoint 116096645 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨8687618002, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8687618002 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 7541379 (mod 8388608): B = 8687668690 (mod 9663676416), clock 30, endpoint 1044875897 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨8687668690, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8687668690 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 7541898 (mod 8388608): B = 8688266578 (mod 9663676416), clock 30, endpoint 3134843417 + 3486784401 z. -/
def route306 : Chain :=
  ⟨⟨8688266578, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8688266578 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 7542226 (mod 8388608): B = 8688644434 (mod 9663676416), clock 30, endpoint 9404939261 + 10460353203 z. -/
def route307 : Chain :=
  ⟨⟨8688644434, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8688644434 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 7542703 (mod 8388608): B = 8689193938 (mod 9663676416), clock 30, endpoint 116117705 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨8689193938, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8689193938 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 7542943 (mod 8388608): B = 8689470418 (mod 9663676416), clock 30, endpoint 1045092593 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨8689470418, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8689470418 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 7543379 (mod 8388608): B = 8689972690 (mod 9663676416), clock 30, endpoint 38709371 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨8689972690, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8689972690 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 7543394 (mod 8388608): B = 8689989970 (mod 9663676416), clock 30, endpoint 1045155080 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨8689989970, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8689989970 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 7543530 (mod 8388608): B = 8690146642 (mod 9663676416), clock 30, endpoint 1045173923 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨8690146642, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8690146642 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 7543537 (mod 8388608): B = 8690154706 (mod 9663676416), clock 30, endpoint 3135524681 + 3486784401 z. -/
def route313 : Chain :=
  ⟨⟨8690154706, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8690154706 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 7543653 (mod 8388608): B = 8690288338 (mod 9663676416), clock 30, endpoint 116132330 + 129140163 z. -/
def route314 : Chain :=
  ⟨⟨8690288338, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8690288338 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 7543758 (mod 8388608): B = 8690409298 (mod 9663676416), clock 30, endpoint 1045205513 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨8690409298, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8690409298 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 7544085 (mod 8388608): B = 8690786002 (mod 9663676416), clock 30, endpoint 116138981 + 129140163 z. -/
def route316 : Chain :=
  ⟨⟨8690786002, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8690786002 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 7544121 (mod 8388608): B = 8690827474 (mod 9663676416), clock 30, endpoint 348418604 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨8690827474, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8690827474 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 7544202 (mod 8388608): B = 8690920786 (mod 9663676416), clock 30, endpoint 1045267031 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨8690920786, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8690920786 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 7544692 (mod 8388608): B = 8691485266 (mod 9663676416), clock 30, endpoint 348444974 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨8691485266, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8691485266 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 7544708 (mod 8388608): B = 8691503698 (mod 9663676416), clock 30, endpoint 1045337138 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨8691503698, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8691503698 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 7544990 (mod 8388608): B = 8691828562 (mod 9663676416), clock 30, endpoint 1045376210 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨8691828562, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8691828562 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 7545261 (mod 8388608): B = 8692140754 (mod 9663676416), clock 30, endpoint 348471254 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨8692140754, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8692140754 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 7545414 (mod 8388608): B = 8692317010 (mod 9663676416), clock 30, endpoint 348478319 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨8692317010, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8692317010 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 7545652 (mod 8388608): B = 8692591186 (mod 9663676416), clock 30, endpoint 38721035 + 43046721 z. -/
def route324 : Chain :=
  ⟨⟨8692591186, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8692591186 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 7545806 (mod 8388608): B = 8692768594 (mod 9663676416), clock 30, endpoint 9409403414 + 10460353203 z. -/
def route325 : Chain :=
  ⟨⟨8692768594, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8692768594 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 7545908 (mod 8388608): B = 8692886098 (mod 9663676416), clock 30, endpoint 348501134 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨8692886098, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8692886098 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 7546049 (mod 8388608): B = 8693048530 (mod 9663676416), clock 30, endpoint 1045522937 + 1162261467 z. -/
def route327 : Chain :=
  ⟨⟨8693048530, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8693048530 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 7546174 (mod 8388608): B = 8693192530 (mod 9663676416), clock 30, endpoint 348513419 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨8693192530, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8693192530 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 7546675 (mod 8388608): B = 8693769682 (mod 9663676416), clock 30, endpoint 9410487032 + 10460353203 z. -/
def route329 : Chain :=
  ⟨⟨8693769682, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8693769682 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 7546972 (mod 8388608): B = 8694111826 (mod 9663676416), clock 30, endpoint 348550274 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨8694111826, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8694111826 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 7547559 (mod 8388608): B = 8694788050 (mod 9663676416), clock 30, endpoint 1045732151 + 1162261467 z. -/
def route331 : Chain :=
  ⟨⟨8694788050, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8694788050 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 7547698 (mod 8388608): B = 8694948178 (mod 9663676416), clock 30, endpoint 1045751411 + 1162261467 z. -/
def route332 : Chain :=
  ⟨⟨8694948178, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8694948178 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 7547711 (mod 8388608): B = 8694963154 (mod 9663676416), clock 30, endpoint 1045753211 + 1162261467 z. -/
def route333 : Chain :=
  ⟨⟨8694963154, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8694963154 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 7547771 (mod 8388608): B = 8695032274 (mod 9663676416), clock 30, endpoint 12910637 + 14348907 z. -/
def route334 : Chain :=
  ⟨⟨8695032274, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8695032274 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 7548014 (mod 8388608): B = 8695312210 (mod 9663676416), clock 30, endpoint 28236470177 + 31381059609 z. -/
def route335 : Chain :=
  ⟨⟨8695312210, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8695312210 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 7548317 (mod 8388608): B = 8695661266 (mod 9663676416), clock 30, endpoint 348612392 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨8695661266, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8695661266 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 7548494 (mod 8388608): B = 8695865170 (mod 9663676416), clock 30, endpoint 1045861697 + 1162261467 z. -/
def route337 : Chain :=
  ⟨⟨8695865170, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8695865170 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 7548722 (mod 8388608): B = 8696127826 (mod 9663676416), clock 30, endpoint 1045893287 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨8696127826, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8696127826 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 7548776 (mod 8388608): B = 8696190034 (mod 9663676416), clock 30, endpoint 116211197 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨8696190034, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8696190034 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 7549026 (mod 8388608): B = 8696478034 (mod 9663676416), clock 30, endpoint 1045935407 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨8696478034, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8696478034 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 7549838 (mod 8388608): B = 8697413458 (mod 9663676416), clock 30, endpoint 3138143735 + 3486784401 z. -/
def route341 : Chain :=
  ⟨⟨8697413458, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8697413458 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 7550360 (mod 8388608): B = 8698014802 (mod 9663676416), clock 30, endpoint 3138360707 + 3486784401 z. -/
def route342 : Chain :=
  ⟨⟨8698014802, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8698014802 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 7550562 (mod 8388608): B = 8698247506 (mod 9663676416), clock 30, endpoint 116238692 + 129140163 z. -/
def route343 : Chain :=
  ⟨⟨8698247506, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8698247506 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 7551220 (mod 8388608): B = 8699005522 (mod 9663676416), clock 30, endpoint 1046239391 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨8699005522, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8699005522 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 7551806 (mod 8388608): B = 8699680594 (mod 9663676416), clock 30, endpoint 348773528 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨8699680594, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8699680594 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 7551859 (mod 8388608): B = 8699741650 (mod 9663676416), clock 30, endpoint 348775976 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨8699741650, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8699741650 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 7552550 (mod 8388608): B = 8700537682 (mod 9663676416), clock 30, endpoint 348807890 + 387420489 z. -/
def route347 : Chain :=
  ⟨⟨8700537682, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8700537682 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 7552847 (mod 8388608): B = 8700879826 (mod 9663676416), clock 30, endpoint 348821606 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨8700879826, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8700879826 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 7553087 (mod 8388608): B = 8701156306 (mod 9663676416), clock 30, endpoint 1046498069 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨8701156306, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8701156306 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 7553159 (mod 8388608): B = 8701239250 (mod 9663676416), clock 30, endpoint 348836015 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨8701239250, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8701239250 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 7553201 (mod 8388608): B = 8701287634 (mod 9663676416), clock 30, endpoint 1046513864 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨8701287634, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8701287634 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 7553490 (mod 8388608): B = 8701620562 (mod 9663676416), clock 30, endpoint 1046553905 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨8701620562, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8701620562 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 7553528 (mod 8388608): B = 8701664338 (mod 9663676416), clock 30, endpoint 1046559170 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨8701664338, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8701664338 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 7553925 (mod 8388608): B = 8702121682 (mod 9663676416), clock 30, endpoint 348871394 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨8702121682, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8702121682 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 7554071 (mod 8388608): B = 8702289874 (mod 9663676416), clock 30, endpoint 348878135 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨8702289874, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8702289874 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 7554215 (mod 8388608): B = 8702455762 (mod 9663676416), clock 30, endpoint 348884786 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨8702455762, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8702455762 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 7554455 (mod 8388608): B = 8702732242 (mod 9663676416), clock 30, endpoint 1046687609 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨8702732242, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8702732242 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 7554517 (mod 8388608): B = 8702803666 (mod 9663676416), clock 30, endpoint 348898733 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨8702803666, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8702803666 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 7554558 (mod 8388608): B = 8702850898 (mod 9663676416), clock 30, endpoint 3140105636 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨8702850898, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8702850898 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 7554816 (mod 8388608): B = 8703148114 (mod 9663676416), clock 30, endpoint 348912542 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨8703148114, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8703148114 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 7555114 (mod 8388608): B = 8703491410 (mod 9663676416), clock 30, endpoint 1046778914 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨8703491410, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8703491410 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 7555310 (mod 8388608): B = 8703717202 (mod 9663676416), clock 30, endpoint 348935357 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨8703717202, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8703717202 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 7555503 (mod 8388608): B = 8703939538 (mod 9663676416), clock 30, endpoint 3140498432 + 3486784401 z. -/
def route363 : Chain :=
  ⟨⟨8703939538, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8703939538 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 7555849 (mod 8388608): B = 8704338130 (mod 9663676416), clock 30, endpoint 348960251 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨8704338130, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8704338130 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 7555989 (mod 8388608): B = 8704499410 (mod 9663676416), clock 30, endpoint 116322239 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨8704499410, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8704499410 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 7556130 (mod 8388608): B = 8704661842 (mod 9663676416), clock 30, endpoint 1046919683 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨8704661842, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8704661842 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 7556133 (mod 8388608): B = 8704665298 (mod 9663676416), clock 30, endpoint 38774819 + 43046721 z. -/
def route367 : Chain :=
  ⟨⟨8704665298, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8704665298 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 7556953 (mod 8388608): B = 8705609938 (mod 9663676416), clock 30, endpoint 116337080 + 129140163 z. -/
def route368 : Chain :=
  ⟨⟨8705609938, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8705609938 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 7556987 (mod 8388608): B = 8705649106 (mod 9663676416), clock 30, endpoint 38779202 + 43046721 z. -/
def route369 : Chain :=
  ⟨⟨8705649106, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8705649106 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 7557062 (mod 8388608): B = 8705735506 (mod 9663676416), clock 30, endpoint 1047048815 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨8705735506, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8705735506 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 7557439 (mod 8388608): B = 8706169810 (mod 9663676416), clock 30, endpoint 1047101048 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨8706169810, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8706169810 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 7557509 (mod 8388608): B = 8706250450 (mod 9663676416), clock 30, endpoint 116345639 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨8706250450, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8706250450 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 7557623 (mod 8388608): B = 8706381778 (mod 9663676416), clock 30, endpoint 116347394 + 129140163 z. -/
def route373 : Chain :=
  ⟨⟨8706381778, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8706381778 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 7558406 (mod 8388608): B = 8707283794 (mod 9663676416), clock 30, endpoint 38786483 + 43046721 z. -/
def route374 : Chain :=
  ⟨⟨8707283794, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8707283794 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 7558535 (mod 8388608): B = 8707432402 (mod 9663676416), clock 30, endpoint 116361434 + 129140163 z. -/
def route375 : Chain :=
  ⟨⟨8707432402, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8707432402 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 7559110 (mod 8388608): B = 8708094802 (mod 9663676416), clock 30, endpoint 349110857 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨8708094802, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8708094802 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 7559269 (mod 8388608): B = 8708277970 (mod 9663676416), clock 30, endpoint 1047354599 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨8708277970, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8708277970 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 7559490 (mod 8388608): B = 8708532562 (mod 9663676416), clock 30, endpoint 349128407 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨8708532562, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8708532562 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 7559566 (mod 8388608): B = 8708620114 (mod 9663676416), clock 30, endpoint 349131917 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨8708620114, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8708620114 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 7559781 (mod 8388608): B = 8708867794 (mod 9663676416), clock 30, endpoint 38793539 + 43046721 z. -/
def route380 : Chain :=
  ⟨⟨8708867794, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8708867794 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 7559941 (mod 8388608): B = 8709052114 (mod 9663676416), clock 30, endpoint 116383079 + 129140163 z. -/
def route381 : Chain :=
  ⟨⟨8709052114, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8709052114 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 7560093 (mod 8388608): B = 8709227218 (mod 9663676416), clock 30, endpoint 116385419 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨8709227218, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8709227218 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 7560237 (mod 8388608): B = 8709393106 (mod 9663676416), clock 30, endpoint 38795879 + 43046721 z. -/
def route383 : Chain :=
  ⟨⟨8709393106, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8709393106 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 7560458 (mod 8388608): B = 8709647698 (mod 9663676416), clock 30, endpoint 38797013 + 43046721 z. -/
def route384 : Chain :=
  ⟨⟨8709647698, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8709647698 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 7561164 (mod 8388608): B = 8710461010 (mod 9663676416), clock 30, endpoint 116401907 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨8710461010, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8710461010 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 7561402 (mod 8388608): B = 8710735186 (mod 9663676416), clock 30, endpoint 3142950392 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨8710735186, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8710735186 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 7561474 (mod 8388608): B = 8710818130 (mod 9663676416), clock 30, endpoint 349220036 + 387420489 z. -/
def route387 : Chain :=
  ⟨⟨8710818130, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8710818130 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 7561816 (mod 8388608): B = 8711212114 (mod 9663676416), clock 30, endpoint 349235831 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨8711212114, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8711212114 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 7561843 (mod 8388608): B = 8711243218 (mod 9663676416), clock 30, endpoint 1047711233 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨8711243218, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8711243218 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 7561879 (mod 8388608): B = 8711284690 (mod 9663676416), clock 30, endpoint 116412914 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨8711284690, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8711284690 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 7562005 (mod 8388608): B = 8711429842 (mod 9663676416), clock 30, endpoint 349244561 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨8711429842, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8711429842 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 7562994 (mod 8388608): B = 8712569170 (mod 9663676416), clock 30, endpoint 349290236 + 387420489 z. -/
def route392 : Chain :=
  ⟨⟨8712569170, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8712569170 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 7563437 (mod 8388608): B = 8713079506 (mod 9663676416), clock 30, endpoint 116436899 + 129140163 z. -/
def route393 : Chain :=
  ⟨⟨8713079506, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8713079506 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 7563693 (mod 8388608): B = 8713374418 (mod 9663676416), clock 30, endpoint 116440841 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨8713374418, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8713374418 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 7564608 (mod 8388608): B = 8714428498 (mod 9663676416), clock 30, endpoint 116454926 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨8714428498, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8714428498 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 7565314 (mod 8388608): B = 8715241810 (mod 9663676416), clock 30, endpoint 1048192148 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨8715241810, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8715241810 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 7565637 (mod 8388608): B = 8715613906 (mod 9663676416), clock 30, endpoint 38823590 + 43046721 z. -/
def route397 : Chain :=
  ⟨⟨8715613906, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8715613906 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 7565862 (mod 8388608): B = 8715873106 (mod 9663676416), clock 30, endpoint 116474231 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨8715873106, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8715873106 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 7566487 (mod 8388608): B = 8716593106 (mod 9663676416), clock 30, endpoint 9435192032 + 10460353203 z. -/
def route399 : Chain :=
  ⟨⟨8716593106, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8716593106 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 7566782 (mod 8388608): B = 8716932946 (mod 9663676416), clock 30, endpoint 3145186628 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨8716932946, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8716932946 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 7567093 (mod 8388608): B = 8717291218 (mod 9663676416), clock 30, endpoint 116493182 + 129140163 z. -/
def route401 : Chain :=
  ⟨⟨8717291218, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8717291218 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 7567230 (mod 8388608): B = 8717449042 (mod 9663676416), clock 30, endpoint 116495291 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨8717449042, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8717449042 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 7567783 (mod 8388608): B = 8718086098 (mod 9663676416), clock 30, endpoint 3145602701 + 3486784401 z. -/
def route403 : Chain :=
  ⟨⟨8718086098, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8718086098 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 7567798 (mod 8388608): B = 8718103378 (mod 9663676416), clock 30, endpoint 3145608938 + 3486784401 z. -/
def route404 : Chain :=
  ⟨⟨8718103378, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8718103378 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 7567807 (mod 8388608): B = 8718113746 (mod 9663676416), clock 30, endpoint 1048537559 + 1162261467 z. -/
def route405 : Chain :=
  ⟨⟨8718113746, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8718113746 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 7567919 (mod 8388608): B = 8718242770 (mod 9663676416), clock 30, endpoint 349517693 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨8718242770, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8718242770 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 7569067 (mod 8388608): B = 8719565266 (mod 9663676416), clock 30, endpoint 349570712 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨8719565266, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8719565266 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 7569257 (mod 8388608): B = 8719784146 (mod 9663676416), clock 30, endpoint 349579487 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨8719784146, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8719784146 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 7569363 (mod 8388608): B = 8719906258 (mod 9663676416), clock 30, endpoint 349584383 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨8719906258, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8719906258 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 7569831 (mod 8388608): B = 8720445394 (mod 9663676416), clock 30, endpoint 1048817990 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨8720445394, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8720445394 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 7570255 (mod 8388608): B = 8720933842 (mod 9663676416), clock 30, endpoint 38847287 + 43046721 z. -/
def route411 : Chain :=
  ⟨⟨8720933842, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8720933842 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 7570390 (mod 8388608): B = 8721089362 (mod 9663676416), clock 30, endpoint 3146686319 + 3486784401 z. -/
def route412 : Chain :=
  ⟨⟨8721089362, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8721089362 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 7570610 (mod 8388608): B = 8721342802 (mod 9663676416), clock 30, endpoint 349641974 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨8721342802, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8721342802 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 7570853 (mod 8388608): B = 8721622738 (mod 9663676416), clock 30, endpoint 349653197 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨8721622738, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8721622738 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 7570957 (mod 8388608): B = 8721742546 (mod 9663676416), clock 30, endpoint 349658000 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨8721742546, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8721742546 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 7571179 (mod 8388608): B = 8721998290 (mod 9663676416), clock 30, endpoint 1049004758 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨8721998290, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8721998290 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 7571598 (mod 8388608): B = 8722480978 (mod 9663676416), clock 30, endpoint 349687604 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨8722480978, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8722480978 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 7571759 (mod 8388608): B = 8722666450 (mod 9663676416), clock 30, endpoint 116565014 + 129140163 z. -/
def route418 : Chain :=
  ⟨⟨8722666450, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8722666450 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 7571993 (mod 8388608): B = 8722936018 (mod 9663676416), clock 30, endpoint 38856206 + 43046721 z. -/
def route419 : Chain :=
  ⟨⟨8722936018, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8722936018 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 7572499 (mod 8388608): B = 8723518930 (mod 9663676416), clock 30, endpoint 1049187647 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨8723518930, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8723518930 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 7572835 (mod 8388608): B = 8723906002 (mod 9663676416), clock 30, endpoint 349744736 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨8723906002, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8723906002 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 7573265 (mod 8388608): B = 8724401362 (mod 9663676416), clock 30, endpoint 116588198 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨8724401362, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8724401362 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 7574023 (mod 8388608): B = 8725274578 (mod 9663676416), clock 30, endpoint 3148196402 + 3486784401 z. -/
def route423 : Chain :=
  ⟨⟨8725274578, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8725274578 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 7574417 (mod 8388608): B = 8725728466 (mod 9663676416), clock 30, endpoint 349817798 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨8725728466, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8725728466 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 7574595 (mod 8388608): B = 8725933522 (mod 9663676416), clock 30, endpoint 116608673 + 129140163 z. -/
def route425 : Chain :=
  ⟨⟨8725933522, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8725933522 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 7574805 (mod 8388608): B = 8726175442 (mod 9663676416), clock 30, endpoint 349835717 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨8726175442, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8726175442 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 7575211 (mod 8388608): B = 8726643154 (mod 9663676416), clock 30, endpoint 3148690202 + 3486784401 z. -/
def route427 : Chain :=
  ⟨⟨8726643154, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8726643154 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 7575279 (mod 8388608): B = 8726721490 (mod 9663676416), clock 30, endpoint 116619203 + 129140163 z. -/
def route428 : Chain :=
  ⟨⟨8726721490, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8726721490 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 7575317 (mod 8388608): B = 8726765266 (mod 9663676416), clock 30, endpoint 116619788 + 129140163 z. -/
def route429 : Chain :=
  ⟨⟨8726765266, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8726765266 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 7575507 (mod 8388608): B = 8726984146 (mod 9663676416), clock 30, endpoint 116622713 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨8726984146, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8726984146 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 7575657 (mod 8388608): B = 8727156946 (mod 9663676416), clock 30, endpoint 3148875587 + 3486784401 z. -/
def route431 : Chain :=
  ⟨⟨8727156946, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8727156946 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 7575704 (mod 8388608): B = 8727211090 (mod 9663676416), clock 30, endpoint 1049631707 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨8727211090, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8727211090 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 7575785 (mod 8388608): B = 8727304402 (mod 9663676416), clock 30, endpoint 349880978 + 387420489 z. -/
def route433 : Chain :=
  ⟨⟨8727304402, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8727304402 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 7576092 (mod 8388608): B = 8727658066 (mod 9663676416), clock 30, endpoint 116631719 + 129140163 z. -/
def route434 : Chain :=
  ⟨⟨8727658066, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8727658066 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 7576198 (mod 8388608): B = 8727780178 (mod 9663676416), clock 30, endpoint 116633351 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨8727780178, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8727780178 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 7576343 (mod 8388608): B = 8727947218 (mod 9663676416), clock 30, endpoint 116635583 + 129140163 z. -/
def route436 : Chain :=
  ⟨⟨8727947218, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8727947218 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 7576398 (mod 8388608): B = 8728010578 (mod 9663676416), clock 30, endpoint 1049727863 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨8728010578, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8728010578 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 7576424 (mod 8388608): B = 8728040530 (mod 9663676416), clock 30, endpoint 349910489 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨8728040530, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8728040530 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 7576486 (mod 8388608): B = 8728111954 (mod 9663676416), clock 30, endpoint 1049740055 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨8728111954, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8728111954 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 7576664 (mod 8388608): B = 8728317010 (mod 9663676416), clock 30, endpoint 1049764718 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨8728317010, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8728317010 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 7576682 (mod 8388608): B = 8728337746 (mod 9663676416), clock 30, endpoint 1049767211 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨8728337746, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8728337746 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 7576778 (mod 8388608): B = 8728448338 (mod 9663676416), clock 30, endpoint 1049780513 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨8728448338, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8728448338 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 7577027 (mod 8388608): B = 8728735186 (mod 9663676416), clock 30, endpoint 116646113 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨8728735186, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8728735186 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 7577192 (mod 8388608): B = 8728925266 (mod 9663676416), clock 30, endpoint 349945958 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨8728925266, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8728925266 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 7577336 (mod 8388608): B = 8729091154 (mod 9663676416), clock 30, endpoint 349952609 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨8729091154, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8729091154 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 7577751 (mod 8388608): B = 8729569234 (mod 9663676416), clock 30, endpoint 1049915324 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨8729569234, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8729569234 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 7577773 (mod 8388608): B = 8729594578 (mod 9663676416), clock 30, endpoint 1049918375 + 1162261467 z. -/
def route447 : Chain :=
  ⟨⟨8729594578, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8729594578 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 7577994 (mod 8388608): B = 8729849170 (mod 9663676416), clock 30, endpoint 1049948993 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨8729849170, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8729849170 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 7578053 (mod 8388608): B = 8729917138 (mod 9663676416), clock 30, endpoint 116661908 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨8729917138, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8729917138 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 7578126 (mod 8388608): B = 8730001234 (mod 9663676416), clock 30, endpoint 1049967281 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨8730001234, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8730001234 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 7578799 (mod 8388608): B = 8730776530 (mod 9663676416), clock 30, endpoint 1050060530 + 1162261467 z. -/
def route451 : Chain :=
  ⟨⟨8730776530, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8730776530 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 7578853 (mod 8388608): B = 8730838738 (mod 9663676416), clock 30, endpoint 1050068009 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨8730838738, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8730838738 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 7578863 (mod 8388608): B = 8730850258 (mod 9663676416), clock 30, endpoint 350023133 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨8730850258, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8730850258 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 7579039 (mod 8388608): B = 8731053010 (mod 9663676416), clock 30, endpoint 350031260 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨8731053010, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8731053010 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 7579054 (mod 8388608): B = 8731070290 (mod 9663676416), clock 30, endpoint 350031953 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨8731070290, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8731070290 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 7579271 (mod 8388608): B = 8731320274 (mod 9663676416), clock 30, endpoint 1050125924 + 1162261467 z. -/
def route456 : Chain :=
  ⟨⟨8731320274, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8731320274 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 7579571 (mod 8388608): B = 8731665874 (mod 9663676416), clock 30, endpoint 350055830 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨8731665874, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8731665874 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 7581032 (mod 8388608): B = 8733348946 (mod 9663676416), clock 30, endpoint 1050369914 + 1162261467 z. -/
def route458 : Chain :=
  ⟨⟨8733348946, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8733348946 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 7581775 (mod 8388608): B = 8734204882 (mod 9663676416), clock 30, endpoint 350157620 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨8734204882, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8734204882 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 7582442 (mod 8388608): B = 8734973266 (mod 9663676416), clock 30, endpoint 3151695818 + 3486784401 z. -/
def route460 : Chain :=
  ⟨⟨8734973266, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8734973266 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 7582568 (mod 8388608): B = 8735118418 (mod 9663676416), clock 30, endpoint 116731415 + 129140163 z. -/
def route461 : Chain :=
  ⟨⟨8735118418, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8735118418 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 7582846 (mod 8388608): B = 8735438674 (mod 9663676416), clock 30, endpoint 350207084 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨8735438674, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8735438674 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 7583018 (mod 8388608): B = 8735636818 (mod 9663676416), clock 30, endpoint 3151935236 + 3486784401 z. -/
def route463 : Chain :=
  ⟨⟨8735636818, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8735636818 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 7584511 (mod 8388608): B = 8737356754 (mod 9663676416), clock 30, endpoint 350283980 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨8737356754, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8737356754 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 7584785 (mod 8388608): B = 8737672402 (mod 9663676416), clock 30, endpoint 350296634 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨8737672402, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8737672402 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 7584899 (mod 8388608): B = 8737803730 (mod 9663676416), clock 30, endpoint 350301899 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨8737803730, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8737803730 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 7584915 (mod 8388608): B = 8737822162 (mod 9663676416), clock 30, endpoint 1050907913 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨8737822162, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8737822162 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 7585119 (mod 8388608): B = 8738057170 (mod 9663676416), clock 30, endpoint 350312060 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨8738057170, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8738057170 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 7585496 (mod 8388608): B = 8738491474 (mod 9663676416), clock 30, endpoint 1050988412 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨8738491474, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8738491474 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 7585925 (mod 8388608): B = 8738985682 (mod 9663676416), clock 30, endpoint 350349284 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨8738985682, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8738985682 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 7585985 (mod 8388608): B = 8739054802 (mod 9663676416), clock 30, endpoint 1051056164 + 1162261467 z. -/
def route471 : Chain :=
  ⟨⟨8739054802, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8739054802 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 7586419 (mod 8388608): B = 8739554770 (mod 9663676416), clock 30, endpoint 350372099 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨8739554770, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8739554770 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 7586450 (mod 8388608): B = 8739590482 (mod 9663676416), clock 30, endpoint 3153361772 + 3486784401 z. -/
def route473 : Chain :=
  ⟨⟨8739590482, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8739590482 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 7586886 (mod 8388608): B = 8740092754 (mod 9663676416), clock 30, endpoint 1051181003 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨8740092754, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740092754 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 7586898 (mod 8388608): B = 8740106578 (mod 9663676416), clock 30, endpoint 350394221 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨8740106578, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740106578 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 7587031 (mod 8388608): B = 8740259794 (mod 9663676416), clock 30, endpoint 1051201091 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨8740259794, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740259794 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 7587255 (mod 8388608): B = 8740517842 (mod 9663676416), clock 30, endpoint 350410709 + 387420489 z. -/
def route477 : Chain :=
  ⟨⟨8740517842, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740517842 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 7587352 (mod 8388608): B = 8740629586 (mod 9663676416), clock 30, endpoint 3153736694 + 3486784401 z. -/
def route478 : Chain :=
  ⟨⟨8740629586, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740629586 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 7587576 (mod 8388608): B = 8740887634 (mod 9663676416), clock 30, endpoint 1051276601 + 1162261467 z. -/
def route479 : Chain :=
  ⟨⟨8740887634, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740887634 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 7588347 (mod 8388608): B = 8741775826 (mod 9663676416), clock 30, endpoint 350461142 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨8741775826, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8741775826 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 7588617 (mod 8388608): B = 8742086866 (mod 9663676416), clock 30, endpoint 116824538 + 129140163 z. -/
def route481 : Chain :=
  ⟨⟨8742086866, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8742086866 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 7588646 (mod 8388608): B = 8742120274 (mod 9663676416), clock 30, endpoint 3154274561 + 3486784401 z. -/
def route482 : Chain :=
  ⟨⟨8742120274, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8742120274 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 7588881 (mod 8388608): B = 8742390994 (mod 9663676416), clock 30, endpoint 350485805 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨8742390994, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8742390994 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 7589163 (mod 8388608): B = 8742715858 (mod 9663676416), clock 30, endpoint 350498828 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨8742715858, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8742715858 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 7589233 (mod 8388608): B = 8742796498 (mod 9663676416), clock 30, endpoint 1051506182 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨8742796498, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8742796498 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 7589439 (mod 8388608): B = 8743033810 (mod 9663676416), clock 30, endpoint 116837192 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨8743033810, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8743033810 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 7589748 (mod 8388608): B = 8743389778 (mod 9663676416), clock 30, endpoint 350525846 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨8743389778, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8743389778 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 7590070 (mod 8388608): B = 8743760722 (mod 9663676416), clock 30, endpoint 38948969 + 43046721 z. -/
def route488 : Chain :=
  ⟨⟨8743760722, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8743760722 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 7590123 (mod 8388608): B = 8743821778 (mod 9663676416), clock 30, endpoint 116847722 + 129140163 z. -/
def route489 : Chain :=
  ⟨⟨8743821778, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8743821778 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 7590311 (mod 8388608): B = 8744038354 (mod 9663676416), clock 30, endpoint 3154966625 + 3486784401 z. -/
def route490 : Chain :=
  ⟨⟨8744038354, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8744038354 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 7590548 (mod 8388608): B = 8744311378 (mod 9663676416), clock 30, endpoint 1051688378 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨8744311378, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8744311378 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 7590890 (mod 8388608): B = 8744705362 (mod 9663676416), clock 30, endpoint 1051735763 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨8744705362, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8744705362 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 7590933 (mod 8388608): B = 8744754898 (mod 9663676416), clock 30, endpoint 350580575 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨8744754898, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8744754898 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 7591154 (mod 8388608): B = 8745009490 (mod 9663676416), clock 30, endpoint 350590781 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨8745009490, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8745009490 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 7591282 (mod 8388608): B = 8745156946 (mod 9663676416), clock 30, endpoint 350596694 + 387420489 z. -/
def route495 : Chain :=
  ⟨⟨8745156946, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8745156946 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 7591406 (mod 8388608): B = 8745299794 (mod 9663676416), clock 30, endpoint 1051807256 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨8745299794, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8745299794 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 7591587 (mod 8388608): B = 8745508306 (mod 9663676416), clock 30, endpoint 38956754 + 43046721 z. -/
def route497 : Chain :=
  ⟨⟨8745508306, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8745508306 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 7591987 (mod 8388608): B = 8745969106 (mod 9663676416), clock 30, endpoint 1051887755 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨8745969106, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8745969106 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 7592069 (mod 8388608): B = 8746063570 (mod 9663676416), clock 30, endpoint 3155697350 + 3486784401 z. -/
def route499 : Chain :=
  ⟨⟨8746063570, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8746063570 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 7592175 (mod 8388608): B = 8746185682 (mod 9663676416), clock 30, endpoint 116879312 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨8746185682, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8746185682 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 7592192 (mod 8388608): B = 8746205266 (mod 9663676416), clock 30, endpoint 1051916159 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨8746205266, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8746205266 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 7592256 (mod 8388608): B = 8746278994 (mod 9663676416), clock 30, endpoint 350641676 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨8746278994, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8746278994 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 7592910 (mod 8388608): B = 8747032402 (mod 9663676416), clock 30, endpoint 350671880 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨8747032402, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8747032402 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 7593024 (mod 8388608): B = 8747163730 (mod 9663676416), clock 30, endpoint 350677145 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨8747163730, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8747163730 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 7593078 (mod 8388608): B = 8747225938 (mod 9663676416), clock 30, endpoint 1052038916 + 1162261467 z. -/
def route505 : Chain :=
  ⟨⟨8747225938, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8747225938 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 7593282 (mod 8388608): B = 8747460946 (mod 9663676416), clock 30, endpoint 350689061 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨8747460946, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8747460946 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 7593327 (mod 8388608): B = 8747512786 (mod 9663676416), clock 30, endpoint 350691140 + 387420489 z. -/
def route507 : Chain :=
  ⟨⟨8747512786, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8747512786 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 7593735 (mod 8388608): B = 8747982802 (mod 9663676416), clock 30, endpoint 1052129945 + 1162261467 z. -/
def route508 : Chain :=
  ⟨⟨8747982802, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8747982802 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 7593999 (mod 8388608): B = 8748286930 (mod 9663676416), clock 30, endpoint 116907392 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨8748286930, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8748286930 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 7594360 (mod 8388608): B = 8748702802 (mod 9663676416), clock 30, endpoint 350738849 + 387420489 z. -/
def route510 : Chain :=
  ⟨⟨8748702802, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8748702802 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 7594462 (mod 8388608): B = 8748820306 (mod 9663676416), clock 30, endpoint 12990503 + 14348907 z. -/
def route511 : Chain :=
  ⟨⟨8748820306, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8748820306 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 7595326 (mod 8388608): B = 8749815634 (mod 9663676416), clock 30, endpoint 1052350382 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨8749815634, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8749815634 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 7595908 (mod 8388608): B = 8750486098 (mod 9663676416), clock 30, endpoint 1052431019 + 1162261467 z. -/
def route513 : Chain :=
  ⟨⟨8750486098, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8750486098 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 7596864 (mod 8388608): B = 8751587410 (mod 9663676416), clock 30, endpoint 1052563475 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨8751587410, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8751587410 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 7597076 (mod 8388608): B = 8751831634 (mod 9663676416), clock 30, endpoint 1052592848 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨8751831634, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8751831634 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 7597315 (mod 8388608): B = 8752106962 (mod 9663676416), clock 30, endpoint 9473633660 + 10460353203 z. -/
def route516 : Chain :=
  ⟨⟨8752106962, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8752106962 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 7597714 (mod 8388608): B = 8752566610 (mod 9663676416), clock 30, endpoint 3158043734 + 3486784401 z. -/
def route517 : Chain :=
  ⟨⟨8752566610, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8752566610 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 7598101 (mod 8388608): B = 8753012434 (mod 9663676416), clock 30, endpoint 3158204600 + 3486784401 z. -/
def route518 : Chain :=
  ⟨⟨8753012434, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8753012434 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 7598400 (mod 8388608): B = 8753356882 (mod 9663676416), clock 30, endpoint 116975144 + 129140163 z. -/
def route519 : Chain :=
  ⟨⟨8753356882, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8753356882 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 7598504 (mod 8388608): B = 8753476690 (mod 9663676416), clock 30, endpoint 350930234 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨8753476690, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8753476690 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 7598730 (mod 8388608): B = 8753737042 (mod 9663676416), clock 30, endpoint 3158466041 + 3486784401 z. -/
def route521 : Chain :=
  ⟨⟨8753737042, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8753737042 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 7601257 (mod 8388608): B = 8756648146 (mod 9663676416), clock 30, endpoint 117019127 + 129140163 z. -/
def route522 : Chain :=
  ⟨⟨8756648146, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8756648146 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 7601366 (mod 8388608): B = 8756773714 (mod 9663676416), clock 30, endpoint 1053187238 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨8756773714, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8756773714 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 7601400 (mod 8388608): B = 8756812882 (mod 9663676416), clock 30, endpoint 3159575849 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨8756812882, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8756812882 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 7601477 (mod 8388608): B = 8756901586 (mod 9663676416), clock 30, endpoint 39007505 + 43046721 z. -/
def route525 : Chain :=
  ⟨⟨8756901586, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8756901586 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 7601518 (mod 8388608): B = 8756948818 (mod 9663676416), clock 30, endpoint 1053208298 + 1162261467 z. -/
def route526 : Chain :=
  ⟨⟨8756948818, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8756948818 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 7601630 (mod 8388608): B = 8757077842 (mod 9663676416), clock 30, endpoint 117024869 + 129140163 z. -/
def route527 : Chain :=
  ⟨⟨8757077842, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8757077842 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 7601703 (mod 8388608): B = 8757161938 (mod 9663676416), clock 30, endpoint 1053233930 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨8757161938, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8757161938 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 7601784 (mod 8388608): B = 8757255250 (mod 9663676416), clock 30, endpoint 1053245153 + 1162261467 z. -/
def route529 : Chain :=
  ⟨⟨8757255250, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8757255250 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 7601898 (mod 8388608): B = 8757386578 (mod 9663676416), clock 30, endpoint 1053260948 + 1162261467 z. -/
def route530 : Chain :=
  ⟨⟨8757386578, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8757386578 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 7602023 (mod 8388608): B = 8757530578 (mod 9663676416), clock 30, endpoint 351092756 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨8757530578, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8757530578 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 7602281 (mod 8388608): B = 8757827794 (mod 9663676416), clock 30, endpoint 351104672 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨8757827794, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8757827794 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 7602707 (mod 8388608): B = 8758318546 (mod 9663676416), clock 30, endpoint 351124346 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨8758318546, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8758318546 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 7602730 (mod 8388608): B = 8758345042 (mod 9663676416), clock 30, endpoint 351125408 + 387420489 z. -/
def route534 : Chain :=
  ⟨⟨8758345042, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8758345042 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 7602814 (mod 8388608): B = 8758441810 (mod 9663676416), clock 30, endpoint 3160163585 + 3486784401 z. -/
def route535 : Chain :=
  ⟨⟨8758441810, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8758441810 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 7602965 (mod 8388608): B = 8758615762 (mod 9663676416), clock 30, endpoint 351136262 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨8758615762, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8758615762 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 7602981 (mod 8388608): B = 8758634194 (mod 9663676416), clock 30, endpoint 117045668 + 129140163 z. -/
def route537 : Chain :=
  ⟨⟨8758634194, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8758634194 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 7603079 (mod 8388608): B = 8758747090 (mod 9663676416), clock 30, endpoint 351141527 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨8758747090, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8758747090 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 7603256 (mod 8388608): B = 8758950994 (mod 9663676416), clock 30, endpoint 1053449102 + 1162261467 z. -/
def route539 : Chain :=
  ⟨⟨8758950994, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8758950994 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 7603429 (mod 8388608): B = 8759150290 (mod 9663676416), clock 30, endpoint 351157691 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨8759150290, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8759150290 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 7604017 (mod 8388608): B = 8759827666 (mod 9663676416), clock 30, endpoint 117061616 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨8759827666, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8759827666 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 7604376 (mod 8388608): B = 8760241234 (mod 9663676416), clock 30, endpoint 9482438522 + 10460353203 z. -/
def route542 : Chain :=
  ⟨⟨8760241234, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8760241234 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 7604435 (mod 8388608): B = 8760309202 (mod 9663676416), clock 30, endpoint 117068051 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨8760309202, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8760309202 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 7604645 (mod 8388608): B = 8760551122 (mod 9663676416), clock 30, endpoint 351213851 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨8760551122, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8760551122 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 7604647 (mod 8388608): B = 8760553426 (mod 9663676416), clock 30, endpoint 1053641828 + 1162261467 z. -/
def route545 : Chain :=
  ⟨⟨8760553426, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8760553426 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 7604677 (mod 8388608): B = 8760587986 (mod 9663676416), clock 30, endpoint 117071777 + 129140163 z. -/
def route546 : Chain :=
  ⟨⟨8760587986, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8760587986 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 7605022 (mod 8388608): B = 8760985426 (mod 9663676416), clock 30, endpoint 9483244067 + 10460353203 z. -/
def route547 : Chain :=
  ⟨⟨8760985426, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8760985426 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 7605255 (mod 8388608): B = 8761253842 (mod 9663676416), clock 30, endpoint 1053726068 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨8761253842, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8761253842 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 7605271 (mod 8388608): B = 8761272274 (mod 9663676416), clock 30, endpoint 117080921 + 129140163 z. -/
def route549 : Chain :=
  ⟨⟨8761272274, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8761272274 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 7605499 (mod 8388608): B = 8761534930 (mod 9663676416), clock 30, endpoint 117084431 + 129140163 z. -/
def route550 : Chain :=
  ⟨⟨8761534930, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8761534930 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 7606162 (mod 8388608): B = 8762298706 (mod 9663676416), clock 30, endpoint 1053851735 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨8762298706, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8762298706 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 7606477 (mod 8388608): B = 8762661586 (mod 9663676416), clock 30, endpoint 351298460 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨8762661586, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8762661586 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 7606487 (mod 8388608): B = 8762673106 (mod 9663676416), clock 30, endpoint 117099641 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨8762673106, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8762673106 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 7606867 (mod 8388608): B = 8763110866 (mod 9663676416), clock 30, endpoint 117105491 + 129140163 z. -/
def route554 : Chain :=
  ⟨⟨8763110866, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8763110866 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 7607145 (mod 8388608): B = 8763431122 (mod 9663676416), clock 30, endpoint 1053987932 + 1162261467 z. -/
def route555 : Chain :=
  ⟨⟨8763431122, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8763431122 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 7607207 (mod 8388608): B = 8763502546 (mod 9663676416), clock 30, endpoint 3161989568 + 3486784401 z. -/
def route556 : Chain :=
  ⟨⟨8763502546, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8763502546 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 7607710 (mod 8388608): B = 8764082002 (mod 9663676416), clock 30, endpoint 1054066214 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨8764082002, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8764082002 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 7607830 (mod 8388608): B = 8764220242 (mod 9663676416), clock 30, endpoint 351360947 + 387420489 z. -/
def route558 : Chain :=
  ⟨⟨8764220242, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8764220242 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 7607922 (mod 8388608): B = 8764326226 (mod 9663676416), clock 30, endpoint 1054095587 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨8764326226, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8764326226 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 7607931 (mod 8388608): B = 8764336594 (mod 9663676416), clock 30, endpoint 117121871 + 129140163 z. -/
def route560 : Chain :=
  ⟨⟨8764336594, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8764336594 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 7607938 (mod 8388608): B = 8764344658 (mod 9663676416), clock 30, endpoint 1054097804 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨8764344658, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8764344658 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 7608121 (mod 8388608): B = 8764555474 (mod 9663676416), clock 30, endpoint 117124796 + 129140163 z. -/
def route562 : Chain :=
  ⟨⟨8764555474, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8764555474 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 7608650 (mod 8388608): B = 8765164882 (mod 9663676416), clock 30, endpoint 1054196453 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨8765164882, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8765164882 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 7608930 (mod 8388608): B = 8765487442 (mod 9663676416), clock 30, endpoint 3162705743 + 3486784401 z. -/
def route564 : Chain :=
  ⟨⟨8765487442, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8765487442 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 7609198 (mod 8388608): B = 8765796178 (mod 9663676416), clock 30, endpoint 351424127 + 387420489 z. -/
def route565 : Chain :=
  ⟨⟨8765796178, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8765796178 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 7609454 (mod 8388608): B = 8766091090 (mod 9663676416), clock 30, endpoint 9488770640 + 10460353203 z. -/
def route566 : Chain :=
  ⟨⟨8766091090, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8766091090 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 7609806 (mod 8388608): B = 8766496594 (mod 9663676416), clock 30, endpoint 351452207 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨8766496594, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8766496594 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 7609886 (mod 8388608): B = 8766588754 (mod 9663676416), clock 30, endpoint 1054367705 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨8766588754, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8766588754 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 7610110 (mod 8388608): B = 8766846802 (mod 9663676416), clock 30, endpoint 351466247 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨8766846802, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8766846802 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 7610407 (mod 8388608): B = 8767188946 (mod 9663676416), clock 30, endpoint 3163319669 + 3486784401 z. -/
def route570 : Chain :=
  ⟨⟨8767188946, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8767188946 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 7610483 (mod 8388608): B = 8767276498 (mod 9663676416), clock 30, endpoint 3163351259 + 3486784401 z. -/
def route571 : Chain :=
  ⟨⟨8767276498, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8767276498 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 7610712 (mod 8388608): B = 8767540306 (mod 9663676416), clock 30, endpoint 117164684 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨8767540306, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8767540306 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 7610718 (mod 8388608): B = 8767547218 (mod 9663676416), clock 30, endpoint 351494327 + 387420489 z. -/
def route573 : Chain :=
  ⟨⟨8767547218, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8767547218 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 7611382 (mod 8388608): B = 8768312146 (mod 9663676416), clock 30, endpoint 117174998 + 129140163 z. -/
def route574 : Chain :=
  ⟨⟨8768312146, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8768312146 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 7611571 (mod 8388608): B = 8768529874 (mod 9663676416), clock 30, endpoint 1054601165 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨8768529874, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8768529874 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 7612066 (mod 8388608): B = 8769100114 (mod 9663676416), clock 30, endpoint 117185528 + 129140163 z. -/
def route576 : Chain :=
  ⟨⟨8769100114, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8769100114 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 7612202 (mod 8388608): B = 8769256786 (mod 9663676416), clock 30, endpoint 1054688591 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨8769256786, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8769256786 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 7612508 (mod 8388608): B = 8769609298 (mod 9663676416), clock 30, endpoint 1054730990 + 1162261467 z. -/
def route578 : Chain :=
  ⟨⟨8769609298, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8769609298 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 7612600 (mod 8388608): B = 8769715282 (mod 9663676416), clock 30, endpoint 3164231204 + 3486784401 z. -/
def route579 : Chain :=
  ⟨⟨8769715282, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8769715282 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 7612680 (mod 8388608): B = 8769807442 (mod 9663676416), clock 30, endpoint 1054754819 + 1162261467 z. -/
def route580 : Chain :=
  ⟨⟨8769807442, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8769807442 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 7612810 (mod 8388608): B = 8769957202 (mod 9663676416), clock 30, endpoint 1054772831 + 1162261467 z. -/
def route581 : Chain :=
  ⟨⟨8769957202, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8769957202 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 7612886 (mod 8388608): B = 8770044754 (mod 9663676416), clock 30, endpoint 1054783361 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨8770044754, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8770044754 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 7613438 (mod 8388608): B = 8770680658 (mod 9663676416), clock 30, endpoint 3164579525 + 3486784401 z. -/
def route583 : Chain :=
  ⟨⟨8770680658, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8770680658 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 7613494 (mod 8388608): B = 8770745170 (mod 9663676416), clock 30, endpoint 1054867601 + 1162261467 z. -/
def route584 : Chain :=
  ⟨⟨8770745170, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8770745170 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 7613655 (mod 8388608): B = 8770930642 (mod 9663676416), clock 30, endpoint 3164669723 + 3486784401 z. -/
def route585 : Chain :=
  ⟨⟨8770930642, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8770930642 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 7613990 (mod 8388608): B = 8771316562 (mod 9663676416), clock 30, endpoint 1054936325 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨8771316562, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8771316562 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 7614030 (mod 8388608): B = 8771362642 (mod 9663676416), clock 30, endpoint 3164825594 + 3486784401 z. -/
def route587 : Chain :=
  ⟨⟨8771362642, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8771362642 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 7614075 (mod 8388608): B = 8771414482 (mod 9663676416), clock 30, endpoint 351649370 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨8771414482, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8771414482 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 7614258 (mod 8388608): B = 8771625298 (mod 9663676416), clock 30, endpoint 3164920364 + 3486784401 z. -/
def route589 : Chain :=
  ⟨⟨8771625298, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8771625298 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 7614358 (mod 8388608): B = 8771740498 (mod 9663676416), clock 30, endpoint 1054987310 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨8771740498, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8771740498 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 7614384 (mod 8388608): B = 8771770450 (mod 9663676416), clock 30, endpoint 117221213 + 129140163 z. -/
def route591 : Chain :=
  ⟨⟨8771770450, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8771770450 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 7614562 (mod 8388608): B = 8771975506 (mod 9663676416), clock 30, endpoint 3165046724 + 3486784401 z. -/
def route592 : Chain :=
  ⟨⟨8771975506, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8771975506 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 7614610 (mod 8388608): B = 8772030802 (mod 9663676416), clock 30, endpoint 3165066677 + 3486784401 z. -/
def route593 : Chain :=
  ⟨⟨8772030802, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8772030802 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 7614872 (mod 8388608): B = 8772332626 (mod 9663676416), clock 30, endpoint 3165175577 + 3486784401 z. -/
def route594 : Chain :=
  ⟨⟨8772332626, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8772332626 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 7614959 (mod 8388608): B = 8772432850 (mod 9663676416), clock 30, endpoint 3165211748 + 3486784401 z. -/
def route595 : Chain :=
  ⟨⟨8772432850, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8772432850 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 7615491 (mod 8388608): B = 8773045714 (mod 9663676416), clock 30, endpoint 351714764 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨8773045714, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8773045714 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 7615536 (mod 8388608): B = 8773097554 (mod 9663676416), clock 30, endpoint 351716843 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨8773097554, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8773097554 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 7615959 (mod 8388608): B = 8773584850 (mod 9663676416), clock 30, endpoint 1055209133 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨8773584850, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8773584850 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 7616277 (mod 8388608): B = 8773951186 (mod 9663676416), clock 30, endpoint 1055253197 + 1162261467 z. -/
def route599 : Chain :=
  ⟨⟨8773951186, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8773951186 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 7616517 (mod 8388608): B = 8774227666 (mod 9663676416), clock 30, endpoint 351762149 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨8774227666, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8774227666 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 7616745 (mod 8388608): B = 8774490322 (mod 9663676416), clock 30, endpoint 351772679 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨8774490322, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8774490322 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 7617186 (mod 8388608): B = 8774998354 (mod 9663676416), clock 30, endpoint 351793046 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨8774998354, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8774998354 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 7617236 (mod 8388608): B = 8775055954 (mod 9663676416), clock 30, endpoint 1055386064 + 1162261467 z. -/
def route603 : Chain :=
  ⟨⟨8775055954, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8775055954 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 7617239 (mod 8388608): B = 8775059410 (mod 9663676416), clock 30, endpoint 351795494 + 387420489 z. -/
def route604 : Chain :=
  ⟨⟨8775059410, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8775059410 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 7617669 (mod 8388608): B = 8775554770 (mod 9663676416), clock 30, endpoint 1055446058 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨8775554770, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8775554770 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 7617918 (mod 8388608): B = 8775841618 (mod 9663676416), clock 30, endpoint 117275618 + 129140163 z. -/
def route606 : Chain :=
  ⟨⟨8775841618, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8775841618 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 7618501 (mod 8388608): B = 8776513234 (mod 9663676416), clock 30, endpoint 351853778 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨8776513234, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8776513234 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 7618898 (mod 8388608): B = 8776970578 (mod 9663676416), clock 30, endpoint 1055616338 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨8776970578, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8776970578 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 7618919 (mod 8388608): B = 8776994770 (mod 9663676416), clock 30, endpoint 351873083 + 387420489 z. -/
def route609 : Chain :=
  ⟨⟨8776994770, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8776994770 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 7618942 (mod 8388608): B = 8777021266 (mod 9663676416), clock 30, endpoint 3166867307 + 3486784401 z. -/
def route610 : Chain :=
  ⟨⟨8777021266, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8777021266 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 7619223 (mod 8388608): B = 8777344978 (mod 9663676416), clock 30, endpoint 351887123 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨8777344978, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8777344978 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 7619326 (mod 8388608): B = 8777463634 (mod 9663676416), clock 30, endpoint 1055675639 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨8777463634, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8777463634 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 7619461 (mod 8388608): B = 8777619154 (mod 9663676416), clock 30, endpoint 39099791 + 43046721 z. -/
def route613 : Chain :=
  ⟨⟨8777619154, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8777619154 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 7619587 (mod 8388608): B = 8777764306 (mod 9663676416), clock 30, endpoint 1055711801 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨8777764306, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8777764306 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 7619603 (mod 8388608): B = 8777782738 (mod 9663676416), clock 30, endpoint 351904673 + 387420489 z. -/
def route615 : Chain :=
  ⟨⟨8777782738, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8777782738 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 7620484 (mod 8388608): B = 8778797650 (mod 9663676416), clock 30, endpoint 1055836082 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨8778797650, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8778797650 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 7620767 (mod 8388608): B = 8779123666 (mod 9663676416), clock 30, endpoint 1055875292 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨8779123666, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8779123666 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 7622319 (mod 8388608): B = 8780911570 (mod 9663676416), clock 30, endpoint 117343370 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨8780911570, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8780911570 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 7622471 (mod 8388608): B = 8781086674 (mod 9663676416), clock 30, endpoint 117345710 + 129140163 z. -/
def route619 : Chain :=
  ⟨⟨8781086674, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8781086674 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 7622483 (mod 8388608): B = 8781100498 (mod 9663676416), clock 30, endpoint 352037684 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨8781100498, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8781100498 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 7622725 (mod 8388608): B = 8781379282 (mod 9663676416), clock 30, endpoint 352048862 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨8781379282, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8781379282 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 7623122 (mod 8388608): B = 8781836626 (mod 9663676416), clock 30, endpoint 352067195 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨8781836626, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8781836626 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 7623314 (mod 8388608): B = 8782057810 (mod 9663676416), clock 30, endpoint 1056228185 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨8782057810, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8782057810 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 7623818 (mod 8388608): B = 8782638418 (mod 9663676416), clock 30, endpoint 1056298016 + 1162261467 z. -/
def route624 : Chain :=
  ⟨⟨8782638418, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8782638418 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 7624566 (mod 8388608): B = 8783500114 (mod 9663676416), clock 30, endpoint 352133885 + 387420489 z. -/
def route625 : Chain :=
  ⟨⟨8783500114, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8783500114 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 7624616 (mod 8388608): B = 8783557714 (mod 9663676416), clock 30, endpoint 1056408581 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨8783557714, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8783557714 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 7624726 (mod 8388608): B = 8783684434 (mod 9663676416), clock 30, endpoint 352141274 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨8783684434, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8783684434 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 7624870 (mod 8388608): B = 8783850322 (mod 9663676416), clock 30, endpoint 352147925 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨8783850322, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8783850322 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 7624958 (mod 8388608): B = 8783951698 (mod 9663676416), clock 30, endpoint 1056455966 + 1162261467 z. -/
def route629 : Chain :=
  ⟨⟨8783951698, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8783951698 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 7625030 (mod 8388608): B = 8784034642 (mod 9663676416), clock 30, endpoint 352155314 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨8784034642, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8784034642 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 7625144 (mod 8388608): B = 8784165970 (mod 9663676416), clock 30, endpoint 352160579 + 387420489 z. -/
def route631 : Chain :=
  ⟨⟨8784165970, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8784165970 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 7625528 (mod 8388608): B = 8784608338 (mod 9663676416), clock 30, endpoint 1056534941 + 1162261467 z. -/
def route632 : Chain :=
  ⟨⟨8784608338, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8784608338 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 7625779 (mod 8388608): B = 8784897490 (mod 9663676416), clock 30, endpoint 1056569717 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨8784897490, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8784897490 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 7626007 (mod 8388608): B = 8785160146 (mod 9663676416), clock 30, endpoint 1056601307 + 1162261467 z. -/
def route634 : Chain :=
  ⟨⟨8785160146, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8785160146 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 7626546 (mod 8388608): B = 8785781074 (mod 9663676416), clock 30, endpoint 1056675986 + 1162261467 z. -/
def route635 : Chain :=
  ⟨⟨8785781074, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8785781074 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 7627146 (mod 8388608): B = 8786472274 (mod 9663676416), clock 30, endpoint 3170277353 + 3486784401 z. -/
def route636 : Chain :=
  ⟨⟨8786472274, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8786472274 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 7627273 (mod 8388608): B = 8786618578 (mod 9663676416), clock 30, endpoint 1056776714 + 1162261467 z. -/
def route637 : Chain :=
  ⟨⟨8786618578, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8786618578 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 7627358 (mod 8388608): B = 8786716498 (mod 9663676416), clock 30, endpoint 3170365472 + 3486784401 z. -/
def route638 : Chain :=
  ⟨⟨8786716498, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8786716498 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 7627641 (mod 8388608): B = 8787042514 (mod 9663676416), clock 30, endpoint 13047257 + 14348907 z. -/
def route639 : Chain :=
  ⟨⟨8787042514, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8787042514 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 7627816 (mod 8388608): B = 8787244114 (mod 9663676416), clock 30, endpoint 1056851948 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨8787244114, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8787244114 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 7628224 (mod 8388608): B = 8787714130 (mod 9663676416), clock 30, endpoint 1056908477 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨8787714130, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8787714130 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 7628387 (mod 8388608): B = 8787901906 (mod 9663676416), clock 30, endpoint 352310354 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨8787901906, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8787901906 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 7628739 (mod 8388608): B = 8788307410 (mod 9663676416), clock 30, endpoint 3170939501 + 3486784401 z. -/
def route643 : Chain :=
  ⟨⟨8788307410, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8788307410 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 7628756 (mod 8388608): B = 8788326994 (mod 9663676416), clock 30, endpoint 1056982187 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨8788326994, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8788326994 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 7628890 (mod 8388608): B = 8788481362 (mod 9663676416), clock 30, endpoint 3171002258 + 3486784401 z. -/
def route645 : Chain :=
  ⟨⟨8788481362, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8788481362 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 7628914 (mod 8388608): B = 8788509010 (mod 9663676416), clock 30, endpoint 352334693 + 387420489 z. -/
def route646 : Chain :=
  ⟨⟨8788509010, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8788509010 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 7629270 (mod 8388608): B = 8788919122 (mod 9663676416), clock 30, endpoint 3171160208 + 3486784401 z. -/
def route647 : Chain :=
  ⟨⟨8788919122, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8788919122 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 7630406 (mod 8388608): B = 8790227794 (mod 9663676416), clock 30, endpoint 117467867 + 129140163 z. -/
def route648 : Chain :=
  ⟨⟨8790227794, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8790227794 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 7630966 (mod 8388608): B = 8790872914 (mod 9663676416), clock 30, endpoint 352429463 + 387420489 z. -/
def route649 : Chain :=
  ⟨⟨8790872914, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8790872914 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 7631014 (mod 8388608): B = 8790928210 (mod 9663676416), clock 30, endpoint 117477227 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨8790928210, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8790928210 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 7631125 (mod 8388608): B = 8791056082 (mod 9663676416), clock 30, endpoint 117478937 + 129140163 z. -/
def route651 : Chain :=
  ⟨⟨8791056082, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8791056082 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 7631423 (mod 8388608): B = 8791399378 (mod 9663676416), clock 30, endpoint 1057351706 + 1162261467 z. -/
def route652 : Chain :=
  ⟨⟨8791399378, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8791399378 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 7631698 (mod 8388608): B = 8791716178 (mod 9663676416), clock 30, endpoint 117487757 + 129140163 z. -/
def route653 : Chain :=
  ⟨⟨8791716178, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8791716178 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 7631790 (mod 8388608): B = 8791822162 (mod 9663676416), clock 30, endpoint 3172207664 + 3486784401 z. -/
def route654 : Chain :=
  ⟨⟨8791822162, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8791822162 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 7632007 (mod 8388608): B = 8792072146 (mod 9663676416), clock 30, endpoint 352477541 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨8792072146, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8792072146 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 7632136 (mod 8388608): B = 8792220754 (mod 9663676416), clock 30, endpoint 3172351481 + 3486784401 z. -/
def route656 : Chain :=
  ⟨⟨8792220754, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8792220754 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 7632319 (mod 8388608): B = 8792431570 (mod 9663676416), clock 30, endpoint 352491950 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨8792431570, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8792431570 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 7632433 (mod 8388608): B = 8792562898 (mod 9663676416), clock 30, endpoint 352497215 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨8792562898, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8792562898 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 7632629 (mod 8388608): B = 8792788690 (mod 9663676416), clock 30, endpoint 352506269 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨8792788690, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8792788690 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 7632817 (mod 8388608): B = 8793005266 (mod 9663676416), clock 30, endpoint 1057544849 + 1162261467 z. -/
def route660 : Chain :=
  ⟨⟨8793005266, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8793005266 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 7633009 (mod 8388608): B = 8793226450 (mod 9663676416), clock 30, endpoint 1057571450 + 1162261467 z. -/
def route661 : Chain :=
  ⟨⟨8793226450, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8793226450 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 7633071 (mod 8388608): B = 8793297874 (mod 9663676416), clock 30, endpoint 352526681 + 387420489 z. -/
def route662 : Chain :=
  ⟨⟨8793297874, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8793297874 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 7633155 (mod 8388608): B = 8793394642 (mod 9663676416), clock 30, endpoint 352530560 + 387420489 z. -/
def route663 : Chain :=
  ⟨⟨8793394642, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8793394642 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 7633159 (mod 8388608): B = 8793399250 (mod 9663676416), clock 30, endpoint 1057592234 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨8793399250, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8793399250 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 7633343 (mod 8388608): B = 8793611218 (mod 9663676416), clock 30, endpoint 3172853180 + 3486784401 z. -/
def route665 : Chain :=
  ⟨⟨8793611218, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8793611218 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 7633351 (mod 8388608): B = 8793620434 (mod 9663676416), clock 30, endpoint 1057618835 + 1162261467 z. -/
def route666 : Chain :=
  ⟨⟨8793620434, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8793620434 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 7633410 (mod 8388608): B = 8793688402 (mod 9663676416), clock 30, endpoint 1057627010 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨8793688402, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8793688402 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 7633535 (mod 8388608): B = 8793832402 (mod 9663676416), clock 30, endpoint 352548110 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨8793832402, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8793832402 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 7634267 (mod 8388608): B = 8794675666 (mod 9663676416), clock 30, endpoint 39175769 + 43046721 z. -/
def route669 : Chain :=
  ⟨⟨8794675666, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8794675666 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 7634578 (mod 8388608): B = 8795033938 (mod 9663676416), clock 30, endpoint 1057788839 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨8795033938, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8795033938 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 7634730 (mod 8388608): B = 8795209042 (mod 9663676416), clock 30, endpoint 1057809899 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨8795209042, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8795209042 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 7635173 (mod 8388608): B = 8795719378 (mod 9663676416), clock 30, endpoint 1057871279 + 1162261467 z. -/
def route672 : Chain :=
  ⟨⟨8795719378, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8795719378 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 7635192 (mod 8388608): B = 8795741266 (mod 9663676416), clock 30, endpoint 352624637 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨8795741266, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8795741266 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 7636005 (mod 8388608): B = 8796677842 (mod 9663676416), clock 30, endpoint 39184688 + 43046721 z. -/
def route674 : Chain :=
  ⟨⟨8796677842, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8796677842 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 7637047 (mod 8388608): B = 8797878226 (mod 9663676416), clock 30, endpoint 28569534968 + 31381059609 z. -/
def route675 : Chain :=
  ⟨⟨8797878226, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8797878226 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 7637139 (mod 8388608): B = 8797984210 (mod 9663676416), clock 30, endpoint 117571520 + 129140163 z. -/
def route676 : Chain :=
  ⟨⟨8797984210, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8797984210 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 7637189 (mod 8388608): B = 8798041810 (mod 9663676416), clock 30, endpoint 352716869 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨8798041810, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8798041810 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 7637225 (mod 8388608): B = 8798083282 (mod 9663676416), clock 30, endpoint 1058155589 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨8798083282, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8798083282 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 7637573 (mod 8388608): B = 8798484178 (mod 9663676416), clock 30, endpoint 39192734 + 43046721 z. -/
def route679 : Chain :=
  ⟨⟨8798484178, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8798484178 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 7637631 (mod 8388608): B = 8798550994 (mod 9663676416), clock 30, endpoint 352737281 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨8798550994, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8798550994 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 7637745 (mod 8388608): B = 8798682322 (mod 9663676416), clock 30, endpoint 352742546 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨8798682322, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8798682322 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 7638035 (mod 8388608): B = 8799016402 (mod 9663676416), clock 30, endpoint 3174803444 + 3486784401 z. -/
def route682 : Chain :=
  ⟨⟨8799016402, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8799016402 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 7638125 (mod 8388608): B = 8799120082 (mod 9663676416), clock 30, endpoint 352760096 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨8799120082, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8799120082 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 7638179 (mod 8388608): B = 8799182290 (mod 9663676416), clock 30, endpoint 352762589 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨8799182290, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8799182290 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 7638371 (mod 8388608): B = 8799403474 (mod 9663676416), clock 30, endpoint 39196829 + 43046721 z. -/
def route685 : Chain :=
  ⟨⟨8799403474, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8799403474 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 7638399 (mod 8388608): B = 8799435730 (mod 9663676416), clock 30, endpoint 39196973 + 43046721 z. -/
def route686 : Chain :=
  ⟨⟨8799435730, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8799435730 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 7638429 (mod 8388608): B = 8799470290 (mod 9663676416), clock 30, endpoint 352774136 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨8799470290, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8799470290 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 7638928 (mod 8388608): B = 8800045138 (mod 9663676416), clock 30, endpoint 9525523880 + 10460353203 z. -/
def route688 : Chain :=
  ⟨⟨8800045138, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8800045138 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 7639374 (mod 8388608): B = 8800558930 (mod 9663676416), clock 30, endpoint 1058453336 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨8800558930, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8800558930 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 7639395 (mod 8388608): B = 8800583122 (mod 9663676416), clock 30, endpoint 352818749 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨8800583122, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8800583122 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 7639410 (mod 8388608): B = 8800600402 (mod 9663676416), clock 30, endpoint 352819442 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨8800600402, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8800600402 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 7639698 (mod 8388608): B = 8800932178 (mod 9663676416), clock 30, endpoint 3175494680 + 3486784401 z. -/
def route692 : Chain :=
  ⟨⟨8800932178, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8800932178 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 7639874 (mod 8388608): B = 8801134930 (mod 9663676416), clock 30, endpoint 352840871 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨8801134930, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8801134930 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 7640018 (mod 8388608): B = 8801300818 (mod 9663676416), clock 30, endpoint 352847522 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨8801300818, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8801300818 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 7640102 (mod 8388608): B = 8801397586 (mod 9663676416), clock 30, endpoint 352851401 + 387420489 z. -/
def route695 : Chain :=
  ⟨⟨8801397586, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8801397586 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 7640702 (mod 8388608): B = 8802088786 (mod 9663676416), clock 30, endpoint 352879112 + 387420489 z. -/
def route696 : Chain :=
  ⟨⟨8802088786, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802088786 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 7640709 (mod 8388608): B = 8802096850 (mod 9663676416), clock 30, endpoint 352879436 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨8802096850, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802096850 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 7640790 (mod 8388608): B = 8802190162 (mod 9663676416), clock 30, endpoint 1058649527 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨8802190162, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802190162 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 7640809 (mod 8388608): B = 8802212050 (mod 9663676416), clock 30, endpoint 3175956479 + 3486784401 z. -/
def route699 : Chain :=
  ⟨⟨8802212050, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802212050 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 7640823 (mod 8388608): B = 8802228178 (mod 9663676416), clock 30, endpoint 352884701 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨8802228178, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802228178 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 7641090 (mod 8388608): B = 8802535762 (mod 9663676416), clock 30, endpoint 352897031 + 387420489 z. -/
def route701 : Chain :=
  ⟨⟨8802535762, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802535762 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 7641151 (mod 8388608): B = 8802606034 (mod 9663676416), clock 30, endpoint 3176098634 + 3486784401 z. -/
def route702 : Chain :=
  ⟨⟨8802606034, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802606034 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 7641226 (mod 8388608): B = 8802692434 (mod 9663676416), clock 30, endpoint 1058709935 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨8802692434, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802692434 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 7641246 (mod 8388608): B = 8802715474 (mod 9663676416), clock 30, endpoint 1058712707 + 1162261467 z. -/
def route704 : Chain :=
  ⟨⟨8802715474, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802715474 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 7641459 (mod 8388608): B = 8802960850 (mod 9663676416), clock 30, endpoint 1058742218 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨8802960850, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802960850 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 7641464 (mod 8388608): B = 8802966610 (mod 9663676416), clock 30, endpoint 117638102 + 129140163 z. -/
def route706 : Chain :=
  ⟨⟨8802966610, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802966610 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 7642127 (mod 8388608): B = 8803730386 (mod 9663676416), clock 30, endpoint 1058834774 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨8803730386, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8803730386 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 7642191 (mod 8388608): B = 8803804114 (mod 9663676416), clock 30, endpoint 352947881 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨8803804114, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8803804114 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 7642519 (mod 8388608): B = 8804181970 (mod 9663676416), clock 30, endpoint 3176667254 + 3486784401 z. -/
def route709 : Chain :=
  ⟨⟨8804181970, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8804181970 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 7642606 (mod 8388608): B = 8804282194 (mod 9663676416), clock 30, endpoint 1058901137 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨8804282194, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8804282194 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 7643374 (mod 8388608): B = 8805166930 (mod 9663676416), clock 30, endpoint 1059007547 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨8805166930, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8805166930 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 7643740 (mod 8388608): B = 8805588562 (mod 9663676416), clock 30, endpoint 353019419 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨8805588562, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8805588562 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 7643996 (mod 8388608): B = 8805883474 (mod 9663676416), clock 30, endpoint 117677081 + 129140163 z. -/
def route713 : Chain :=
  ⟨⟨8805883474, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8805883474 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 7644072 (mod 8388608): B = 8805971026 (mod 9663676416), clock 30, endpoint 117678251 + 129140163 z. -/
def route714 : Chain :=
  ⟨⟨8805971026, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8805971026 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 7644246 (mod 8388608): B = 8806171474 (mod 9663676416), clock 30, endpoint 1059128363 + 1162261467 z. -/
def route715 : Chain :=
  ⟨⟨8806171474, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8806171474 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 7644360 (mod 8388608): B = 8806302802 (mod 9663676416), clock 30, endpoint 1059144158 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨8806302802, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8806302802 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 7644792 (mod 8388608): B = 8806800466 (mod 9663676416), clock 30, endpoint 28598508344 + 31381059609 z. -/
def route717 : Chain :=
  ⟨⟨8806800466, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8806800466 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 7646008 (mod 8388608): B = 8808201298 (mod 9663676416), clock 30, endpoint 3178117478 + 3486784401 z. -/
def route718 : Chain :=
  ⟨⟨8808201298, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8808201298 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 7646568 (mod 8388608): B = 8808846418 (mod 9663676416), clock 30, endpoint 3178350245 + 3486784401 z. -/
def route719 : Chain :=
  ⟨⟨8808846418, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8808846418 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 7647086 (mod 8388608): B = 8809443154 (mod 9663676416), clock 30, endpoint 353173952 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨8809443154, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8809443154 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 7647877 (mod 8388608): B = 8810354386 (mod 9663676416), clock 30, endpoint 353210483 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨8810354386, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8810354386 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 7648504 (mod 8388608): B = 8811076690 (mod 9663676416), clock 30, endpoint 1059718322 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨8811076690, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8811076690 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 7648547 (mod 8388608): B = 8811126226 (mod 9663676416), clock 30, endpoint 1059724277 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨8811126226, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8811126226 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 7648835 (mod 8388608): B = 8811458002 (mod 9663676416), clock 30, endpoint 353254727 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨8811458002, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8811458002 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 7648991 (mod 8388608): B = 8811637714 (mod 9663676416), clock 30, endpoint 1059785795 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨8811637714, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8811637714 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 7649090 (mod 8388608): B = 8811751762 (mod 9663676416), clock 30, endpoint 1059799511 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨8811751762, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8811751762 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 7649253 (mod 8388608): B = 8811939538 (mod 9663676416), clock 30, endpoint 353274032 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨8811939538, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8811939538 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 7649329 (mod 8388608): B = 8812027090 (mod 9663676416), clock 30, endpoint 353277542 + 387420489 z. -/
def route728 : Chain :=
  ⟨⟨8812027090, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8812027090 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 7649769 (mod 8388608): B = 8812533970 (mod 9663676416), clock 30, endpoint 1059893588 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨8812533970, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8812533970 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 7649893 (mod 8388608): B = 8812676818 (mod 9663676416), clock 30, endpoint 117767864 + 129140163 z. -/
def route730 : Chain :=
  ⟨⟨8812676818, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8812676818 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 7649903 (mod 8388608): B = 8812688338 (mod 9663676416), clock 30, endpoint 1059912155 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨8812688338, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8812688338 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 7650074 (mod 8388608): B = 8812885330 (mod 9663676416), clock 30, endpoint 353311949 + 387420489 z. -/
def route732 : Chain :=
  ⟨⟨8812885330, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8812885330 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 7650359 (mod 8388608): B = 8813213650 (mod 9663676416), clock 30, endpoint 1059975335 + 1162261467 z. -/
def route733 : Chain :=
  ⟨⟨8813213650, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8813213650 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 7650583 (mod 8388608): B = 8813471698 (mod 9663676416), clock 30, endpoint 353335457 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨8813471698, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8813471698 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 7650643 (mod 8388608): B = 8813540818 (mod 9663676416), clock 30, endpoint 1060014683 + 1162261467 z. -/
def route735 : Chain :=
  ⟨⟨8813540818, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8813540818 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 7650904 (mod 8388608): B = 8813841490 (mod 9663676416), clock 30, endpoint 1060050845 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨8813841490, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8813841490 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 7651323 (mod 8388608): B = 8814324178 (mod 9663676416), clock 30, endpoint 117789878 + 129140163 z. -/
def route737 : Chain :=
  ⟨⟨8814324178, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8814324178 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 7651366 (mod 8388608): B = 8814373714 (mod 9663676416), clock 30, endpoint 353371619 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨8814373714, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8814373714 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 7651986 (mod 8388608): B = 8815087954 (mod 9663676416), clock 30, endpoint 9541806824 + 10460353203 z. -/
def route739 : Chain :=
  ⟨⟨8815087954, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8815087954 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 7653121 (mod 8388608): B = 8816395474 (mod 9663676416), clock 30, endpoint 353452673 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨8816395474, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8816395474 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 7653223 (mod 8388608): B = 8816512978 (mod 9663676416), clock 30, endpoint 117819128 + 129140163 z. -/
def route741 : Chain :=
  ⟨⟨8816512978, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8816512978 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 7653337 (mod 8388608): B = 8816644306 (mod 9663676416), clock 30, endpoint 117820883 + 129140163 z. -/
def route742 : Chain :=
  ⟨⟨8816644306, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8816644306 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 7653653 (mod 8388608): B = 8817008338 (mod 9663676416), clock 30, endpoint 353477243 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨8817008338, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8817008338 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 7653678 (mod 8388608): B = 8817037138 (mod 9663676416), clock 30, endpoint 3181305566 + 3486784401 z. -/
def route744 : Chain :=
  ⟨⟨8817037138, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8817037138 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 7654641 (mod 8388608): B = 8818146514 (mod 9663676416), clock 30, endpoint 1060568615 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨8818146514, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8818146514 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 7654655 (mod 8388608): B = 8818162642 (mod 9663676416), clock 30, endpoint 3181711664 + 3486784401 z. -/
def route746 : Chain :=
  ⟨⟨8818162642, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8818162642 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 7655668 (mod 8388608): B = 8819329618 (mod 9663676416), clock 30, endpoint 353570303 + 387420489 z. -/
def route747 : Chain :=
  ⟨⟨8819329618, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8819329618 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 7655988 (mod 8388608): B = 8819698258 (mod 9663676416), clock 30, endpoint 1060755245 + 1162261467 z. -/
def route748 : Chain :=
  ⟨⟨8819698258, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8819698258 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 7656035 (mod 8388608): B = 8819752402 (mod 9663676416), clock 30, endpoint 117862418 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨8819752402, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8819752402 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 7656071 (mod 8388608): B = 8819793874 (mod 9663676416), clock 30, endpoint 3182300237 + 3486784401 z. -/
def route750 : Chain :=
  ⟨⟨8819793874, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8819793874 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 7656102 (mod 8388608): B = 8819829586 (mod 9663676416), clock 30, endpoint 1060771040 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨8819829586, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8819829586 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 7656242 (mod 8388608): B = 8819990866 (mod 9663676416), clock 30, endpoint 1060790438 + 1162261467 z. -/
def route752 : Chain :=
  ⟨⟨8819990866, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8819990866 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 7656578 (mod 8388608): B = 8820377938 (mod 9663676416), clock 30, endpoint 3182510972 + 3486784401 z. -/
def route753 : Chain :=
  ⟨⟨8820377938, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8820377938 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 7656818 (mod 8388608): B = 8820654418 (mod 9663676416), clock 30, endpoint 39291491 + 43046721 z. -/
def route754 : Chain :=
  ⟨⟨8820654418, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8820654418 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 7656871 (mod 8388608): B = 8820715474 (mod 9663676416), clock 30, endpoint 117875288 + 129140163 z. -/
def route755 : Chain :=
  ⟨⟨8820715474, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8820715474 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 7657063 (mod 8388608): B = 8820936658 (mod 9663676416), clock 30, endpoint 1060904189 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨8820936658, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8820936658 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 7657690 (mod 8388608): B = 8821658962 (mod 9663676416), clock 30, endpoint 3182973182 + 3486784401 z. -/
def route757 : Chain :=
  ⟨⟨8821658962, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8821658962 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 7657742 (mod 8388608): B = 8821718866 (mod 9663676416), clock 30, endpoint 1060998266 + 1162261467 z. -/
def route758 : Chain :=
  ⟨⟨8821718866, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8821718866 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 7657823 (mod 8388608): B = 8821812178 (mod 9663676416), clock 30, endpoint 1061009489 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨8821812178, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8821812178 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 7657880 (mod 8388608): B = 8821877842 (mod 9663676416), clock 30, endpoint 3183052157 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨8821877842, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8821877842 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 7657986 (mod 8388608): B = 8821999954 (mod 9663676416), clock 30, endpoint 353677358 + 387420489 z. -/
def route761 : Chain :=
  ⟨⟨8821999954, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8821999954 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 7658089 (mod 8388608): B = 8822118610 (mod 9663676416), clock 30, endpoint 1061046344 + 1162261467 z. -/
def route762 : Chain :=
  ⟨⟨8822118610, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8822118610 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 7658104 (mod 8388608): B = 8822135890 (mod 9663676416), clock 30, endpoint 1061048423 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨8822135890, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8822135890 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 7658279 (mod 8388608): B = 8822337490 (mod 9663676416), clock 30, endpoint 1061072669 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨8822337490, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8822337490 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 7659038 (mod 8388608): B = 8823211858 (mod 9663676416), clock 30, endpoint 3183533489 + 3486784401 z. -/
def route765 : Chain :=
  ⟨⟨8823211858, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8823211858 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 7659236 (mod 8388608): B = 8823439954 (mod 9663676416), clock 30, endpoint 1061205263 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨8823439954, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8823439954 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 7659271 (mod 8388608): B = 8823480274 (mod 9663676416), clock 30, endpoint 3183630338 + 3486784401 z. -/
def route767 : Chain :=
  ⟨⟨8823480274, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8823480274 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 7659896 (mod 8388608): B = 8824200274 (mod 9663676416), clock 30, endpoint 39307286 + 43046721 z. -/
def route768 : Chain :=
  ⟨⟨8824200274, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8824200274 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 7660023 (mod 8388608): B = 8824346578 (mod 9663676416), clock 30, endpoint 353771435 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨8824346578, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8824346578 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 7660483 (mod 8388608): B = 8824876498 (mod 9663676416), clock 30, endpoint 1061378039 + 1162261467 z. -/
def route770 : Chain :=
  ⟨⟨8824876498, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8824876498 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 7660648 (mod 8388608): B = 8825066578 (mod 9663676416), clock 30, endpoint 1061400899 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨8825066578, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8825066578 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 7660990 (mod 8388608): B = 8825460562 (mod 9663676416), clock 30, endpoint 1061448284 + 1162261467 z. -/
def route772 : Chain :=
  ⟨⟨8825460562, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8825460562 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 7661042 (mod 8388608): B = 8825520466 (mod 9663676416), clock 30, endpoint 3184366466 + 3486784401 z. -/
def route773 : Chain :=
  ⟨⟨8825520466, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8825520466 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 7661322 (mod 8388608): B = 8825843026 (mod 9663676416), clock 30, endpoint 353831429 + 387420489 z. -/
def route774 : Chain :=
  ⟨⟨8825843026, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8825843026 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 7661546 (mod 8388608): B = 8826101074 (mod 9663676416), clock 30, endpoint 3184575956 + 3486784401 z. -/
def route775 : Chain :=
  ⟨⟨8826101074, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8826101074 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 7661688 (mod 8388608): B = 8826264658 (mod 9663676416), clock 30, endpoint 3184634981 + 3486784401 z. -/
def route776 : Chain :=
  ⟨⟨8826264658, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8826264658 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 7661726 (mod 8388608): B = 8826308434 (mod 9663676416), clock 30, endpoint 3184650776 + 3486784401 z. -/
def route777 : Chain :=
  ⟨⟨8826308434, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8826308434 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 7661880 (mod 8388608): B = 8826485842 (mod 9663676416), clock 30, endpoint 117952400 + 129140163 z. -/
def route778 : Chain :=
  ⟨⟨8826485842, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8826485842 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 7662196 (mod 8388608): B = 8826849874 (mod 9663676416), clock 30, endpoint 1061615378 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨8826849874, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8826849874 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 7662400 (mod 8388608): B = 8827084882 (mod 9663676416), clock 30, endpoint 3184930928 + 3486784401 z. -/
def route780 : Chain :=
  ⟨⟨8827084882, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8827084882 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 7662531 (mod 8388608): B = 8827235794 (mod 9663676416), clock 30, endpoint 353887265 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨8827235794, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8827235794 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 7663785 (mod 8388608): B = 8828680402 (mod 9663676416), clock 30, endpoint 353945180 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨8828680402, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8828680402 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 7663800 (mod 8388608): B = 8828697682 (mod 9663676416), clock 30, endpoint 3185512847 + 3486784401 z. -/
def route783 : Chain :=
  ⟨⟨8828697682, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8828697682 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 7664015 (mod 8388608): B = 8828945362 (mod 9663676416), clock 30, endpoint 117985268 + 129140163 z. -/
def route784 : Chain :=
  ⟨⟨8828945362, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8828945362 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 7664135 (mod 8388608): B = 8829083602 (mod 9663676416), clock 30, endpoint 353961344 + 387420489 z. -/
def route785 : Chain :=
  ⟨⟨8829083602, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8829083602 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 7664279 (mod 8388608): B = 8829249490 (mod 9663676416), clock 30, endpoint 353967995 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨8829249490, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8829249490 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 7664287 (mod 8388608): B = 8829258706 (mod 9663676416), clock 30, endpoint 353968364 + 387420489 z. -/
def route787 : Chain :=
  ⟨⟨8829258706, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8829258706 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 7664401 (mod 8388608): B = 8829390034 (mod 9663676416), clock 30, endpoint 353973629 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨8829390034, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8829390034 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 7664471 (mod 8388608): B = 8829470674 (mod 9663676416), clock 30, endpoint 1061930585 + 1162261467 z. -/
def route789 : Chain :=
  ⟨⟨8829470674, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8829470674 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 7664770 (mod 8388608): B = 8829815122 (mod 9663676416), clock 30, endpoint 1061972012 + 1162261467 z. -/
def route790 : Chain :=
  ⟨⟨8829815122, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8829815122 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 7665161 (mod 8388608): B = 8830265554 (mod 9663676416), clock 30, endpoint 354008729 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨8830265554, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8830265554 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 7665416 (mod 8388608): B = 8830559314 (mod 9663676416), clock 30, endpoint 1062061517 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨8830559314, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8830559314 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 7665685 (mod 8388608): B = 8830869202 (mod 9663676416), clock 30, endpoint 354032930 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨8830869202, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8830869202 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 7665710 (mod 8388608): B = 8830898002 (mod 9663676416), clock 30, endpoint 1062102251 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨8830898002, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8830898002 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 7665837 (mod 8388608): B = 8831044306 (mod 9663676416), clock 30, endpoint 354039950 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨8831044306, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8831044306 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 7665986 (mod 8388608): B = 8831215954 (mod 9663676416), clock 30, endpoint 1062140492 + 1162261467 z. -/
def route796 : Chain :=
  ⟨⟨8831215954, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8831215954 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 7666067 (mod 8388608): B = 8831309266 (mod 9663676416), clock 30, endpoint 118016858 + 129140163 z. -/
def route797 : Chain :=
  ⟨⟨8831309266, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8831309266 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 7666159 (mod 8388608): B = 8831415250 (mod 9663676416), clock 30, endpoint 39339425 + 43046721 z. -/
def route798 : Chain :=
  ⟨⟨8831415250, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8831415250 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 7666407 (mod 8388608): B = 8831700946 (mod 9663676416), clock 30, endpoint 354066275 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨8831700946, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8831700946 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 7666416 (mod 8388608): B = 8831711314 (mod 9663676416), clock 30, endpoint 118022231 + 129140163 z. -/
def route800 : Chain :=
  ⟨⟨8831711314, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8831711314 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 7666778 (mod 8388608): B = 8832128338 (mod 9663676416), clock 30, endpoint 3186750674 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨8832128338, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8832128338 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 7666947 (mod 8388608): B = 8832323026 (mod 9663676416), clock 30, endpoint 354091214 + 387420489 z. -/
def route802 : Chain :=
  ⟨⟨8832323026, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8832323026 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 7667091 (mod 8388608): B = 8832488914 (mod 9663676416), clock 30, endpoint 354097865 + 387420489 z. -/
def route803 : Chain :=
  ⟨⟨8832488914, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8832488914 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 7667635 (mod 8388608): B = 8833115602 (mod 9663676416), clock 30, endpoint 1062368966 + 1162261467 z. -/
def route804 : Chain :=
  ⟨⟨8833115602, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8833115602 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 7667768 (mod 8388608): B = 8833268818 (mod 9663676416), clock 30, endpoint 354129131 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨8833268818, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8833268818 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 7667801 (mod 8388608): B = 8833306834 (mod 9663676416), clock 30, endpoint 118043552 + 129140163 z. -/
def route806 : Chain :=
  ⟨⟨8833306834, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8833306834 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 7668046 (mod 8388608): B = 8833589074 (mod 9663676416), clock 30, endpoint 9561833183 + 10460353203 z. -/
def route807 : Chain :=
  ⟨⟨8833589074, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8833589074 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 7668110 (mod 8388608): B = 8833662802 (mod 9663676416), clock 30, endpoint 354144926 + 387420489 z. -/
def route808 : Chain :=
  ⟨⟨8833662802, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8833662802 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 7668312 (mod 8388608): B = 8833895506 (mod 9663676416), clock 30, endpoint 9562164878 + 10460353203 z. -/
def route809 : Chain :=
  ⟨⟨8833895506, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8833895506 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 7668771 (mod 8388608): B = 8834424274 (mod 9663676416), clock 30, endpoint 354175454 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨8834424274, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8834424274 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 7669967 (mod 8388608): B = 8835802066 (mod 9663676416), clock 30, endpoint 118076897 + 129140163 z. -/
def route811 : Chain :=
  ⟨⟨8835802066, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8835802066 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 7670183 (mod 8388608): B = 8836050898 (mod 9663676416), clock 30, endpoint 3188165987 + 3486784401 z. -/
def route812 : Chain :=
  ⟨⟨8836050898, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8836050898 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 7670271 (mod 8388608): B = 8836152274 (mod 9663676416), clock 30, endpoint 118081577 + 129140163 z. -/
def route813 : Chain :=
  ⟨⟨8836152274, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8836152274 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 7670309 (mod 8388608): B = 8836196050 (mod 9663676416), clock 30, endpoint 118082162 + 129140163 z. -/
def route814 : Chain :=
  ⟨⟨8836196050, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8836196050 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 7670870 (mod 8388608): B = 8836842322 (mod 9663676416), clock 30, endpoint 1062817181 + 1162261467 z. -/
def route815 : Chain :=
  ⟨⟨8836842322, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8836842322 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 7670984 (mod 8388608): B = 8836973650 (mod 9663676416), clock 30, endpoint 1062832976 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨8836973650, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8836973650 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 7671219 (mod 8388608): B = 8837244370 (mod 9663676416), clock 30, endpoint 3188596610 + 3486784401 z. -/
def route817 : Chain :=
  ⟨⟨8837244370, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8837244370 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 7671259 (mod 8388608): B = 8837290450 (mod 9663676416), clock 30, endpoint 118096787 + 129140163 z. -/
def route818 : Chain :=
  ⟨⟨8837290450, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8837290450 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 7671347 (mod 8388608): B = 8837391826 (mod 9663676416), clock 30, endpoint 354294425 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨8837391826, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8837391826 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 7671416 (mod 8388608): B = 8837471314 (mod 9663676416), clock 30, endpoint 354297611 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨8837471314, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8837471314 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 7671449 (mod 8388608): B = 8837509330 (mod 9663676416), clock 30, endpoint 118099712 + 129140163 z. -/
def route821 : Chain :=
  ⟨⟨8837509330, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8837509330 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 7671461 (mod 8388608): B = 8837523154 (mod 9663676416), clock 30, endpoint 354299690 + 387420489 z. -/
def route822 : Chain :=
  ⟨⟨8837523154, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8837523154 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 7671631 (mod 8388608): B = 8837718994 (mod 9663676416), clock 30, endpoint 39367505 + 43046721 z. -/
def route823 : Chain :=
  ⟨⟨8837718994, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8837718994 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 7671960 (mod 8388608): B = 8838098002 (mod 9663676416), clock 30, endpoint 1062968204 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨8838098002, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8838098002 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 7671992 (mod 8388608): B = 8838134866 (mod 9663676416), clock 30, endpoint 3188917910 + 3486784401 z. -/
def route825 : Chain :=
  ⟨⟨8838134866, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8838134866 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 7672366 (mod 8388608): B = 8838565714 (mod 9663676416), clock 30, endpoint 354341486 + 387420489 z. -/
def route826 : Chain :=
  ⟨⟨8838565714, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8838565714 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 7672475 (mod 8388608): B = 8838691282 (mod 9663676416), clock 30, endpoint 118115507 + 129140163 z. -/
def route827 : Chain :=
  ⟨⟨8838691282, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8838691282 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 7672538 (mod 8388608): B = 8838763858 (mod 9663676416), clock 30, endpoint 9567434576 + 10460353203 z. -/
def route828 : Chain :=
  ⟨⟨8838763858, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8838763858 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 7672678 (mod 8388608): B = 8838925138 (mod 9663676416), clock 30, endpoint 354355895 + 387420489 z. -/
def route829 : Chain :=
  ⟨⟨8838925138, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8838925138 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 7672720 (mod 8388608): B = 8838973522 (mod 9663676416), clock 30, endpoint 1063073504 + 1162261467 z. -/
def route830 : Chain :=
  ⟨⟨8838973522, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8838973522 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 7673045 (mod 8388608): B = 8839347922 (mod 9663676416), clock 30, endpoint 118124282 + 129140163 z. -/
def route831 : Chain :=
  ⟨⟨8839347922, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8839347922 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 7673235 (mod 8388608): B = 8839566802 (mod 9663676416), clock 30, endpoint 118127207 + 129140163 z. -/
def route832 : Chain :=
  ⟨⟨8839566802, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8839566802 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 7673438 (mod 8388608): B = 8839800658 (mod 9663676416), clock 30, endpoint 354390995 + 387420489 z. -/
def route833 : Chain :=
  ⟨⟨8839800658, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8839800658 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 7673503 (mod 8388608): B = 8839875538 (mod 9663676416), clock 30, endpoint 1063181990 + 1162261467 z. -/
def route834 : Chain :=
  ⟨⟨8839875538, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8839875538 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 7673670 (mod 8388608): B = 8840067922 (mod 9663676416), clock 30, endpoint 9568846163 + 10460353203 z. -/
def route835 : Chain :=
  ⟨⟨8840067922, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8840067922 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 7674415 (mod 8388608): B = 8840926162 (mod 9663676416), clock 30, endpoint 1063308350 + 1162261467 z. -/
def route836 : Chain :=
  ⟨⟨8840926162, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8840926162 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 7675781 (mod 8388608): B = 8842499794 (mod 9663676416), clock 30, endpoint 118166402 + 129140163 z. -/
def route837 : Chain :=
  ⟨⟨8842499794, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8842499794 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 7676292 (mod 8388608): B = 8843088466 (mod 9663676416), clock 30, endpoint 1063568414 + 1162261467 z. -/
def route838 : Chain :=
  ⟨⟨8843088466, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8843088466 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 7676366 (mod 8388608): B = 8843173714 (mod 9663676416), clock 30, endpoint 1063578665 + 1162261467 z. -/
def route839 : Chain :=
  ⟨⟨8843173714, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8843173714 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 7676874 (mod 8388608): B = 8843758930 (mod 9663676416), clock 30, endpoint 3190947149 + 3486784401 z. -/
def route840 : Chain :=
  ⟨⟨8843758930, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8843758930 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 7677413 (mod 8388608): B = 8844379858 (mod 9663676416), clock 30, endpoint 354574577 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨8844379858, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8844379858 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 7678864 (mod 8388608): B = 8846051410 (mod 9663676416), clock 30, endpoint 354641591 + 387420489 z. -/
def route842 : Chain :=
  ⟨⟨8846051410, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8846051410 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 7679071 (mod 8388608): B = 8846289874 (mod 9663676416), clock 30, endpoint 1063953449 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨8846289874, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8846289874 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 7679234 (mod 8388608): B = 8846477650 (mod 9663676416), clock 30, endpoint 1063976033 + 1162261467 z. -/
def route844 : Chain :=
  ⟨⟨8846477650, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8846477650 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 7679611 (mod 8388608): B = 8846911954 (mod 9663676416), clock 30, endpoint 39408455 + 43046721 z. -/
def route845 : Chain :=
  ⟨⟨8846911954, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8846911954 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 7679645 (mod 8388608): B = 8846951122 (mod 9663676416), clock 30, endpoint 354677660 + 387420489 z. -/
def route846 : Chain :=
  ⟨⟨8846951122, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8846951122 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 7679845 (mod 8388608): B = 8847181522 (mod 9663676416), clock 30, endpoint 354686897 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨8847181522, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8847181522 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 7680053 (mod 8388608): B = 8847421138 (mod 9663676416), clock 30, endpoint 39410723 + 43046721 z. -/
def route848 : Chain :=
  ⟨⟨8847421138, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8847421138 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 7680499 (mod 8388608): B = 8847934930 (mod 9663676416), clock 30, endpoint 354717101 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨8847934930, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8847934930 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 7680567 (mod 8388608): B = 8848013266 (mod 9663676416), clock 30, endpoint 354720242 + 387420489 z. -/
def route850 : Chain :=
  ⟨⟨8848013266, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8848013266 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 7680613 (mod 8388608): B = 8848066258 (mod 9663676416), clock 30, endpoint 354722366 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨8848066258, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8848066258 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 7680883 (mod 8388608): B = 8848377298 (mod 9663676416), clock 30, endpoint 1064204507 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨8848377298, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8848377298 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 7680997 (mod 8388608): B = 8848508626 (mod 9663676416), clock 30, endpoint 1064220302 + 1162261467 z. -/
def route853 : Chain :=
  ⟨⟨8848508626, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8848508626 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 7681362 (mod 8388608): B = 8848929106 (mod 9663676416), clock 30, endpoint 1064270873 + 1162261467 z. -/
def route854 : Chain :=
  ⟨⟨8848929106, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8848929106 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 7681390 (mod 8388608): B = 8848961362 (mod 9663676416), clock 30, endpoint 1064274752 + 1162261467 z. -/
def route855 : Chain :=
  ⟨⟨8848961362, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8848961362 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 7681443 (mod 8388608): B = 8849022418 (mod 9663676416), clock 30, endpoint 118253567 + 129140163 z. -/
def route856 : Chain :=
  ⟨⟨8849022418, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8849022418 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 7681822 (mod 8388608): B = 8849459026 (mod 9663676416), clock 30, endpoint 3193003820 + 3486784401 z. -/
def route857 : Chain :=
  ⟨⟨8849459026, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8849459026 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 7682095 (mod 8388608): B = 8849773522 (mod 9663676416), clock 30, endpoint 354790811 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨8849773522, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8849773522 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 7682654 (mod 8388608): B = 8850417490 (mod 9663676416), clock 30, endpoint 1064449883 + 1162261467 z. -/
def route859 : Chain :=
  ⟨⟨8850417490, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8850417490 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 7682811 (mod 8388608): B = 8850598354 (mod 9663676416), clock 30, endpoint 118274627 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨8850598354, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8850598354 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 7683139 (mod 8388608): B = 8850976210 (mod 9663676416), clock 30, endpoint 118279676 + 129140163 z. -/
def route861 : Chain :=
  ⟨⟨8850976210, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8850976210 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 7683665 (mod 8388608): B = 8851582162 (mod 9663676416), clock 30, endpoint 1064589959 + 1162261467 z. -/
def route862 : Chain :=
  ⟨⟨8851582162, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8851582162 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 7683714 (mod 8388608): B = 8851638610 (mod 9663676416), clock 30, endpoint 354865583 + 387420489 z. -/
def route863 : Chain :=
  ⟨⟨8851638610, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8851638610 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 7684871 (mod 8388608): B = 8852971474 (mod 9663676416), clock 30, endpoint 1064757053 + 1162261467 z. -/
def route864 : Chain :=
  ⟨⟨8852971474, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8852971474 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 7684953 (mod 8388608): B = 8853065938 (mod 9663676416), clock 30, endpoint 354922805 + 387420489 z. -/
def route865 : Chain :=
  ⟨⟨8853065938, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8853065938 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 7684969 (mod 8388608): B = 8853084370 (mod 9663676416), clock 30, endpoint 1064770631 + 1162261467 z. -/
def route866 : Chain :=
  ⟨⟨8853084370, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8853084370 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 7685049 (mod 8388608): B = 8853176530 (mod 9663676416), clock 30, endpoint 354927239 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨8853176530, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8853176530 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 7685583 (mod 8388608): B = 8853791698 (mod 9663676416), clock 30, endpoint 354951902 + 387420489 z. -/
def route868 : Chain :=
  ⟨⟨8853791698, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8853791698 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 7685865 (mod 8388608): B = 8854116562 (mod 9663676416), clock 30, endpoint 354964925 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨8854116562, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8854116562 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 7685911 (mod 8388608): B = 8854169554 (mod 9663676416), clock 30, endpoint 28752330989 + 31381059609 z. -/
def route870 : Chain :=
  ⟨⟨8854169554, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8854169554 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 7686267 (mod 8388608): B = 8854579666 (mod 9663676416), clock 30, endpoint 354983492 + 387420489 z. -/
def route871 : Chain :=
  ⟨⟨8854579666, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8854579666 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 7686573 (mod 8388608): B = 8854932178 (mod 9663676416), clock 30, endpoint 118332542 + 129140163 z. -/
def route872 : Chain :=
  ⟨⟨8854932178, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8854932178 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 7687167 (mod 8388608): B = 8855616466 (mod 9663676416), clock 30, endpoint 118341686 + 129140163 z. -/
def route873 : Chain :=
  ⟨⟨8855616466, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8855616466 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 7687507 (mod 8388608): B = 8856008146 (mod 9663676416), clock 30, endpoint 3195366833 + 3486784401 z. -/
def route874 : Chain :=
  ⟨⟨8856008146, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8856008146 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 7687606 (mod 8388608): B = 8856122194 (mod 9663676416), clock 30, endpoint 3195407981 + 3486784401 z. -/
def route875 : Chain :=
  ⟨⟨8856122194, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8856122194 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 7688242 (mod 8388608): B = 8856854866 (mod 9663676416), clock 30, endpoint 3195672338 + 3486784401 z. -/
def route876 : Chain :=
  ⟨⟨8856854866, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8856854866 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 7688244 (mod 8388608): B = 8856857170 (mod 9663676416), clock 30, endpoint 355074797 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨8856857170, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8856857170 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 7688261 (mod 8388608): B = 8856876754 (mod 9663676416), clock 30, endpoint 39452843 + 43046721 z. -/
def route878 : Chain :=
  ⟨⟨8856876754, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8856876754 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 7688358 (mod 8388608): B = 8856988498 (mod 9663676416), clock 30, endpoint 355080062 + 387420489 z. -/
def route879 : Chain :=
  ⟨⟨8856988498, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8856988498 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 7688535 (mod 8388608): B = 8857192402 (mod 9663676416), clock 30, endpoint 118362746 + 129140163 z. -/
def route880 : Chain :=
  ⟨⟨8857192402, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8857192402 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 7688742 (mod 8388608): B = 8857430866 (mod 9663676416), clock 30, endpoint 1065293390 + 1162261467 z. -/
def route881 : Chain :=
  ⟨⟨8857430866, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8857430866 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 7688856 (mod 8388608): B = 8857562194 (mod 9663676416), clock 30, endpoint 1065309185 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨8857562194, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8857562194 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 7689320 (mod 8388608): B = 8858096722 (mod 9663676416), clock 30, endpoint 9588361250 + 10460353203 z. -/
def route883 : Chain :=
  ⟨⟨8858096722, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8858096722 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 7689426 (mod 8388608): B = 8858218834 (mod 9663676416), clock 30, endpoint 1065388160 + 1162261467 z. -/
def route884 : Chain :=
  ⟨⟨8858218834, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8858218834 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 7689870 (mod 8388608): B = 8858730322 (mod 9663676416), clock 30, endpoint 355149893 + 387420489 z. -/
def route885 : Chain :=
  ⟨⟨8858730322, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8858730322 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 7690036 (mod 8388608): B = 8858921554 (mod 9663676416), clock 30, endpoint 355157561 + 387420489 z. -/
def route886 : Chain :=
  ⟨⟨8858921554, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8858921554 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 7692024 (mod 8388608): B = 8861211730 (mod 9663676416), clock 30, endpoint 118416458 + 129140163 z. -/
def route887 : Chain :=
  ⟨⟨8861211730, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8861211730 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 7692074 (mod 8388608): B = 8861269330 (mod 9663676416), clock 30, endpoint 9591795407 + 10460353203 z. -/
def route888 : Chain :=
  ⟨⟨8861269330, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8861269330 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 7692176 (mod 8388608): B = 8861386834 (mod 9663676416), clock 30, endpoint 118418798 + 129140163 z. -/
def route889 : Chain :=
  ⟨⟨8861386834, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8861386834 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 7692274 (mod 8388608): B = 8861499730 (mod 9663676416), clock 30, endpoint 1065782756 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨8861499730, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8861499730 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 7692309 (mod 8388608): B = 8861540050 (mod 9663676416), clock 30, endpoint 355262537 + 387420489 z. -/
def route891 : Chain :=
  ⟨⟨8861540050, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8861540050 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 7692312 (mod 8388608): B = 8861543506 (mod 9663676416), clock 30, endpoint 1065788021 + 1162261467 z. -/
def route892 : Chain :=
  ⟨⟨8861543506, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8861543506 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 7692584 (mod 8388608): B = 8861856850 (mod 9663676416), clock 30, endpoint 355275236 + 387420489 z. -/
def route893 : Chain :=
  ⟨⟨8861856850, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8861856850 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 7692674 (mod 8388608): B = 8861960530 (mod 9663676416), clock 30, endpoint 3197514530 + 3486784401 z. -/
def route894 : Chain :=
  ⟨⟨8861960530, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8861960530 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 7692750 (mod 8388608): B = 8862048082 (mod 9663676416), clock 30, endpoint 3197546120 + 3486784401 z. -/
def route895 : Chain :=
  ⟨⟨8862048082, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8862048082 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 7693150 (mod 8388608): B = 8862508882 (mod 9663676416), clock 30, endpoint 1065904130 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨8862508882, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8862508882 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 7693760 (mod 8388608): B = 8863211602 (mod 9663676416), clock 30, endpoint 3197965934 + 3486784401 z. -/
def route897 : Chain :=
  ⟨⟨8863211602, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8863211602 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 7694164 (mod 8388608): B = 8863677010 (mod 9663676416), clock 30, endpoint 1066044620 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨8863677010, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8863677010 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 7694292 (mod 8388608): B = 8863824466 (mod 9663676416), clock 30, endpoint 3198187064 + 3486784401 z. -/
def route899 : Chain :=
  ⟨⟨8863824466, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8863824466 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 7695527 (mod 8388608): B = 8865247186 (mod 9663676416), clock 30, endpoint 1066233467 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨8865247186, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8865247186 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 7695831 (mod 8388608): B = 8865597394 (mod 9663676416), clock 30, endpoint 1066275587 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨8865597394, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8865597394 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 7696043 (mod 8388608): B = 8865841618 (mod 9663676416), clock 30, endpoint 1066304960 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨8865841618, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8865841618 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 7696293 (mod 8388608): B = 8866129618 (mod 9663676416), clock 30, endpoint 355446533 + 387420489 z. -/
def route903 : Chain :=
  ⟨⟨8866129618, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8866129618 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 7696586 (mod 8388608): B = 8866467154 (mod 9663676416), clock 30, endpoint 1066380194 + 1162261467 z. -/
def route904 : Chain :=
  ⟨⟨8866467154, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8866467154 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 7696627 (mod 8388608): B = 8866514386 (mod 9663676416), clock 30, endpoint 355461959 + 387420489 z. -/
def route905 : Chain :=
  ⟨⟨8866514386, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8866514386 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 7696738 (mod 8388608): B = 8866642258 (mod 9663676416), clock 30, endpoint 1066401254 + 1162261467 z. -/
def route906 : Chain :=
  ⟨⟨8866642258, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8866642258 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 7696797 (mod 8388608): B = 8866710226 (mod 9663676416), clock 30, endpoint 39496646 + 43046721 z. -/
def route907 : Chain :=
  ⟨⟨8866710226, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8866710226 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 7696911 (mod 8388608): B = 8866841554 (mod 9663676416), clock 30, endpoint 39497231 + 43046721 z. -/
def route908 : Chain :=
  ⟨⟨8866841554, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8866841554 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 7696931 (mod 8388608): B = 8866864594 (mod 9663676416), clock 30, endpoint 355475999 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨8866864594, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8866864594 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 7697298 (mod 8388608): B = 8867287378 (mod 9663676416), clock 30, endpoint 1066478843 + 1162261467 z. -/
def route910 : Chain :=
  ⟨⟨8867287378, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8867287378 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 7697349 (mod 8388608): B = 8867346130 (mod 9663676416), clock 30, endpoint 355495304 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨8867346130, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8867346130 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 7697460 (mod 8388608): B = 8867474002 (mod 9663676416), clock 30, endpoint 1066501289 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨8867474002, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8867474002 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 7697574 (mod 8388608): B = 8867605330 (mod 9663676416), clock 30, endpoint 1066517084 + 1162261467 z. -/
def route913 : Chain :=
  ⟨⟨8867605330, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8867605330 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 7697650 (mod 8388608): B = 8867692882 (mod 9663676416), clock 30, endpoint 1066527614 + 1162261467 z. -/
def route914 : Chain :=
  ⟨⟨8867692882, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8867692882 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 7697990 (mod 8388608): B = 8868084562 (mod 9663676416), clock 30, endpoint 118508303 + 129140163 z. -/
def route915 : Chain :=
  ⟨⟨8868084562, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8868084562 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 7698030 (mod 8388608): B = 8868130642 (mod 9663676416), clock 30, endpoint 1066580264 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨8868130642, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8868130642 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 7698071 (mod 8388608): B = 8868177874 (mod 9663676416), clock 30, endpoint 355528649 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨8868177874, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8868177874 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 7698079 (mod 8388608): B = 8868187090 (mod 9663676416), clock 30, endpoint 355529018 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨8868187090, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8868187090 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 7698178 (mod 8388608): B = 8868301138 (mod 9663676416), clock 30, endpoint 355533590 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨8868301138, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8868301138 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 7698611 (mod 8388608): B = 8868799954 (mod 9663676416), clock 30, endpoint 355553588 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨8868799954, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8868799954 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 7698643 (mod 8388608): B = 8868836818 (mod 9663676416), clock 30, endpoint 118518356 + 129140163 z. -/
def route921 : Chain :=
  ⟨⟨8868836818, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8868836818 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 7698742 (mod 8388608): B = 8868950866 (mod 9663676416), clock 30, endpoint 1066678913 + 1162261467 z. -/
def route922 : Chain :=
  ⟨⟨8868950866, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8868950866 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 7698903 (mod 8388608): B = 8869136338 (mod 9663676416), clock 30, endpoint 3200103659 + 3486784401 z. -/
def route923 : Chain :=
  ⟨⟨8869136338, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8869136338 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 7699025 (mod 8388608): B = 8869276882 (mod 9663676416), clock 30, endpoint 1066718123 + 1162261467 z. -/
def route924 : Chain :=
  ⟨⟨8869276882, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8869276882 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 7699626 (mod 8388608): B = 8869969234 (mod 9663676416), clock 30, endpoint 3200404178 + 3486784401 z. -/
def route925 : Chain :=
  ⟨⟨8869969234, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8869969234 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 7699669 (mod 8388608): B = 8870018770 (mod 9663676416), clock 30, endpoint 118534151 + 129140163 z. -/
def route926 : Chain :=
  ⟨⟨8870018770, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8870018770 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 7700035 (mod 8388608): B = 8870440402 (mod 9663676416), clock 30, endpoint 118539785 + 129140163 z. -/
def route927 : Chain :=
  ⟨⟨8870440402, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8870440402 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 7700611 (mod 8388608): B = 8871103954 (mod 9663676416), clock 30, endpoint 1066937867 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨8871103954, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8871103954 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 7700663 (mod 8388608): B = 8871163858 (mod 9663676416), clock 30, endpoint 3200835215 + 3486784401 z. -/
def route929 : Chain :=
  ⟨⟨8871163858, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8871163858 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 7700671 (mod 8388608): B = 8871173074 (mod 9663676416), clock 30, endpoint 355648727 + 387420489 z. -/
def route930 : Chain :=
  ⟨⟨8871173074, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8871173074 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 7701351 (mod 8388608): B = 8871956434 (mod 9663676416), clock 30, endpoint 1067040398 + 1162261467 z. -/
def route931 : Chain :=
  ⟨⟨8871956434, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8871956434 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 7701415 (mod 8388608): B = 8872030162 (mod 9663676416), clock 30, endpoint 355683089 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨8872030162, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8872030162 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 7701859 (mod 8388608): B = 8872541650 (mod 9663676416), clock 30, endpoint 118567865 + 129140163 z. -/
def route933 : Chain :=
  ⟨⟨8872541650, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8872541650 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 7702090 (mod 8388608): B = 8872807762 (mod 9663676416), clock 30, endpoint 3201428357 + 3486784401 z. -/
def route934 : Chain :=
  ⟨⟨8872807762, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8872807762 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 7702434 (mod 8388608): B = 8873204050 (mod 9663676416), clock 30, endpoint 355730150 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨8873204050, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8873204050 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 7702581 (mod 8388608): B = 8873373394 (mod 9663676416), clock 30, endpoint 118578980 + 129140163 z. -/
def route936 : Chain :=
  ⟨⟨8873373394, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8873373394 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 7702593 (mod 8388608): B = 8873387218 (mod 9663676416), clock 30, endpoint 1067212478 + 1162261467 z. -/
def route937 : Chain :=
  ⟨⟨8873387218, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8873387218 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 7702725 (mod 8388608): B = 8873539282 (mod 9663676416), clock 30, endpoint 39527066 + 43046721 z. -/
def route938 : Chain :=
  ⟨⟨8873539282, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8873539282 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 7702771 (mod 8388608): B = 8873592274 (mod 9663676416), clock 30, endpoint 118581905 + 129140163 z. -/
def route939 : Chain :=
  ⟨⟨8873592274, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8873592274 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 7702776 (mod 8388608): B = 8873598034 (mod 9663676416), clock 30, endpoint 355745945 + 387420489 z. -/
def route940 : Chain :=
  ⟨⟨8873598034, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8873598034 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 7702790 (mod 8388608): B = 8873614162 (mod 9663676416), clock 30, endpoint 355746593 + 387420489 z. -/
def route941 : Chain :=
  ⟨⟨8873614162, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8873614162 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 7703590 (mod 8388608): B = 8874535762 (mod 9663676416), clock 30, endpoint 3202051844 + 3486784401 z. -/
def route942 : Chain :=
  ⟨⟨8874535762, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8874535762 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 7703749 (mod 8388608): B = 8874718930 (mod 9663676416), clock 30, endpoint 355790882 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨8874718930, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8874718930 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 7703909 (mod 8388608): B = 8874903250 (mod 9663676416), clock 30, endpoint 3202184441 + 3486784401 z. -/
def route944 : Chain :=
  ⟨⟨8874903250, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8874903250 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 7704194 (mod 8388608): B = 8875231570 (mod 9663676416), clock 30, endpoint 1067434301 + 1162261467 z. -/
def route945 : Chain :=
  ⟨⟨8875231570, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8875231570 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 7704367 (mod 8388608): B = 8875430866 (mod 9663676416), clock 30, endpoint 118606475 + 129140163 z. -/
def route946 : Chain :=
  ⟨⟨8875430866, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8875430866 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 7704595 (mod 8388608): B = 8875693522 (mod 9663676416), clock 30, endpoint 3202469579 + 3486784401 z. -/
def route947 : Chain :=
  ⟨⟨8875693522, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8875693522 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 7704676 (mod 8388608): B = 8875786834 (mod 9663676416), clock 30, endpoint 355833695 + 387420489 z. -/
def route948 : Chain :=
  ⟨⟨8875786834, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8875786834 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 7704714 (mod 8388608): B = 8875830610 (mod 9663676416), clock 30, endpoint 355835450 + 387420489 z. -/
def route949 : Chain :=
  ⟨⟨8875830610, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8875830610 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 7704912 (mod 8388608): B = 8876058706 (mod 9663676416), clock 30, endpoint 355844594 + 387420489 z. -/
def route950 : Chain :=
  ⟨⟨8876058706, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8876058706 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 7705330 (mod 8388608): B = 8876540242 (mod 9663676416), clock 30, endpoint 355863899 + 387420489 z. -/
def route951 : Chain :=
  ⟨⟨8876540242, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8876540242 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 7705548 (mod 8388608): B = 8876791378 (mod 9663676416), clock 30, endpoint 355873967 + 387420489 z. -/
def route952 : Chain :=
  ⟨⟨8876791378, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8876791378 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 7705623 (mod 8388608): B = 8876877778 (mod 9663676416), clock 30, endpoint 1067632292 + 1162261467 z. -/
def route953 : Chain :=
  ⟨⟨8876877778, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8876877778 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 7705839 (mod 8388608): B = 8877126610 (mod 9663676416), clock 30, endpoint 118629137 + 129140163 z. -/
def route954 : Chain :=
  ⟨⟨8877126610, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8877126610 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 7706181 (mod 8388608): B = 8877520594 (mod 9663676416), clock 30, endpoint 118634402 + 129140163 z. -/
def route955 : Chain :=
  ⟨⟨8877520594, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8877520594 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 7706754 (mod 8388608): B = 8878180690 (mod 9663676416), clock 30, endpoint 118643222 + 129140163 z. -/
def route956 : Chain :=
  ⟨⟨8878180690, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8878180690 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 7707607 (mod 8388608): B = 8879163346 (mod 9663676416), clock 30, endpoint 86500481519 + 94143178827 z. -/
def route957 : Chain :=
  ⟨⟨8879163346, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8879163346 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 7707840 (mod 8388608): B = 8879431762 (mod 9663676416), clock 30, endpoint 1067939462 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨8879431762, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8879431762 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 7708106 (mod 8388608): B = 8879738194 (mod 9663676416), clock 30, endpoint 1067976317 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨8879738194, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8879738194 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 7708258 (mod 8388608): B = 8879913298 (mod 9663676416), clock 30, endpoint 1067997377 + 1162261467 z. -/
def route960 : Chain :=
  ⟨⟨8879913298, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8879913298 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 7708298 (mod 8388608): B = 8879959378 (mod 9663676416), clock 30, endpoint 1068002921 + 1162261467 z. -/
def route961 : Chain :=
  ⟨⟨8879959378, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8879959378 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 7708416 (mod 8388608): B = 8880095314 (mod 9663676416), clock 30, endpoint 356006423 + 387420489 z. -/
def route962 : Chain :=
  ⟨⟨8880095314, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8880095314 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 7708882 (mod 8388608): B = 8880632146 (mod 9663676416), clock 30, endpoint 118675982 + 129140163 z. -/
def route963 : Chain :=
  ⟨⟨8880632146, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8880632146 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 7708904 (mod 8388608): B = 8880657490 (mod 9663676416), clock 30, endpoint 1068086882 + 1162261467 z. -/
def route964 : Chain :=
  ⟨⟨8880657490, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8880657490 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 7709336 (mod 8388608): B = 8881155154 (mod 9663676416), clock 30, endpoint 3204440210 + 3486784401 z. -/
def route965 : Chain :=
  ⟨⟨8881155154, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8881155154 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 7709343 (mod 8388608): B = 8881163218 (mod 9663676416), clock 30, endpoint 356049236 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨8881163218, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8881163218 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 7709497 (mod 8388608): B = 8881340626 (mod 9663676416), clock 30, endpoint 118685450 + 129140163 z. -/
def route967 : Chain :=
  ⟨⟨8881340626, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8881340626 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 7709782 (mod 8388608): B = 8881668946 (mod 9663676416), clock 30, endpoint 3204625592 + 3486784401 z. -/
def route968 : Chain :=
  ⟨⟨8881668946, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8881668946 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 7709896 (mod 8388608): B = 8881800274 (mod 9663676416), clock 30, endpoint 3204672977 + 3486784401 z. -/
def route969 : Chain :=
  ⟨⟨8881800274, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8881800274 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 7710072 (mod 8388608): B = 8882003026 (mod 9663676416), clock 30, endpoint 356082905 + 387420489 z. -/
def route970 : Chain :=
  ⟨⟨8882003026, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8882003026 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 7710566 (mod 8388608): B = 8882572114 (mod 9663676416), clock 30, endpoint 1068317156 + 1162261467 z. -/
def route971 : Chain :=
  ⟨⟨8882572114, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8882572114 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 7711882 (mod 8388608): B = 8884088146 (mod 9663676416), clock 30, endpoint 3205498475 + 3486784401 z. -/
def route972 : Chain :=
  ⟨⟨8884088146, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884088146 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 7712059 (mod 8388608): B = 8884292050 (mod 9663676416), clock 30, endpoint 39574964 + 43046721 z. -/
def route973 : Chain :=
  ⟨⟨8884292050, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884292050 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 7712319 (mod 8388608): B = 8884591570 (mod 9663676416), clock 30, endpoint 1068560039 + 1162261467 z. -/
def route974 : Chain :=
  ⟨⟨8884591570, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884591570 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 7712323 (mod 8388608): B = 8884596178 (mod 9663676416), clock 30, endpoint 3205681778 + 3486784401 z. -/
def route975 : Chain :=
  ⟨⟨8884596178, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884596178 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 7712351 (mod 8388608): B = 8884628434 (mod 9663676416), clock 30, endpoint 3205693415 + 3486784401 z. -/
def route976 : Chain :=
  ⟨⟨8884628434, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884628434 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 7712456 (mod 8388608): B = 8884749394 (mod 9663676416), clock 30, endpoint 1068579020 + 1162261467 z. -/
def route977 : Chain :=
  ⟨⟨8884749394, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884749394 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 7712522 (mod 8388608): B = 8884825426 (mod 9663676416), clock 30, endpoint 39577340 + 43046721 z. -/
def route978 : Chain :=
  ⟨⟨8884825426, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884825426 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 7712535 (mod 8388608): B = 8884840402 (mod 9663676416), clock 30, endpoint 356196656 + 387420489 z. -/
def route979 : Chain :=
  ⟨⟨8884840402, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884840402 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 7712625 (mod 8388608): B = 8884944082 (mod 9663676416), clock 30, endpoint 1068602435 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨8884944082, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884944082 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 7712760 (mod 8388608): B = 8885099602 (mod 9663676416), clock 30, endpoint 1068621140 + 1162261467 z. -/
def route981 : Chain :=
  ⟨⟨8885099602, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8885099602 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 7713026 (mod 8388608): B = 8885406034 (mod 9663676416), clock 30, endpoint 1068657995 + 1162261467 z. -/
def route982 : Chain :=
  ⟨⟨8885406034, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8885406034 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 7713107 (mod 8388608): B = 8885499346 (mod 9663676416), clock 30, endpoint 118741025 + 129140163 z. -/
def route983 : Chain :=
  ⟨⟨8885499346, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8885499346 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 7713189 (mod 8388608): B = 8885593810 (mod 9663676416), clock 30, endpoint 356226860 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨8885593810, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8885593810 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 7713379 (mod 8388608): B = 8885812690 (mod 9663676416), clock 30, endpoint 356235635 + 387420489 z. -/
def route985 : Chain :=
  ⟨⟨8885812690, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8885812690 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 7713410 (mod 8388608): B = 8885848402 (mod 9663676416), clock 30, endpoint 3206133596 + 3486784401 z. -/
def route986 : Chain :=
  ⟨⟨8885848402, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8885848402 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 7713493 (mod 8388608): B = 8885944018 (mod 9663676416), clock 30, endpoint 356240900 + 387420489 z. -/
def route987 : Chain :=
  ⟨⟨8885944018, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8885944018 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 7713655 (mod 8388608): B = 8886130642 (mod 9663676416), clock 30, endpoint 39583154 + 43046721 z. -/
def route988 : Chain :=
  ⟨⟨8886130642, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8886130642 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 7713687 (mod 8388608): B = 8886167506 (mod 9663676416), clock 30, endpoint 1068749579 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨8886167506, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8886167506 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 7713748 (mod 8388608): B = 8886237778 (mod 9663676416), clock 30, endpoint 1068758030 + 1162261467 z. -/
def route990 : Chain :=
  ⟨⟨8886237778, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8886237778 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 7713790 (mod 8388608): B = 8886286162 (mod 9663676416), clock 30, endpoint 3206291546 + 3486784401 z. -/
def route991 : Chain :=
  ⟨⟨8886286162, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8886286162 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 7713863 (mod 8388608): B = 8886370258 (mod 9663676416), clock 30, endpoint 356257988 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨8886370258, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8886370258 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 7714131 (mod 8388608): B = 8886678994 (mod 9663676416), clock 30, endpoint 356270366 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨8886678994, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8886678994 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 7714215 (mod 8388608): B = 8886775762 (mod 9663676416), clock 30, endpoint 356274245 + 387420489 z. -/
def route994 : Chain :=
  ⟨⟨8886775762, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8886775762 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 7714313 (mod 8388608): B = 8886888658 (mod 9663676416), clock 30, endpoint 1068836312 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨8886888658, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8886888658 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 7714579 (mod 8388608): B = 8887195090 (mod 9663676416), clock 30, endpoint 1068873167 + 1162261467 z. -/
def route996 : Chain :=
  ⟨⟨8887195090, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8887195090 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 7714910 (mod 8388608): B = 8887576402 (mod 9663676416), clock 30, endpoint 1068919031 + 1162261467 z. -/
def route997 : Chain :=
  ⟨⟨8887576402, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8887576402 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 7715043 (mod 8388608): B = 8887729618 (mod 9663676416), clock 30, endpoint 356312486 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨8887729618, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8887729618 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 7715246 (mod 8388608): B = 8887963474 (mod 9663676416), clock 30, endpoint 3206896742 + 3486784401 z. -/
def route999 : Chain :=
  ⟨⟨8887963474, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8887963474 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 7716413 (mod 8388608): B = 8889307858 (mod 9663676416), clock 30, endpoint 118791920 + 129140163 z. -/
def route1000 : Chain :=
  ⟨⟨8889307858, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8889307858 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 7716527 (mod 8388608): B = 8889439186 (mod 9663676416), clock 30, endpoint 118793675 + 129140163 z. -/
def route1001 : Chain :=
  ⟨⟨8889439186, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8889439186 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 7716606 (mod 8388608): B = 8889530194 (mod 9663676416), clock 30, endpoint 9622386110 + 10460353203 z. -/
def route1002 : Chain :=
  ⟨⟨8889530194, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8889530194 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 7716617 (mod 8388608): B = 8889542866 (mod 9663676416), clock 30, endpoint 356385179 + 387420489 z. -/
def route1003 : Chain :=
  ⟨⟨8889542866, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8889542866 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 7716773 (mod 8388608): B = 8889722578 (mod 9663676416), clock 30, endpoint 1069177151 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨8889722578, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8889722578 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 7716779 (mod 8388608): B = 8889729490 (mod 9663676416), clock 30, endpoint 118797554 + 129140163 z. -/
def route1005 : Chain :=
  ⟨⟨8889729490, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8889729490 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 7716969 (mod 8388608): B = 8889948370 (mod 9663676416), clock 30, endpoint 118800479 + 129140163 z. -/
def route1006 : Chain :=
  ⟨⟨8889948370, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8889948370 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 7717475 (mod 8388608): B = 8890531282 (mod 9663676416), clock 30, endpoint 356424806 + 387420489 z. -/
def route1007 : Chain :=
  ⟨⟨8890531282, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8890531282 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 7717653 (mod 8388608): B = 8890736338 (mod 9663676416), clock 30, endpoint 118811009 + 129140163 z. -/
def route1008 : Chain :=
  ⟨⟨8890736338, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8890736338 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 7717805 (mod 8388608): B = 8890911442 (mod 9663676416), clock 30, endpoint 118813349 + 129140163 z. -/
def route1009 : Chain :=
  ⟨⟨8890911442, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8890911442 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 7717888 (mod 8388608): B = 8891007058 (mod 9663676416), clock 30, endpoint 1069331636 + 1162261467 z. -/
def route1010 : Chain :=
  ⟨⟨8891007058, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8891007058 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 7718382 (mod 8388608): B = 8891576146 (mod 9663676416), clock 30, endpoint 1069400081 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨8891576146, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8891576146 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 7718489 (mod 8388608): B = 8891699410 (mod 9663676416), clock 30, endpoint 118823879 + 129140163 z. -/
def route1012 : Chain :=
  ⟨⟨8891699410, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8891699410 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 7718755 (mod 8388608): B = 8892005842 (mod 9663676416), clock 30, endpoint 118827974 + 129140163 z. -/
def route1013 : Chain :=
  ⟨⟨8892005842, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8892005842 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 7718831 (mod 8388608): B = 8892093394 (mod 9663676416), clock 30, endpoint 118829144 + 129140163 z. -/
def route1014 : Chain :=
  ⟨⟨8892093394, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8892093394 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 7718899 (mod 8388608): B = 8892171730 (mod 9663676416), clock 30, endpoint 39610064 + 43046721 z. -/
def route1015 : Chain :=
  ⟨⟨8892171730, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8892171730 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 7718950 (mod 8388608): B = 8892230482 (mod 9663676416), clock 30, endpoint 356492927 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨8892230482, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8892230482 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 7719824 (mod 8388608): B = 8893237330 (mod 9663676416), clock 30, endpoint 356533292 + 387420489 z. -/
def route1017 : Chain :=
  ⟨⟨8893237330, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8893237330 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 7719870 (mod 8388608): B = 8893290322 (mod 9663676416), clock 30, endpoint 356535416 + 387420489 z. -/
def route1018 : Chain :=
  ⟨⟨8893290322, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8893290322 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 7720120 (mod 8388608): B = 8893578322 (mod 9663676416), clock 30, endpoint 1069640885 + 1162261467 z. -/
def route1019 : Chain :=
  ⟨⟨8893578322, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8893578322 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 7720292 (mod 8388608): B = 8893776466 (mod 9663676416), clock 30, endpoint 1069664717 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨8893776466, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8893776466 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 7720389 (mod 8388608): B = 8893888210 (mod 9663676416), clock 30, endpoint 118853129 + 129140163 z. -/
def route1021 : Chain :=
  ⟨⟨8893888210, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8893888210 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 7720862 (mod 8388608): B = 8894433106 (mod 9663676416), clock 30, endpoint 1069743692 + 1162261467 z. -/
def route1022 : Chain :=
  ⟨⟨8894433106, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8894433106 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 7721086 (mod 8388608): B = 8894691154 (mod 9663676416), clock 30, endpoint 356591576 + 387420489 z. -/
def route1023 : Chain :=
  ⟨⟨8894691154, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8894691154 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 7721351 (mod 8388608): B = 8894996434 (mod 9663676416), clock 30, endpoint 356603816 + 387420489 z. -/
def route1024 : Chain :=
  ⟨⟨8894996434, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8894996434 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 7721542 (mod 8388608): B = 8895216466 (mod 9663676416), clock 30, endpoint 356612636 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨8895216466, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8895216466 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 7721991 (mod 8388608): B = 8895733714 (mod 9663676416), clock 30, endpoint 3209700350 + 3486784401 z. -/
def route1026 : Chain :=
  ⟨⟨8895733714, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8895733714 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 7722599 (mod 8388608): B = 8896434130 (mod 9663676416), clock 30, endpoint 3209953070 + 3486784401 z. -/
def route1027 : Chain :=
  ⟨⟨8896434130, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8896434130 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 7722872 (mod 8388608): B = 8896748626 (mod 9663676416), clock 30, endpoint 356674061 + 387420489 z. -/
def route1028 : Chain :=
  ⟨⟨8896748626, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8896748626 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 7723530 (mod 8388608): B = 8897506642 (mod 9663676416), clock 30, endpoint 1070113349 + 1162261467 z. -/
def route1029 : Chain :=
  ⟨⟨8897506642, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8897506642 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 7723862 (mod 8388608): B = 8897889106 (mod 9663676416), clock 30, endpoint 1070159348 + 1162261467 z. -/
def route1030 : Chain :=
  ⟨⟨8897889106, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8897889106 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 7724142 (mod 8388608): B = 8898211666 (mod 9663676416), clock 30, endpoint 3210594428 + 3486784401 z. -/
def route1031 : Chain :=
  ⟨⟨8898211666, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8898211666 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 7724242 (mod 8388608): B = 8898326866 (mod 9663676416), clock 30, endpoint 1070211998 + 1162261467 z. -/
def route1032 : Chain :=
  ⟨⟨8898326866, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8898326866 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 7725054 (mod 8388608): B = 8899262290 (mod 9663676416), clock 30, endpoint 3210973508 + 3486784401 z. -/
def route1033 : Chain :=
  ⟨⟨8899262290, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8899262290 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 7725234 (mod 8388608): B = 8899469650 (mod 9663676416), clock 30, endpoint 3211048325 + 3486784401 z. -/
def route1034 : Chain :=
  ⟨⟨8899469650, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8899469650 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 7725497 (mod 8388608): B = 8899772626 (mod 9663676416), clock 30, endpoint 39643922 + 43046721 z. -/
def route1035 : Chain :=
  ⟨⟨8899772626, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8899772626 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 7725783 (mod 8388608): B = 8900102098 (mod 9663676416), clock 30, endpoint 3211276529 + 3486784401 z. -/
def route1036 : Chain :=
  ⟨⟨8900102098, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8900102098 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 7726239 (mod 8388608): B = 8900627410 (mod 9663676416), clock 30, endpoint 356829563 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨8900627410, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8900627410 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 7726424 (mod 8388608): B = 8900840530 (mod 9663676416), clock 30, endpoint 118946036 + 129140163 z. -/
def route1038 : Chain :=
  ⟨⟨8900840530, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8900840530 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 7726765 (mod 8388608): B = 8901233362 (mod 9663676416), clock 30, endpoint 39650429 + 43046721 z. -/
def route1039 : Chain :=
  ⟨⟨8901233362, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8901233362 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 7726918 (mod 8388608): B = 8901409618 (mod 9663676416), clock 30, endpoint 118953641 + 129140163 z. -/
def route1040 : Chain :=
  ⟨⟨8901409618, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8901409618 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 7727207 (mod 8388608): B = 8901742546 (mod 9663676416), clock 30, endpoint 39652697 + 43046721 z. -/
def route1041 : Chain :=
  ⟨⟨8901742546, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8901742546 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 7727619 (mod 8388608): B = 8902217170 (mod 9663676416), clock 30, endpoint 1070679890 + 1162261467 z. -/
def route1042 : Chain :=
  ⟨⟨8902217170, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8902217170 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 7727791 (mod 8388608): B = 8902415314 (mod 9663676416), clock 30, endpoint 39655694 + 43046721 z. -/
def route1043 : Chain :=
  ⟨⟨8902415314, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8902415314 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 7727799 (mod 8388608): B = 8902424530 (mod 9663676416), clock 30, endpoint 1070704829 + 1162261467 z. -/
def route1044 : Chain :=
  ⟨⟨8902424530, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8902424530 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 7727859 (mod 8388608): B = 8902493650 (mod 9663676416), clock 30, endpoint 1070713142 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨8902493650, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8902493650 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 7727995 (mod 8388608): B = 8902650322 (mod 9663676416), clock 30, endpoint 13218914 + 14348907 z. -/
def route1046 : Chain :=
  ⟨⟨8902650322, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8902650322 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 7728451 (mod 8388608): B = 8903175634 (mod 9663676416), clock 30, endpoint 356931722 + 387420489 z. -/
def route1047 : Chain :=
  ⟨⟨8903175634, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8903175634 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 7728679 (mod 8388608): B = 8903438290 (mod 9663676416), clock 30, endpoint 356942252 + 387420489 z. -/
def route1048 : Chain :=
  ⟨⟨8903438290, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8903438290 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 7728869 (mod 8388608): B = 8903657170 (mod 9663676416), clock 30, endpoint 356951027 + 387420489 z. -/
def route1049 : Chain :=
  ⟨⟨8903657170, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8903657170 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 7729287 (mod 8388608): B = 8904138706 (mod 9663676416), clock 30, endpoint 356970332 + 387420489 z. -/
def route1050 : Chain :=
  ⟨⟨8904138706, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8904138706 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 7729507 (mod 8388608): B = 8904392146 (mod 9663676416), clock 30, endpoint 356980493 + 387420489 z. -/
def route1051 : Chain :=
  ⟨⟨8904392146, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8904392146 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 7729621 (mod 8388608): B = 8904523474 (mod 9663676416), clock 30, endpoint 356985758 + 387420489 z. -/
def route1052 : Chain :=
  ⟨⟨8904523474, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8904523474 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 7729694 (mod 8388608): B = 8904607570 (mod 9663676416), clock 30, endpoint 1070967386 + 1162261467 z. -/
def route1053 : Chain :=
  ⟨⟨8904607570, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8904607570 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 7730085 (mod 8388608): B = 8905058002 (mod 9663676416), clock 30, endpoint 357007187 + 387420489 z. -/
def route1054 : Chain :=
  ⟨⟨8905058002, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8905058002 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 7730488 (mod 8388608): B = 8905522258 (mod 9663676416), clock 30, endpoint 357025799 + 387420489 z. -/
def route1055 : Chain :=
  ⟨⟨8905522258, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8905522258 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 7730562 (mod 8388608): B = 8905607506 (mod 9663676416), clock 30, endpoint 3213262946 + 3486784401 z. -/
def route1056 : Chain :=
  ⟨⟨8905607506, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8905607506 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 7731305 (mod 8388608): B = 8906463442 (mod 9663676416), clock 30, endpoint 1071190595 + 1162261467 z. -/
def route1057 : Chain :=
  ⟨⟨8906463442, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8906463442 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 7731433 (mod 8388608): B = 8906610898 (mod 9663676416), clock 30, endpoint 119023148 + 129140163 z. -/
def route1058 : Chain :=
  ⟨⟨8906610898, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8906610898 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 7731661 (mod 8388608): B = 8906873554 (mod 9663676416), clock 30, endpoint 119026658 + 129140163 z. -/
def route1059 : Chain :=
  ⟨⟨8906873554, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8906873554 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 7732687 (mod 8388608): B = 8908055506 (mod 9663676416), clock 30, endpoint 119042453 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨8908055506, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8908055506 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 7733125 (mod 8388608): B = 8908560082 (mod 9663676416), clock 30, endpoint 357147587 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨8908560082, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8908560082 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 7733637 (mod 8388608): B = 8909149906 (mod 9663676416), clock 30, endpoint 119057078 + 129140163 z. -/
def route1062 : Chain :=
  ⟨⟨8909149906, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8909149906 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 7733834 (mod 8388608): B = 8909376850 (mod 9663676416), clock 30, endpoint 1071540992 + 1162261467 z. -/
def route1063 : Chain :=
  ⟨⟨8909376850, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8909376850 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 7733933 (mod 8388608): B = 8909490898 (mod 9663676416), clock 30, endpoint 39687212 + 43046721 z. -/
def route1064 : Chain :=
  ⟨⟨8909490898, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8909490898 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 7734326 (mod 8388608): B = 8909943634 (mod 9663676416), clock 30, endpoint 357203054 + 387420489 z. -/
def route1065 : Chain :=
  ⟨⟨8909943634, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8909943634 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 7734435 (mod 8388608): B = 8910069202 (mod 9663676416), clock 30, endpoint 119069363 + 129140163 z. -/
def route1066 : Chain :=
  ⟨⟨8910069202, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8910069202 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 7734442 (mod 8388608): B = 8910077266 (mod 9663676416), clock 30, endpoint 1071625232 + 1162261467 z. -/
def route1067 : Chain :=
  ⟨⟨8910077266, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8910077266 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 7734663 (mod 8388608): B = 8910331858 (mod 9663676416), clock 30, endpoint 119072873 + 129140163 z. -/
def route1068 : Chain :=
  ⟨⟨8910331858, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8910331858 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 7734675 (mod 8388608): B = 8910345682 (mod 9663676416), clock 30, endpoint 357219173 + 387420489 z. -/
def route1069 : Chain :=
  ⟨⟨8910345682, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8910345682 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 7734936 (mod 8388608): B = 8910646354 (mod 9663676416), clock 30, endpoint 1071693677 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨8910646354, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8910646354 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 7735035 (mod 8388608): B = 8910760402 (mod 9663676416), clock 30, endpoint 13230956 + 14348907 z. -/
def route1071 : Chain :=
  ⟨⟨8910760402, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8910760402 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 7735326 (mod 8388608): B = 8911095634 (mod 9663676416), clock 30, endpoint 1071747713 + 1162261467 z. -/
def route1072 : Chain :=
  ⟨⟨8911095634, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8911095634 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 7735428 (mod 8388608): B = 8911213138 (mod 9663676416), clock 30, endpoint 357253949 + 387420489 z. -/
def route1073 : Chain :=
  ⟨⟨8911213138, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8911213138 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 7735630 (mod 8388608): B = 8911445842 (mod 9663676416), clock 30, endpoint 1071789833 + 1162261467 z. -/
def route1074 : Chain :=
  ⟨⟨8911445842, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8911445842 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 7735662 (mod 8388608): B = 8911482706 (mod 9663676416), clock 30, endpoint 3215382797 + 3486784401 z. -/
def route1075 : Chain :=
  ⟨⟨8911482706, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8911482706 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 7735694 (mod 8388608): B = 8911519570 (mod 9663676416), clock 30, endpoint 357266234 + 387420489 z. -/
def route1076 : Chain :=
  ⟨⟨8911519570, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8911519570 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 7736121 (mod 8388608): B = 8912011474 (mod 9663676416), clock 30, endpoint 119095319 + 129140163 z. -/
def route1077 : Chain :=
  ⟨⟨8912011474, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8912011474 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 7736196 (mod 8388608): B = 8912097874 (mod 9663676416), clock 30, endpoint 357289418 + 387420489 z. -/
def route1078 : Chain :=
  ⟨⟨8912097874, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8912097874 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 7736352 (mod 8388608): B = 8912277586 (mod 9663676416), clock 30, endpoint 1071889868 + 1162261467 z. -/
def route1079 : Chain :=
  ⟨⟨8912277586, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8912277586 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 7736424 (mod 8388608): B = 8912360530 (mod 9663676416), clock 30, endpoint 357299948 + 387420489 z. -/
def route1080 : Chain :=
  ⟨⟨8912360530, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8912360530 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 7736474 (mod 8388608): B = 8912418130 (mod 9663676416), clock 30, endpoint 9647160932 + 10460353203 z. -/
def route1081 : Chain :=
  ⟨⟨8912418130, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8912418130 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 7737171 (mod 8388608): B = 8913221074 (mod 9663676416), clock 30, endpoint 119111483 + 129140163 z. -/
def route1082 : Chain :=
  ⟨⟨8913221074, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8913221074 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 7737336 (mod 8388608): B = 8913411154 (mod 9663676416), clock 30, endpoint 357342068 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨8913411154, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8913411154 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 7737793 (mod 8388608): B = 8913937618 (mod 9663676416), clock 30, endpoint 1072089521 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨8913937618, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8913937618 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 7738594 (mod 8388608): B = 8914860370 (mod 9663676416), clock 30, endpoint 1072200503 + 1162261467 z. -/
def route1085 : Chain :=
  ⟨⟨8914860370, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8914860370 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 7738732 (mod 8388608): B = 8915019346 (mod 9663676416), clock 30, endpoint 357406541 + 387420489 z. -/
def route1086 : Chain :=
  ⟨⟨8915019346, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8915019346 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 7738807 (mod 8388608): B = 8915105746 (mod 9663676416), clock 30, endpoint 1072230014 + 1162261467 z. -/
def route1087 : Chain :=
  ⟨⟨8915105746, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8915105746 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 7739444 (mod 8388608): B = 8915839570 (mod 9663676416), clock 30, endpoint 119146475 + 129140163 z. -/
def route1088 : Chain :=
  ⟨⟨8915839570, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8915839570 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 7739565 (mod 8388608): B = 8915978962 (mod 9663676416), clock 30, endpoint 119148338 + 129140163 z. -/
def route1089 : Chain :=
  ⟨⟨8915978962, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8915978962 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 7740014 (mod 8388608): B = 8916496210 (mod 9663676416), clock 30, endpoint 119155250 + 129140163 z. -/
def route1090 : Chain :=
  ⟨⟨8916496210, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8916496210 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 7740418 (mod 8388608): B = 8916961618 (mod 9663676416), clock 30, endpoint 1072453223 + 1162261467 z. -/
def route1091 : Chain :=
  ⟨⟨8916961618, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8916961618 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 7740454 (mod 8388608): B = 8917003090 (mod 9663676416), clock 30, endpoint 1072458209 + 1162261467 z. -/
def route1092 : Chain :=
  ⟨⟨8917003090, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8917003090 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 7741007 (mod 8388608): B = 8917640146 (mod 9663676416), clock 30, endpoint 357511610 + 387420489 z. -/
def route1093 : Chain :=
  ⟨⟨8917640146, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8917640146 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 7741329 (mod 8388608): B = 8918011090 (mod 9663676416), clock 30, endpoint 39725165 + 43046721 z. -/
def route1094 : Chain :=
  ⟨⟨8918011090, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8918011090 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 7741349 (mod 8388608): B = 8918034130 (mod 9663676416), clock 30, endpoint 357527405 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨8918034130, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8918034130 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 7742192 (mod 8388608): B = 8919005266 (mod 9663676416), clock 30, endpoint 357566339 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨8919005266, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8919005266 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 7742259 (mod 8388608): B = 8919082450 (mod 9663676416), clock 30, endpoint 3218124887 + 3486784401 z. -/
def route1097 : Chain :=
  ⟨⟨8919082450, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8919082450 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 7742420 (mod 8388608): B = 8919267922 (mod 9663676416), clock 30, endpoint 357576869 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨8919267922, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8919267922 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 7742883 (mod 8388608): B = 8919801298 (mod 9663676416), clock 30, endpoint 357598253 + 387420489 z. -/
def route1099 : Chain :=
  ⟨⟨8919801298, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8919801298 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 7742904 (mod 8388608): B = 8919825490 (mod 9663676416), clock 30, endpoint 1072797662 + 1162261467 z. -/
def route1100 : Chain :=
  ⟨⟨8919825490, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8919825490 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 7743857 (mod 8388608): B = 8920923346 (mod 9663676416), clock 30, endpoint 357643235 + 387420489 z. -/
def route1101 : Chain :=
  ⟨⟨8920923346, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8920923346 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 7744230 (mod 8388608): B = 8921353042 (mod 9663676416), clock 30, endpoint 3218944151 + 3486784401 z. -/
def route1102 : Chain :=
  ⟨⟨8921353042, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8921353042 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 7744462 (mod 8388608): B = 8921620306 (mod 9663676416), clock 30, endpoint 1073013527 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨8921620306, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8921620306 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 7744574 (mod 8388608): B = 8921749330 (mod 9663676416), clock 30, endpoint 119225450 + 129140163 z. -/
def route1104 : Chain :=
  ⟨⟨8921749330, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8921749330 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 7744576 (mod 8388608): B = 8921751634 (mod 9663676416), clock 30, endpoint 1073029322 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨8921751634, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8921751634 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 7744918 (mod 8388608): B = 8922145618 (mod 9663676416), clock 30, endpoint 1073076707 + 1162261467 z. -/
def route1106 : Chain :=
  ⟨⟨8922145618, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8922145618 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 7745217 (mod 8388608): B = 8922490066 (mod 9663676416), clock 30, endpoint 1073118134 + 1162261467 z. -/
def route1107 : Chain :=
  ⟨⟨8922490066, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8922490066 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 7745269 (mod 8388608): B = 8922549970 (mod 9663676416), clock 30, endpoint 119236151 + 129140163 z. -/
def route1108 : Chain :=
  ⟨⟨8922549970, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8922549970 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 7746358 (mod 8388608): B = 8923804498 (mod 9663676416), clock 30, endpoint 357758741 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨8923804498, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8923804498 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 7747579 (mod 8388608): B = 8925211090 (mod 9663676416), clock 30, endpoint 357815132 + 387420489 z. -/
def route1110 : Chain :=
  ⟨⟨8925211090, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8925211090 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 7747726 (mod 8388608): B = 8925380434 (mod 9663676416), clock 30, endpoint 357821921 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨8925380434, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8925380434 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 7748395 (mod 8388608): B = 8926151122 (mod 9663676416), clock 30, endpoint 357852818 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨8926151122, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8926151122 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 7748403 (mod 8388608): B = 8926160338 (mod 9663676416), clock 30, endpoint 3220678685 + 3486784401 z. -/
def route1113 : Chain :=
  ⟨⟨8926160338, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8926160338 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 7749605 (mod 8388608): B = 8927545042 (mod 9663676416), clock 30, endpoint 1073726102 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨8927545042, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8927545042 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 7749809 (mod 8388608): B = 8927780050 (mod 9663676416), clock 30, endpoint 3221263100 + 3486784401 z. -/
def route1115 : Chain :=
  ⟨⟨8927780050, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8927780050 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 7749811 (mod 8388608): B = 8927782354 (mod 9663676416), clock 30, endpoint 119306072 + 129140163 z. -/
def route1116 : Chain :=
  ⟨⟨8927782354, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8927782354 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 7749999 (mod 8388608): B = 8927998930 (mod 9663676416), clock 30, endpoint 3221342075 + 3486784401 z. -/
def route1117 : Chain :=
  ⟨⟨8927998930, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8927998930 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 7750001 (mod 8388608): B = 8928001234 (mod 9663676416), clock 30, endpoint 119308997 + 129140163 z. -/
def route1118 : Chain :=
  ⟨⟨8928001234, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8928001234 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 7750486 (mod 8388608): B = 8928559954 (mod 9663676416), clock 30, endpoint 1073848166 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨8928559954, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8928559954 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 7750744 (mod 8388608): B = 8928857170 (mod 9663676416), clock 30, endpoint 3221651738 + 3486784401 z. -/
def route1120 : Chain :=
  ⟨⟨8928857170, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8928857170 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 7750826 (mod 8388608): B = 8928951634 (mod 9663676416), clock 30, endpoint 3221685821 + 3486784401 z. -/
def route1121 : Chain :=
  ⟨⟨8928951634, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8928951634 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 7751275 (mod 8388608): B = 8929468882 (mod 9663676416), clock 30, endpoint 39776204 + 43046721 z. -/
def route1122 : Chain :=
  ⟨⟨8929468882, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8929468882 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 7751538 (mod 8388608): B = 8929771858 (mod 9663676416), clock 30, endpoint 1073993924 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨8929771858, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8929771858 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 7751731 (mod 8388608): B = 8929994194 (mod 9663676416), clock 30, endpoint 3222061991 + 3486784401 z. -/
def route1124 : Chain :=
  ⟨⟨8929994194, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8929994194 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 7751918 (mod 8388608): B = 8930209618 (mod 9663676416), clock 30, endpoint 1074046574 + 1162261467 z. -/
def route1125 : Chain :=
  ⟨⟨8930209618, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8930209618 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 7752006 (mod 8388608): B = 8930310994 (mod 9663676416), clock 30, endpoint 1074058766 + 1162261467 z. -/
def route1126 : Chain :=
  ⟨⟨8930310994, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8930310994 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 7752514 (mod 8388608): B = 8930896210 (mod 9663676416), clock 30, endpoint 358043051 + 387420489 z. -/
def route1127 : Chain :=
  ⟨⟨8930896210, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8930896210 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 7752967 (mod 8388608): B = 8931418066 (mod 9663676416), clock 30, endpoint 1074191915 + 1162261467 z. -/
def route1128 : Chain :=
  ⟨⟨8931418066, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8931418066 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 7753054 (mod 8388608): B = 8931518290 (mod 9663676416), clock 30, endpoint 358067990 + 387420489 z. -/
def route1129 : Chain :=
  ⟨⟨8931518290, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8931518290 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 7753119 (mod 8388608): B = 8931593170 (mod 9663676416), clock 30, endpoint 1074212975 + 1162261467 z. -/
def route1130 : Chain :=
  ⟨⟨8931593170, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8931593170 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 7753299 (mod 8388608): B = 8931800530 (mod 9663676416), clock 30, endpoint 39786590 + 43046721 z. -/
def route1131 : Chain :=
  ⟨⟨8931800530, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8931800530 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 7753320 (mod 8388608): B = 8931824722 (mod 9663676416), clock 30, endpoint 358080275 + 387420489 z. -/
def route1132 : Chain :=
  ⟨⟨8931824722, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8931824722 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 7753542 (mod 8388608): B = 8932080466 (mod 9663676416), clock 30, endpoint 119363510 + 129140163 z. -/
def route1133 : Chain :=
  ⟨⟨8932080466, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8932080466 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 7753951 (mod 8388608): B = 8932551634 (mod 9663676416), clock 30, endpoint 358109417 + 387420489 z. -/
def route1134 : Chain :=
  ⟨⟨8932551634, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8932551634 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 7754005 (mod 8388608): B = 8932613842 (mod 9663676416), clock 30, endpoint 119370638 + 129140163 z. -/
def route1135 : Chain :=
  ⟨⟨8932613842, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8932613842 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 7754064 (mod 8388608): B = 8932681810 (mod 9663676416), clock 30, endpoint 1074343907 + 1162261467 z. -/
def route1136 : Chain :=
  ⟨⟨8932681810, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8932681810 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 7754672 (mod 8388608): B = 8933382226 (mod 9663676416), clock 30, endpoint 1074428147 + 1162261467 z. -/
def route1137 : Chain :=
  ⟨⟨8933382226, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8933382226 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 7755055 (mod 8388608): B = 8933823442 (mod 9663676416), clock 30, endpoint 119386802 + 129140163 z. -/
def route1138 : Chain :=
  ⟨⟨8933823442, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8933823442 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 7755334 (mod 8388608): B = 8934144850 (mod 9663676416), clock 30, endpoint 358173290 + 387420489 z. -/
def route1139 : Chain :=
  ⟨⟨8934144850, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8934144850 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 7755572 (mod 8388608): B = 8934419026 (mod 9663676416), clock 30, endpoint 39798254 + 43046721 z. -/
def route1140 : Chain :=
  ⟨⟨8934419026, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8934419026 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 7755927 (mod 8388608): B = 8934827986 (mod 9663676416), clock 30, endpoint 358200677 + 387420489 z. -/
def route1141 : Chain :=
  ⟨⟨8934827986, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8934827986 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 7756286 (mod 8388608): B = 8935241554 (mod 9663676416), clock 30, endpoint 1074651770 + 1162261467 z. -/
def route1142 : Chain :=
  ⟨⟨8935241554, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8935241554 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 7756421 (mod 8388608): B = 8935397074 (mod 9663676416), clock 30, endpoint 3224011430 + 3486784401 z. -/
def route1143 : Chain :=
  ⟨⟨8935397074, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8935397074 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 7756606 (mod 8388608): B = 8935610194 (mod 9663676416), clock 30, endpoint 119410679 + 129140163 z. -/
def route1144 : Chain :=
  ⟨⟨8935610194, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8935610194 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 7756806 (mod 8388608): B = 8935840594 (mod 9663676416), clock 30, endpoint 358241273 + 387420489 z. -/
def route1145 : Chain :=
  ⟨⟨8935840594, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8935840594 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 7757589 (mod 8388608): B = 8936742610 (mod 9663676416), clock 30, endpoint 358277438 + 387420489 z. -/
def route1146 : Chain :=
  ⟨⟨8936742610, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8936742610 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 7757691 (mod 8388608): B = 8936860114 (mod 9663676416), clock 30, endpoint 13269710 + 14348907 z. -/
def route1147 : Chain :=
  ⟨⟨8936860114, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8936860114 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 7757734 (mod 8388608): B = 8936909650 (mod 9663676416), clock 30, endpoint 3224557181 + 3486784401 z. -/
def route1148 : Chain :=
  ⟨⟨8936909650, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8936909650 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 7757834 (mod 8388608): B = 8937024850 (mod 9663676416), clock 30, endpoint 1074866249 + 1162261467 z. -/
def route1149 : Chain :=
  ⟨⟨8937024850, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8937024850 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 7759233 (mod 8388608): B = 8938636498 (mod 9663676416), clock 30, endpoint 358353362 + 387420489 z. -/
def route1150 : Chain :=
  ⟨⟨8938636498, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8938636498 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 7759271 (mod 8388608): B = 8938680274 (mod 9663676416), clock 30, endpoint 358355117 + 387420489 z. -/
def route1151 : Chain :=
  ⟨⟨8938680274, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8938680274 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 7759409 (mod 8388608): B = 8938839250 (mod 9663676416), clock 30, endpoint 1075084469 + 1162261467 z. -/
def route1152 : Chain :=
  ⟨⟨8938839250, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8938839250 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 7759923 (mod 8388608): B = 8939431378 (mod 9663676416), clock 30, endpoint 3225467054 + 3486784401 z. -/
def route1153 : Chain :=
  ⟨⟨8939431378, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8939431378 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 7760077 (mod 8388608): B = 8939608786 (mod 9663676416), clock 30, endpoint 358392341 + 387420489 z. -/
def route1154 : Chain :=
  ⟨⟨8939608786, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8939608786 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 7760115 (mod 8388608): B = 8939652562 (mod 9663676416), clock 30, endpoint 358394096 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨8939652562, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8939652562 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 7760294 (mod 8388608): B = 8939858770 (mod 9663676416), clock 30, endpoint 1075207088 + 1162261467 z. -/
def route1156 : Chain :=
  ⟨⟨8939858770, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8939858770 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 7760370 (mod 8388608): B = 8939946322 (mod 9663676416), clock 30, endpoint 1075217618 + 1162261467 z. -/
def route1157 : Chain :=
  ⟨⟨8939946322, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8939946322 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 7760639 (mod 8388608): B = 8940256210 (mod 9663676416), clock 30, endpoint 358418297 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨8940256210, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8940256210 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 7760735 (mod 8388608): B = 8940366802 (mod 9663676416), clock 30, endpoint 9677413703 + 10460353203 z. -/
def route1159 : Chain :=
  ⟨⟨8940366802, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8940366802 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 7760750 (mod 8388608): B = 8940384082 (mod 9663676416), clock 30, endpoint 1075270268 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨8940384082, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8940384082 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 7760767 (mod 8388608): B = 8940403666 (mod 9663676416), clock 30, endpoint 358424210 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨8940403666, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8940403666 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 7760943 (mod 8388608): B = 8940606418 (mod 9663676416), clock 30, endpoint 358432337 + 387420489 z. -/
def route1162 : Chain :=
  ⟨⟨8940606418, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8940606418 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 7761038 (mod 8388608): B = 8940715858 (mod 9663676416), clock 30, endpoint 1075310174 + 1162261467 z. -/
def route1163 : Chain :=
  ⟨⟨8940715858, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8940715858 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 7761206 (mod 8388608): B = 8940909394 (mod 9663676416), clock 30, endpoint 1075333448 + 1162261467 z. -/
def route1164 : Chain :=
  ⟨⟨8940909394, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8940909394 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 7761285 (mod 8388608): B = 8941000402 (mod 9663676416), clock 30, endpoint 358448132 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨8941000402, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8941000402 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 7761358 (mod 8388608): B = 8941084498 (mod 9663676416), clock 30, endpoint 1075354508 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨8941084498, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8941084498 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 7761399 (mod 8388608): B = 8941131730 (mod 9663676416), clock 30, endpoint 358453397 + 387420489 z. -/
def route1167 : Chain :=
  ⟨⟨8941131730, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8941131730 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 7761400 (mod 8388608): B = 8941132882 (mod 9663676416), clock 30, endpoint 3226080980 + 3486784401 z. -/
def route1168 : Chain :=
  ⟨⟨8941132882, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8941132882 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 7761743 (mod 8388608): B = 8941528018 (mod 9663676416), clock 30, endpoint 119489762 + 129140163 z. -/
def route1169 : Chain :=
  ⟨⟨8941528018, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8941528018 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 7761753 (mod 8388608): B = 8941539538 (mod 9663676416), clock 30, endpoint 1075409237 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨8941539538, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8941539538 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 7761848 (mod 8388608): B = 8941648978 (mod 9663676416), clock 30, endpoint 358474133 + 387420489 z. -/
def route1171 : Chain :=
  ⟨⟨8941648978, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8941648978 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 7761966 (mod 8388608): B = 8941784914 (mod 9663676416), clock 30, endpoint 1075438748 + 1162261467 z. -/
def route1172 : Chain :=
  ⟨⟨8941784914, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8941784914 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 7762539 (mod 8388608): B = 8942445010 (mod 9663676416), clock 30, endpoint 358506047 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨8942445010, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8942445010 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 7762568 (mod 8388608): B = 8942478418 (mod 9663676416), clock 30, endpoint 3226566467 + 3486784401 z. -/
def route1174 : Chain :=
  ⟨⟨8942478418, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8942478418 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 7763281 (mod 8388608): B = 8943299794 (mod 9663676416), clock 30, endpoint 1075620944 + 1162261467 z. -/
def route1175 : Chain :=
  ⟨⟨8943299794, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8943299794 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 7763845 (mod 8388608): B = 8943949522 (mod 9663676416), clock 30, endpoint 358566365 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨8943949522, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8943949522 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 7764223 (mod 8388608): B = 8944384978 (mod 9663676416), clock 30, endpoint 1075751462 + 1162261467 z. -/
def route1177 : Chain :=
  ⟨⟨8944384978, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8944384978 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 7764487 (mod 8388608): B = 8944689106 (mod 9663676416), clock 30, endpoint 1075788038 + 1162261467 z. -/
def route1178 : Chain :=
  ⟨⟨8944689106, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8944689106 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 7766213 (mod 8388608): B = 8946677458 (mod 9663676416), clock 30, endpoint 119558576 + 129140163 z. -/
def route1179 : Chain :=
  ⟨⟨8946677458, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8946677458 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 7766439 (mod 8388608): B = 8946937810 (mod 9663676416), clock 30, endpoint 3228175478 + 3486784401 z. -/
def route1180 : Chain :=
  ⟨⟨8946937810, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8946937810 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 7766759 (mod 8388608): B = 8947306450 (mod 9663676416), clock 30, endpoint 119566982 + 129140163 z. -/
def route1181 : Chain :=
  ⟨⟨8947306450, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8947306450 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 7766783 (mod 8388608): B = 8947334098 (mod 9663676416), clock 30, endpoint 119567351 + 129140163 z. -/
def route1182 : Chain :=
  ⟨⟨8947334098, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8947334098 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 7766795 (mod 8388608): B = 8947347922 (mod 9663676416), clock 30, endpoint 358702607 + 387420489 z. -/
def route1183 : Chain :=
  ⟨⟨8947347922, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8947347922 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 7766841 (mod 8388608): B = 8947400914 (mod 9663676416), clock 30, endpoint 358704731 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨8947400914, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8947400914 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 7766990 (mod 8388608): B = 8947572562 (mod 9663676416), clock 30, endpoint 1076134835 + 1162261467 z. -/
def route1185 : Chain :=
  ⟨⟨8947572562, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8947572562 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 7767123 (mod 8388608): B = 8947725778 (mod 9663676416), clock 30, endpoint 29056138094 + 31381059609 z. -/
def route1186 : Chain :=
  ⟨⟨8947725778, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8947725778 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 7767543 (mod 8388608): B = 8948209618 (mod 9663676416), clock 30, endpoint 119579051 + 129140163 z. -/
def route1187 : Chain :=
  ⟨⟨8948209618, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8948209618 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 7767809 (mod 8388608): B = 8948516050 (mod 9663676416), clock 30, endpoint 119583146 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨8948516050, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8948516050 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 7767870 (mod 8388608): B = 8948586322 (mod 9663676416), clock 30, endpoint 39861362 + 43046721 z. -/
def route1189 : Chain :=
  ⟨⟨8948586322, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8948586322 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 7768130 (mod 8388608): B = 8948885842 (mod 9663676416), clock 30, endpoint 1076292785 + 1162261467 z. -/
def route1190 : Chain :=
  ⟨⟨8948885842, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8948885842 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 7768202 (mod 8388608): B = 8948968786 (mod 9663676416), clock 30, endpoint 358767587 + 387420489 z. -/
def route1191 : Chain :=
  ⟨⟨8948968786, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8948968786 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 7768206 (mod 8388608): B = 8948973394 (mod 9663676416), clock 30, endpoint 1076303315 + 1162261467 z. -/
def route1192 : Chain :=
  ⟨⟨8948973394, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8948973394 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 7768366 (mod 8388608): B = 8949157714 (mod 9663676416), clock 30, endpoint 9686929340 + 10460353203 z. -/
def route1193 : Chain :=
  ⟨⟨8949157714, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8949157714 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 7768436 (mod 8388608): B = 8949238354 (mod 9663676416), clock 30, endpoint 1076335181 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨8949238354, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8949238354 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 7768658 (mod 8388608): B = 8949494098 (mod 9663676416), clock 30, endpoint 358788647 + 387420489 z. -/
def route1195 : Chain :=
  ⟨⟨8949494098, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8949494098 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 7769030 (mod 8388608): B = 8949922642 (mod 9663676416), clock 30, endpoint 358805828 + 387420489 z. -/
def route1196 : Chain :=
  ⟨⟨8949922642, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8949922642 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 7769152 (mod 8388608): B = 8950063186 (mod 9663676416), clock 30, endpoint 358811462 + 387420489 z. -/
def route1197 : Chain :=
  ⟨⟨8950063186, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8950063186 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 7769331 (mod 8388608): B = 8950269394 (mod 9663676416), clock 30, endpoint 1076459186 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨8950269394, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8950269394 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 7769726 (mod 8388608): B = 8950724434 (mod 9663676416), clock 30, endpoint 1076513915 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨8950724434, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8950724434 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 7770167 (mod 8388608): B = 8951232466 (mod 9663676416), clock 30, endpoint 1076575016 + 1162261467 z. -/
def route1200 : Chain :=
  ⟨⟨8951232466, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8951232466 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 7770353 (mod 8388608): B = 8951446738 (mod 9663676416), clock 30, endpoint 358866929 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨8951446738, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8951446738 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 7771183 (mod 8388608): B = 8952402898 (mod 9663676416), clock 30, endpoint 1076715785 + 1162261467 z. -/
def route1202 : Chain :=
  ⟨⟨8952402898, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8952402898 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 7771205 (mod 8388608): B = 8952428242 (mod 9663676416), clock 30, endpoint 119635427 + 129140163 z. -/
def route1203 : Chain :=
  ⟨⟨8952428242, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8952428242 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 7771434 (mod 8388608): B = 8952692050 (mod 9663676416), clock 30, endpoint 1076750561 + 1162261467 z. -/
def route1204 : Chain :=
  ⟨⟨8952692050, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8952692050 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 7772042 (mod 8388608): B = 8953392466 (mod 9663676416), clock 30, endpoint 1076834801 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨8953392466, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8953392466 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 7772118 (mod 8388608): B = 8953480018 (mod 9663676416), clock 30, endpoint 1076845331 + 1162261467 z. -/
def route1206 : Chain :=
  ⟨⟨8953480018, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8953480018 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 7772406 (mod 8388608): B = 8953811794 (mod 9663676416), clock 30, endpoint 1076885234 + 1162261467 z. -/
def route1207 : Chain :=
  ⟨⟨8953811794, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8953811794 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 7772993 (mod 8388608): B = 8954488018 (mod 9663676416), clock 30, endpoint 39887651 + 43046721 z. -/
def route1208 : Chain :=
  ⟨⟨8954488018, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8954488018 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 7773058 (mod 8388608): B = 8954562898 (mod 9663676416), clock 30, endpoint 1076975570 + 1162261467 z. -/
def route1209 : Chain :=
  ⟨⟨8954562898, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8954562898 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 7773376 (mod 8388608): B = 8954929234 (mod 9663676416), clock 30, endpoint 3231058889 + 3486784401 z. -/
def route1210 : Chain :=
  ⟨⟨8954929234, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8954929234 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 7773388 (mod 8388608): B = 8954943058 (mod 9663676416), clock 30, endpoint 119669033 + 129140163 z. -/
def route1211 : Chain :=
  ⟨⟨8954943058, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8954943058 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 7773454 (mod 8388608): B = 8955019090 (mod 9663676416), clock 30, endpoint 359010146 + 387420489 z. -/
def route1212 : Chain :=
  ⟨⟨8955019090, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8955019090 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 7773914 (mod 8388608): B = 8955549010 (mod 9663676416), clock 30, endpoint 3231282512 + 3486784401 z. -/
def route1213 : Chain :=
  ⟨⟨8955549010, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8955549010 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 7774072 (mod 8388608): B = 8955731026 (mod 9663676416), clock 30, endpoint 119679563 + 129140163 z. -/
def route1214 : Chain :=
  ⟨⟨8955731026, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8955731026 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 7775491 (mod 8388608): B = 8957365714 (mod 9663676416), clock 30, endpoint 359104223 + 387420489 z. -/
def route1215 : Chain :=
  ⟨⟨8957365714, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8957365714 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 7775647 (mod 8388608): B = 8957545426 (mod 9663676416), clock 30, endpoint 1077334283 + 1162261467 z. -/
def route1216 : Chain :=
  ⟨⟨8957545426, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8957545426 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 7776091 (mod 8388608): B = 8958056914 (mod 9663676416), clock 30, endpoint 359131934 + 387420489 z. -/
def route1217 : Chain :=
  ⟨⟨8958056914, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8958056914 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 7776179 (mod 8388608): B = 8958158290 (mod 9663676416), clock 30, endpoint 1077407993 + 1162261467 z. -/
def route1218 : Chain :=
  ⟨⟨8958158290, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8958158290 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 7776202 (mod 8388608): B = 8958184786 (mod 9663676416), clock 30, endpoint 1077411179 + 1162261467 z. -/
def route1219 : Chain :=
  ⟨⟨8958184786, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8958184786 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 7776696 (mod 8388608): B = 8958753874 (mod 9663676416), clock 30, endpoint 1077479624 + 1162261467 z. -/
def route1220 : Chain :=
  ⟨⟨8958753874, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8958753874 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 7776914 (mod 8388608): B = 8959005010 (mod 9663676416), clock 30, endpoint 1077509828 + 1162261467 z. -/
def route1221 : Chain :=
  ⟨⟨8959005010, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8959005010 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 7777087 (mod 8388608): B = 8959204306 (mod 9663676416), clock 30, endpoint 359177933 + 387420489 z. -/
def route1222 : Chain :=
  ⟨⟨8959204306, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8959204306 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 7777150 (mod 8388608): B = 8959276882 (mod 9663676416), clock 30, endpoint 119726948 + 129140163 z. -/
def route1223 : Chain :=
  ⟨⟨8959276882, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8959276882 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 7777319 (mod 8388608): B = 8959471570 (mod 9663676416), clock 30, endpoint 1077565943 + 1162261467 z. -/
def route1224 : Chain :=
  ⟨⟨8959471570, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8959471570 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 7777325 (mod 8388608): B = 8959478482 (mod 9663676416), clock 30, endpoint 39909881 + 43046721 z. -/
def route1225 : Chain :=
  ⟨⟨8959478482, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8959478482 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 7777642 (mod 8388608): B = 8959843666 (mod 9663676416), clock 30, endpoint 359203565 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨8959843666, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8959843666 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 7777718 (mod 8388608): B = 8959931218 (mod 9663676416), clock 30, endpoint 359207075 + 387420489 z. -/
def route1227 : Chain :=
  ⟨⟨8959931218, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8959931218 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 7777733 (mod 8388608): B = 8959948498 (mod 9663676416), clock 30, endpoint 359207768 + 387420489 z. -/
def route1228 : Chain :=
  ⟨⟨8959948498, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8959948498 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 7777902 (mod 8388608): B = 8960143186 (mod 9663676416), clock 30, endpoint 1077646718 + 1162261467 z. -/
def route1229 : Chain :=
  ⟨⟨8960143186, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8960143186 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 7778383 (mod 8388608): B = 8960697298 (mod 9663676416), clock 30, endpoint 1077713363 + 1162261467 z. -/
def route1230 : Chain :=
  ⟨⟨8960697298, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8960697298 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 7778473 (mod 8388608): B = 8960800978 (mod 9663676416), clock 30, endpoint 119747315 + 129140163 z. -/
def route1231 : Chain :=
  ⟨⟨8960800978, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8960800978 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 7778815 (mod 8388608): B = 8961194962 (mod 9663676416), clock 30, endpoint 119752580 + 129140163 z. -/
def route1232 : Chain :=
  ⟨⟨8961194962, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8961194962 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 7780183 (mod 8388608): B = 8962770898 (mod 9663676416), clock 30, endpoint 119773640 + 129140163 z. -/
def route1233 : Chain :=
  ⟨⟨8962770898, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8962770898 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 7780319 (mod 8388608): B = 8962927570 (mod 9663676416), clock 30, endpoint 1077981599 + 1162261467 z. -/
def route1234 : Chain :=
  ⟨⟨8962927570, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8962927570 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 7780871 (mod 8388608): B = 8963563474 (mod 9663676416), clock 30, endpoint 3234174239 + 3486784401 z. -/
def route1235 : Chain :=
  ⟨⟨8963563474, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8963563474 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 7780979 (mod 8388608): B = 8963687890 (mod 9663676416), clock 30, endpoint 3234219131 + 3486784401 z. -/
def route1236 : Chain :=
  ⟨⟨8963687890, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8963687890 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 7781133 (mod 8388608): B = 8963865298 (mod 9663676416), clock 30, endpoint 119788265 + 129140163 z. -/
def route1237 : Chain :=
  ⟨⟨8963865298, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8963865298 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 7781765 (mod 8388608): B = 8964593362 (mod 9663676416), clock 30, endpoint 1078181948 + 1162261467 z. -/
def route1238 : Chain :=
  ⟨⟨8964593362, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8964593362 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 7781829 (mod 8388608): B = 8964667090 (mod 9663676416), clock 30, endpoint 359396939 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨8964667090, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8964667090 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 7782045 (mod 8388608): B = 8964915922 (mod 9663676416), clock 30, endpoint 119802305 + 129140163 z. -/
def route1240 : Chain :=
  ⟨⟨8964915922, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8964915922 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 7782309 (mod 8388608): B = 8965220050 (mod 9663676416), clock 30, endpoint 3234771956 + 3486784401 z. -/
def route1241 : Chain :=
  ⟨⟨8965220050, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8965220050 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 7782575 (mod 8388608): B = 8965526482 (mod 9663676416), clock 30, endpoint 3234882521 + 3486784401 z. -/
def route1242 : Chain :=
  ⟨⟨8965526482, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8965526482 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 7783375 (mod 8388608): B = 8966448082 (mod 9663676416), clock 30, endpoint 119822780 + 129140163 z. -/
def route1243 : Chain :=
  ⟨⟨8966448082, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8966448082 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 7783506 (mod 8388608): B = 8966598994 (mod 9663676416), clock 30, endpoint 1078423166 + 1162261467 z. -/
def route1244 : Chain :=
  ⟨⟨8966598994, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8966598994 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 7783527 (mod 8388608): B = 8966623186 (mod 9663676416), clock 30, endpoint 119825120 + 129140163 z. -/
def route1245 : Chain :=
  ⟨⟨8966623186, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8966623186 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 7783578 (mod 8388608): B = 8966681938 (mod 9663676416), clock 30, endpoint 359477714 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨8966681938, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8966681938 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 7783639 (mod 8388608): B = 8966752210 (mod 9663676416), clock 30, endpoint 3235324781 + 3486784401 z. -/
def route1247 : Chain :=
  ⟨⟨8966752210, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8966752210 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 7783734 (mod 8388608): B = 8966861650 (mod 9663676416), clock 30, endpoint 1078454756 + 1162261467 z. -/
def route1248 : Chain :=
  ⟨⟨8966861650, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8966861650 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 7784034 (mod 8388608): B = 8967207250 (mod 9663676416), clock 30, endpoint 359498774 + 387420489 z. -/
def route1249 : Chain :=
  ⟨⟨8967207250, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8967207250 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 7784178 (mod 8388608): B = 8967373138 (mod 9663676416), clock 30, endpoint 359505425 + 387420489 z. -/
def route1250 : Chain :=
  ⟨⟨8967373138, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8967373138 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 7784315 (mod 8388608): B = 8967530962 (mod 9663676416), clock 30, endpoint 119837252 + 129140163 z. -/
def route1251 : Chain :=
  ⟨⟨8967530962, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8967530962 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 7784490 (mod 8388608): B = 8967732562 (mod 9663676416), clock 30, endpoint 359519834 + 387420489 z. -/
def route1252 : Chain :=
  ⟨⟨8967732562, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8967732562 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 7784756 (mod 8388608): B = 8968038994 (mod 9663676416), clock 30, endpoint 359532119 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨8968038994, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8968038994 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 7784968 (mod 8388608): B = 8968283218 (mod 9663676416), clock 30, endpoint 1078625729 + 1162261467 z. -/
def route1254 : Chain :=
  ⟨⟨8968283218, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8968283218 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 7785007 (mod 8388608): B = 8968328146 (mod 9663676416), clock 30, endpoint 3235893401 + 3486784401 z. -/
def route1255 : Chain :=
  ⟨⟨8968328146, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8968328146 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 7785363 (mod 8388608): B = 8968738258 (mod 9663676416), clock 30, endpoint 359560154 + 387420489 z. -/
def route1256 : Chain :=
  ⟨⟨8968738258, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8968738258 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 7785630 (mod 8388608): B = 8969045842 (mod 9663676416), clock 30, endpoint 359572484 + 387420489 z. -/
def route1257 : Chain :=
  ⟨⟨8969045842, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8969045842 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 7785664 (mod 8388608): B = 8969085010 (mod 9663676416), clock 30, endpoint 1078722161 + 1162261467 z. -/
def route1258 : Chain :=
  ⟨⟨8969085010, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8969085010 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 7786111 (mod 8388608): B = 8969599954 (mod 9663676416), clock 30, endpoint 119864900 + 129140163 z. -/
def route1259 : Chain :=
  ⟨⟨8969599954, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8969599954 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 7786440 (mod 8388608): B = 8969978962 (mod 9663676416), clock 30, endpoint 1078829678 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨8969978962, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8969978962 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 7787166 (mod 8388608): B = 8970815314 (mod 9663676416), clock 30, endpoint 29131117202 + 31381059609 z. -/
def route1261 : Chain :=
  ⟨⟨8970815314, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8970815314 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 7787608 (mod 8388608): B = 8971324498 (mod 9663676416), clock 30, endpoint 1078991507 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨8971324498, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8971324498 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 7787858 (mod 8388608): B = 8971612498 (mod 9663676416), clock 30, endpoint 1079026145 + 1162261467 z. -/
def route1263 : Chain :=
  ⟨⟨8971612498, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8971612498 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 7788165 (mod 8388608): B = 8971966162 (mod 9663676416), clock 30, endpoint 1079068682 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨8971966162, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8971966162 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 7789047 (mod 8388608): B = 8972982226 (mod 9663676416), clock 30, endpoint 9712717958 + 10460353203 z. -/
def route1265 : Chain :=
  ⟨⟨8972982226, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8972982226 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 7789286 (mod 8388608): B = 8973257554 (mod 9663676416), clock 30, endpoint 359741333 + 387420489 z. -/
def route1266 : Chain :=
  ⟨⟨8973257554, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8973257554 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 7789398 (mod 8388608): B = 8973386578 (mod 9663676416), clock 30, endpoint 3237718547 + 3486784401 z. -/
def route1267 : Chain :=
  ⟨⟨8973386578, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8973386578 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 7789688 (mod 8388608): B = 8973720658 (mod 9663676416), clock 30, endpoint 359759900 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨8973720658, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8973720658 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 7789904 (mod 8388608): B = 8973969490 (mod 9663676416), clock 30, endpoint 119923292 + 129140163 z. -/
def route1269 : Chain :=
  ⟨⟨8973969490, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8973969490 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 7790213 (mod 8388608): B = 8974325458 (mod 9663676416), clock 30, endpoint 359784146 + 387420489 z. -/
def route1270 : Chain :=
  ⟨⟨8974325458, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8974325458 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 7790251 (mod 8388608): B = 8974369234 (mod 9663676416), clock 30, endpoint 359785901 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨8974369234, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8974369234 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 7790362 (mod 8388608): B = 8974497106 (mod 9663676416), clock 30, endpoint 1079373080 + 1162261467 z. -/
def route1272 : Chain :=
  ⟨⟨8974497106, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8974497106 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 7790871 (mod 8388608): B = 8975083474 (mod 9663676416), clock 30, endpoint 9714992438 + 10460353203 z. -/
def route1273 : Chain :=
  ⟨⟨8975083474, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8975083474 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 7791665 (mod 8388608): B = 8975998162 (mod 9663676416), clock 30, endpoint 359851205 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨8975998162, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8975998162 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 7792070 (mod 8388608): B = 8976464722 (mod 9663676416), clock 30, endpoint 119956637 + 129140163 z. -/
def route1275 : Chain :=
  ⟨⟨8976464722, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8976464722 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 7792083 (mod 8388608): B = 8976479698 (mod 9663676416), clock 30, endpoint 359870510 + 387420489 z. -/
def route1276 : Chain :=
  ⟨⟨8976479698, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8976479698 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 7792341 (mod 8388608): B = 8976776914 (mod 9663676416), clock 30, endpoint 359882426 + 387420489 z. -/
def route1277 : Chain :=
  ⟨⟨8976776914, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8976776914 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 7792463 (mod 8388608): B = 8976917458 (mod 9663676416), clock 30, endpoint 359888060 + 387420489 z. -/
def route1278 : Chain :=
  ⟨⟨8976917458, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8976917458 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 7792756 (mod 8388608): B = 8977254994 (mod 9663676416), clock 30, endpoint 1079704775 + 1162261467 z. -/
def route1279 : Chain :=
  ⟨⟨8977254994, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8977254994 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 7792767 (mod 8388608): B = 8977267666 (mod 9663676416), clock 30, endpoint 359902100 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨8977267666, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8977267666 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 7793071 (mod 8388608): B = 8977617874 (mod 9663676416), clock 30, endpoint 359916140 + 387420489 z. -/
def route1281 : Chain :=
  ⟨⟨8977617874, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8977617874 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 7793094 (mod 8388608): B = 8977644370 (mod 9663676416), clock 30, endpoint 3239254820 + 3486784401 z. -/
def route1282 : Chain :=
  ⟨⟨8977644370, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8977644370 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 7793109 (mod 8388608): B = 8977661650 (mod 9663676416), clock 30, endpoint 359917895 + 387420489 z. -/
def route1283 : Chain :=
  ⟨⟨8977661650, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8977661650 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 7793392 (mod 8388608): B = 8977987666 (mod 9663676416), clock 30, endpoint 39992330 + 43046721 z. -/
def route1284 : Chain :=
  ⟨⟨8977987666, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8977987666 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 7793417 (mod 8388608): B = 8978016466 (mod 9663676416), clock 30, endpoint 1079796359 + 1162261467 z. -/
def route1285 : Chain :=
  ⟨⟨8978016466, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8978016466 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 7793816 (mod 8388608): B = 8978476114 (mod 9663676416), clock 30, endpoint 359950547 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨8978476114, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8978476114 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 7793861 (mod 8388608): B = 8978527954 (mod 9663676416), clock 30, endpoint 359952626 + 387420489 z. -/
def route1287 : Chain :=
  ⟨⟨8978527954, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8978527954 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 7793962 (mod 8388608): B = 8978644306 (mod 9663676416), clock 30, endpoint 1079871869 + 1162261467 z. -/
def route1288 : Chain :=
  ⟨⟨8978644306, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8978644306 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 7794418 (mod 8388608): B = 8979169618 (mod 9663676416), clock 30, endpoint 1079935049 + 1162261467 z. -/
def route1289 : Chain :=
  ⟨⟨8979169618, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8979169618 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 7796287 (mod 8388608): B = 8981322706 (mod 9663676416), clock 30, endpoint 1080194003 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨8981322706, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8981322706 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 7796293 (mod 8388608): B = 8981329618 (mod 9663676416), clock 30, endpoint 3240584516 + 3486784401 z. -/
def route1291 : Chain :=
  ⟨⟨8981329618, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8981329618 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 7796703 (mod 8388608): B = 8981801938 (mod 9663676416), clock 30, endpoint 3240754922 + 3486784401 z. -/
def route1292 : Chain :=
  ⟨⟨8981801938, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8981801938 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 7797091 (mod 8388608): B = 8982248914 (mod 9663676416), clock 30, endpoint 360101801 + 387420489 z. -/
def route1293 : Chain :=
  ⟨⟨8982248914, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8982248914 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 7797254 (mod 8388608): B = 8982436690 (mod 9663676416), clock 30, endpoint 40012148 + 43046721 z. -/
def route1294 : Chain :=
  ⟨⟨8982436690, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8982436690 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 7797594 (mod 8388608): B = 8982828370 (mod 9663676416), clock 30, endpoint 3241125272 + 3486784401 z. -/
def route1295 : Chain :=
  ⟨⟨8982828370, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8982828370 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 7797775 (mod 8388608): B = 8983036882 (mod 9663676416), clock 30, endpoint 360133391 + 387420489 z. -/
def route1296 : Chain :=
  ⟨⟨8983036882, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983036882 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 7797844 (mod 8388608): B = 8983116370 (mod 9663676416), clock 30, endpoint 360136577 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨8983116370, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983116370 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 7797970 (mod 8388608): B = 8983261522 (mod 9663676416), clock 30, endpoint 1080427187 + 1162261467 z. -/
def route1298 : Chain :=
  ⟨⟨8983261522, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983261522 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 7798117 (mod 8388608): B = 8983430866 (mod 9663676416), clock 30, endpoint 360149186 + 387420489 z. -/
def route1299 : Chain :=
  ⟨⟨8983430866, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983430866 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 7798274 (mod 8388608): B = 8983611730 (mod 9663676416), clock 30, endpoint 9724223765 + 10460353203 z. -/
def route1300 : Chain :=
  ⟨⟨8983611730, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983611730 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 7798354 (mod 8388608): B = 8983703890 (mod 9663676416), clock 30, endpoint 3241441172 + 3486784401 z. -/
def route1301 : Chain :=
  ⟨⟨8983703890, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983703890 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 7798385 (mod 8388608): B = 8983739602 (mod 9663676416), clock 30, endpoint 3241454057 + 3486784401 z. -/
def route1302 : Chain :=
  ⟨⟨8983739602, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983739602 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 7798407 (mod 8388608): B = 8983764946 (mod 9663676416), clock 30, endpoint 3241463204 + 3486784401 z. -/
def route1303 : Chain :=
  ⟨⟨8983764946, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983764946 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 7798573 (mod 8388608): B = 8983956178 (mod 9663676416), clock 30, endpoint 360170246 + 387420489 z. -/
def route1304 : Chain :=
  ⟨⟨8983956178, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983956178 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 7798675 (mod 8388608): B = 8984073682 (mod 9663676416), clock 30, endpoint 120058319 + 129140163 z. -/
def route1305 : Chain :=
  ⟨⟨8984073682, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8984073682 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 7799131 (mod 8388608): B = 8984598994 (mod 9663676416), clock 30, endpoint 120065339 + 129140163 z. -/
def route1306 : Chain :=
  ⟨⟨8984598994, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8984598994 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 7799250 (mod 8388608): B = 8984736082 (mod 9663676416), clock 30, endpoint 360201512 + 387420489 z. -/
def route1307 : Chain :=
  ⟨⟨8984736082, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8984736082 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 7799338 (mod 8388608): B = 8984837458 (mod 9663676416), clock 30, endpoint 1080616727 + 1162261467 z. -/
def route1308 : Chain :=
  ⟨⟨8984837458, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8984837458 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 7799908 (mod 8388608): B = 8985494098 (mod 9663676416), clock 30, endpoint 1080695702 + 1162261467 z. -/
def route1309 : Chain :=
  ⟨⟨8985494098, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8985494098 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 7800246 (mod 8388608): B = 8985883474 (mod 9663676416), clock 30, endpoint 360247511 + 387420489 z. -/
def route1310 : Chain :=
  ⟨⟨8985883474, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8985883474 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 7800339 (mod 8388608): B = 8985990610 (mod 9663676416), clock 30, endpoint 40027979 + 43046721 z. -/
def route1311 : Chain :=
  ⟨⟨8985990610, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8985990610 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 7800477 (mod 8388608): B = 8986149586 (mod 9663676416), clock 30, endpoint 1080774539 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨8986149586, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8986149586 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 7800881 (mod 8388608): B = 8986614994 (mod 9663676416), clock 30, endpoint 1080830513 + 1162261467 z. -/
def route1313 : Chain :=
  ⟨⟨8986614994, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8986614994 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 7801018 (mod 8388608): B = 8986772818 (mod 9663676416), clock 30, endpoint 1080849494 + 1162261467 z. -/
def route1314 : Chain :=
  ⟨⟨8986772818, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8986772818 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 7801299 (mod 8388608): B = 8987096530 (mod 9663676416), clock 30, endpoint 1080888428 + 1162261467 z. -/
def route1315 : Chain :=
  ⟨⟨8987096530, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8987096530 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 7802163 (mod 8388608): B = 8988091858 (mod 9663676416), clock 30, endpoint 1081008137 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨8988091858, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8988091858 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 7802287 (mod 8388608): B = 8988234706 (mod 9663676416), clock 30, endpoint 1081025318 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨8988234706, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8988234706 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 7802994 (mod 8388608): B = 8989049170 (mod 9663676416), clock 30, endpoint 1081123274 + 1162261467 z. -/
def route1318 : Chain :=
  ⟨⟨8989049170, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8989049170 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 7803288 (mod 8388608): B = 8989387858 (mod 9663676416), clock 30, endpoint 1081164008 + 1162261467 z. -/
def route1319 : Chain :=
  ⟨⟨8989387858, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8989387858 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 7803810 (mod 8388608): B = 8989989202 (mod 9663676416), clock 30, endpoint 360412112 + 387420489 z. -/
def route1320 : Chain :=
  ⟨⟨8989989202, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8989989202 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 7804558 (mod 8388608): B = 8990850898 (mod 9663676416), clock 30, endpoint 120148886 + 129140163 z. -/
def route1321 : Chain :=
  ⟨⟨8990850898, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8990850898 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 7804943 (mod 8388608): B = 8991294418 (mod 9663676416), clock 30, endpoint 3244179944 + 3486784401 z. -/
def route1322 : Chain :=
  ⟨⟨8991294418, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8991294418 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 7805288 (mod 8388608): B = 8991691858 (mod 9663676416), clock 30, endpoint 3244323338 + 3486784401 z. -/
def route1323 : Chain :=
  ⟨⟨8991691858, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8991691858 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 7805346 (mod 8388608): B = 8991758674 (mod 9663676416), clock 30, endpoint 360483050 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨8991758674, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8991758674 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 7805931 (mod 8388608): B = 8992432594 (mod 9663676416), clock 30, endpoint 360510068 + 387420489 z. -/
def route1325 : Chain :=
  ⟨⟨8992432594, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8992432594 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 7806047 (mod 8388608): B = 8992566226 (mod 9663676416), clock 30, endpoint 1081546274 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨8992566226, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8992566226 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 7806631 (mod 8388608): B = 8993238994 (mod 9663676416), clock 30, endpoint 3244881566 + 3486784401 z. -/
def route1327 : Chain :=
  ⟨⟨8993238994, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8993238994 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 7806703 (mod 8388608): B = 8993321938 (mod 9663676416), clock 30, endpoint 9734734487 + 10460353203 z. -/
def route1328 : Chain :=
  ⟨⟨8993321938, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8993321938 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 7807006 (mod 8388608): B = 8993670994 (mod 9663676416), clock 30, endpoint 3245037437 + 3486784401 z. -/
def route1329 : Chain :=
  ⟨⟨8993670994, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8993670994 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 7807109 (mod 8388608): B = 8993789650 (mod 9663676416), clock 30, endpoint 360564473 + 387420489 z. -/
def route1330 : Chain :=
  ⟨⟨8993789650, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8993789650 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 7807294 (mod 8388608): B = 8994002770 (mod 9663676416), clock 30, endpoint 120191006 + 129140163 z. -/
def route1331 : Chain :=
  ⟨⟨8994002770, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8994002770 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 7807415 (mod 8388608): B = 8994142162 (mod 9663676416), clock 30, endpoint 1081735814 + 1162261467 z. -/
def route1332 : Chain :=
  ⟨⟨8994142162, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8994142162 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 7807839 (mod 8388608): B = 8994630610 (mod 9663676416), clock 30, endpoint 360598187 + 387420489 z. -/
def route1333 : Chain :=
  ⟨⟨8994630610, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8994630610 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 7807915 (mod 8388608): B = 8994718162 (mod 9663676416), clock 30, endpoint 360601697 + 387420489 z. -/
def route1334 : Chain :=
  ⟨⟨8994718162, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8994718162 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 7808173 (mod 8388608): B = 8995015378 (mod 9663676416), clock 30, endpoint 360613613 + 387420489 z. -/
def route1335 : Chain :=
  ⟨⟨8995015378, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8995015378 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 7808242 (mod 8388608): B = 8995094866 (mod 9663676416), clock 30, endpoint 3245551193 + 3486784401 z. -/
def route1336 : Chain :=
  ⟨⟨8995094866, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8995094866 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 7808419 (mod 8388608): B = 8995298770 (mod 9663676416), clock 30, endpoint 40069442 + 43046721 z. -/
def route1337 : Chain :=
  ⟨⟨8995298770, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8995298770 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 7808447 (mod 8388608): B = 8995331026 (mod 9663676416), clock 30, endpoint 360626267 + 387420489 z. -/
def route1338 : Chain :=
  ⟨⟨8995331026, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8995331026 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 7808761 (mod 8388608): B = 8995692754 (mod 9663676416), clock 30, endpoint 40071197 + 43046721 z. -/
def route1339 : Chain :=
  ⟨⟨8995692754, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8995692754 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 7808889 (mod 8388608): B = 8995840210 (mod 9663676416), clock 30, endpoint 360646688 + 387420489 z. -/
def route1340 : Chain :=
  ⟨⟨8995840210, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8995840210 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 7808983 (mod 8388608): B = 8995948498 (mod 9663676416), clock 30, endpoint 1081953065 + 1162261467 z. -/
def route1341 : Chain :=
  ⟨⟨8995948498, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8995948498 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 7809656 (mod 8388608): B = 8996723794 (mod 9663676416), clock 30, endpoint 3246138929 + 3486784401 z. -/
def route1342 : Chain :=
  ⟨⟨8996723794, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8996723794 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 7810098 (mod 8388608): B = 8997232978 (mod 9663676416), clock 30, endpoint 1082107550 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨8997232978, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8997232978 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 7810104 (mod 8388608): B = 8997239890 (mod 9663676416), clock 30, endpoint 360702794 + 387420489 z. -/
def route1344 : Chain :=
  ⟨⟨8997239890, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8997239890 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 7810351 (mod 8388608): B = 8997524434 (mod 9663676416), clock 30, endpoint 1082142605 + 1162261467 z. -/
def route1345 : Chain :=
  ⟨⟨8997524434, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8997524434 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 7810370 (mod 8388608): B = 8997546322 (mod 9663676416), clock 30, endpoint 360715079 + 387420489 z. -/
def route1346 : Chain :=
  ⟨⟨8997546322, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8997546322 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 7810452 (mod 8388608): B = 8997640786 (mod 9663676416), clock 30, endpoint 1082156597 + 1162261467 z. -/
def route1347 : Chain :=
  ⟨⟨8997640786, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8997640786 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 7810906 (mod 8388608): B = 8998163794 (mod 9663676416), clock 30, endpoint 3246658499 + 3486784401 z. -/
def route1348 : Chain :=
  ⟨⟨8998163794, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8998163794 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 7811021 (mod 8388608): B = 8998296274 (mod 9663676416), clock 30, endpoint 360745145 + 387420489 z. -/
def route1349 : Chain :=
  ⟨⟨8998296274, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8998296274 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 7811476 (mod 8388608): B = 8998820434 (mod 9663676416), clock 30, endpoint 3246895424 + 3486784401 z. -/
def route1350 : Chain :=
  ⟨⟨8998820434, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8998820434 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 7811689 (mod 8388608): B = 8999065810 (mod 9663676416), clock 30, endpoint 1082327987 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨8999065810, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8999065810 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 7811719 (mod 8388608): B = 8999100370 (mod 9663676416), clock 30, endpoint 1082332145 + 1162261467 z. -/
def route1352 : Chain :=
  ⟨⟨8999100370, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8999100370 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 7812211 (mod 8388608): B = 8999667154 (mod 9663676416), clock 30, endpoint 1082400311 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨8999667154, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8999667154 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 7813549 (mod 8388608): B = 9001208530 (mod 9663676416), clock 30, endpoint 40095767 + 43046721 z. -/
def route1354 : Chain :=
  ⟨⟨9001208530, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9001208530 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 7814034 (mod 8388608): B = 9001767250 (mod 9663676416), clock 30, endpoint 3247958675 + 3486784401 z. -/
def route1355 : Chain :=
  ⟨⟨9001767250, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9001767250 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 7814186 (mod 8388608): B = 9001942354 (mod 9663676416), clock 30, endpoint 3248021855 + 3486784401 z. -/
def route1356 : Chain :=
  ⟨⟨9001942354, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9001942354 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 7814862 (mod 8388608): B = 9002721106 (mod 9663676416), clock 30, endpoint 360922538 + 387420489 z. -/
def route1357 : Chain :=
  ⟨⟨9002721106, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9002721106 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 7814982 (mod 8388608): B = 9002859346 (mod 9663676416), clock 30, endpoint 360928082 + 387420489 z. -/
def route1358 : Chain :=
  ⟨⟨9002859346, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9002859346 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 7815109 (mod 8388608): B = 9003005650 (mod 9663676416), clock 30, endpoint 1082801837 + 1162261467 z. -/
def route1359 : Chain :=
  ⟨⟨9003005650, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9003005650 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 7815170 (mod 8388608): B = 9003075922 (mod 9663676416), clock 30, endpoint 1082810288 + 1162261467 z. -/
def route1360 : Chain :=
  ⟨⟨9003075922, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9003075922 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 7815198 (mod 8388608): B = 9003108178 (mod 9663676416), clock 30, endpoint 1082814167 + 1162261467 z. -/
def route1361 : Chain :=
  ⟨⟨9003108178, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9003108178 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 7815272 (mod 8388608): B = 9003193426 (mod 9663676416), clock 30, endpoint 360941474 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨9003193426, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9003193426 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 7815334 (mod 8388608): B = 9003264850 (mod 9663676416), clock 30, endpoint 1082833010 + 1162261467 z. -/
def route1363 : Chain :=
  ⟨⟨9003264850, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9003264850 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 7815366 (mod 8388608): B = 9003301714 (mod 9663676416), clock 30, endpoint 40105091 + 43046721 z. -/
def route1364 : Chain :=
  ⟨⟨9003301714, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9003301714 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 7815381 (mod 8388608): B = 9003318994 (mod 9663676416), clock 30, endpoint 120315503 + 129140163 z. -/
def route1365 : Chain :=
  ⟨⟨9003318994, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9003318994 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 7815470 (mod 8388608): B = 9003421522 (mod 9663676416), clock 30, endpoint 360950618 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨9003421522, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9003421522 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 7815614 (mod 8388608): B = 9003587410 (mod 9663676416), clock 30, endpoint 360957269 + 387420489 z. -/
def route1367 : Chain :=
  ⟨⟨9003587410, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9003587410 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 7816040 (mod 8388608): B = 9004078162 (mod 9663676416), clock 30, endpoint 360976943 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨9004078162, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9004078162 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 7816082 (mod 8388608): B = 9004126546 (mod 9663676416), clock 30, endpoint 1082936648 + 1162261467 z. -/
def route1369 : Chain :=
  ⟨⟨9004126546, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9004126546 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 7816371 (mod 8388608): B = 9004459474 (mod 9663676416), clock 30, endpoint 1082976689 + 1162261467 z. -/
def route1370 : Chain :=
  ⟨⟨9004459474, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9004459474 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 7816447 (mod 8388608): B = 9004547026 (mod 9663676416), clock 30, endpoint 1082987219 + 1162261467 z. -/
def route1371 : Chain :=
  ⟨⟨9004547026, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9004547026 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 7816559 (mod 8388608): B = 9004676050 (mod 9663676416), clock 30, endpoint 120333638 + 129140163 z. -/
def route1372 : Chain :=
  ⟨⟨9004676050, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9004676050 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 7816952 (mod 8388608): B = 9005128786 (mod 9663676416), clock 30, endpoint 361019063 + 387420489 z. -/
def route1373 : Chain :=
  ⟨⟨9005128786, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9005128786 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 7817104 (mod 8388608): B = 9005303890 (mod 9663676416), clock 30, endpoint 361026083 + 387420489 z. -/
def route1374 : Chain :=
  ⟨⟨9005303890, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9005303890 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 7817332 (mod 8388608): B = 9005566546 (mod 9663676416), clock 30, endpoint 361036613 + 387420489 z. -/
def route1375 : Chain :=
  ⟨⟨9005566546, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9005566546 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 7817560 (mod 8388608): B = 9005829202 (mod 9663676416), clock 30, endpoint 361047143 + 387420489 z. -/
def route1376 : Chain :=
  ⟨⟨9005829202, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9005829202 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 7817784 (mod 8388608): B = 9006087250 (mod 9663676416), clock 30, endpoint 1083172463 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨9006087250, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9006087250 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 7817996 (mod 8388608): B = 9006331474 (mod 9663676416), clock 30, endpoint 120355760 + 129140163 z. -/
def route1378 : Chain :=
  ⟨⟨9006331474, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9006331474 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 7818552 (mod 8388608): B = 9006971986 (mod 9663676416), clock 30, endpoint 1083278873 + 1162261467 z. -/
def route1379 : Chain :=
  ⟨⟨9006971986, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9006971986 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 7818799 (mod 8388608): B = 9007256530 (mod 9663676416), clock 30, endpoint 361104365 + 387420489 z. -/
def route1380 : Chain :=
  ⟨⟨9007256530, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9007256530 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 7818894 (mod 8388608): B = 9007365970 (mod 9663676416), clock 30, endpoint 1083326258 + 1162261467 z. -/
def route1381 : Chain :=
  ⟨⟨9007365970, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9007365970 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 7819092 (mod 8388608): B = 9007594066 (mod 9663676416), clock 30, endpoint 1083353690 + 1162261467 z. -/
def route1382 : Chain :=
  ⟨⟨9007594066, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9007594066 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 7819751 (mod 8388608): B = 9008353234 (mod 9663676416), clock 30, endpoint 120382778 + 129140163 z. -/
def route1383 : Chain :=
  ⟨⟨9008353234, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9008353234 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 7819761 (mod 8388608): B = 9008364754 (mod 9663676416), clock 30, endpoint 9751017431 + 10460353203 z. -/
def route1384 : Chain :=
  ⟨⟨9008364754, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9008364754 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 7820200 (mod 8388608): B = 9008870482 (mod 9663676416), clock 30, endpoint 120389690 + 129140163 z. -/
def route1385 : Chain :=
  ⟨⟨9008870482, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9008870482 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 7820280 (mod 8388608): B = 9008962642 (mod 9663676416), clock 30, endpoint 3250554869 + 3486784401 z. -/
def route1386 : Chain :=
  ⟨⟨9008962642, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9008962642 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 7820542 (mod 8388608): B = 9009264466 (mod 9663676416), clock 30, endpoint 120394955 + 129140163 z. -/
def route1387 : Chain :=
  ⟨⟨9009264466, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9009264466 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 7820950 (mod 8388608): B = 9009734482 (mod 9663676416), clock 30, endpoint 361203707 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨9009734482, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9009734482 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 7821120 (mod 8388608): B = 9009930322 (mod 9663676416), clock 30, endpoint 3250904021 + 3486784401 z. -/
def route1389 : Chain :=
  ⟨⟨9009930322, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9009930322 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 7821167 (mod 8388608): B = 9009984466 (mod 9663676416), clock 30, endpoint 9752770676 + 10460353203 z. -/
def route1390 : Chain :=
  ⟨⟨9009984466, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9009984466 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 7821188 (mod 8388608): B = 9010008658 (mod 9663676416), clock 30, endpoint 120404900 + 129140163 z. -/
def route1391 : Chain :=
  ⟨⟨9010008658, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9010008658 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 7821401 (mod 8388608): B = 9010254034 (mod 9663676416), clock 30, endpoint 40136060 + 43046721 z. -/
def route1392 : Chain :=
  ⟨⟨9010254034, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9010254034 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 7821416 (mod 8388608): B = 9010271314 (mod 9663676416), clock 30, endpoint 120408410 + 129140163 z. -/
def route1393 : Chain :=
  ⟨⟨9010271314, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9010271314 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 7821535 (mod 8388608): B = 9010408402 (mod 9663676416), clock 30, endpoint 361230725 + 387420489 z. -/
def route1394 : Chain :=
  ⟨⟨9010408402, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9010408402 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 7821755 (mod 8388608): B = 9010661842 (mod 9663676416), clock 30, endpoint 361240886 + 387420489 z. -/
def route1395 : Chain :=
  ⟨⟨9010661842, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9010661842 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 7821758 (mod 8388608): B = 9010665298 (mod 9663676416), clock 30, endpoint 120413675 + 129140163 z. -/
def route1396 : Chain :=
  ⟨⟨9010665298, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9010665298 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 7822093 (mod 8388608): B = 9011051218 (mod 9663676416), clock 30, endpoint 1083769490 + 1162261467 z. -/
def route1397 : Chain :=
  ⟨⟨9011051218, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9011051218 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 7822136 (mod 8388608): B = 9011100754 (mod 9663676416), clock 30, endpoint 3251326331 + 3486784401 z. -/
def route1398 : Chain :=
  ⟨⟨9011100754, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9011100754 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 7822320 (mod 8388608): B = 9011312722 (mod 9663676416), clock 30, endpoint 40140776 + 43046721 z. -/
def route1399 : Chain :=
  ⟨⟨9011312722, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9011312722 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 7823125 (mod 8388608): B = 9012240082 (mod 9663676416), clock 30, endpoint 40144907 + 43046721 z. -/
def route1400 : Chain :=
  ⟨⟨9012240082, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9012240082 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 7823295 (mod 8388608): B = 9012435922 (mod 9663676416), clock 30, endpoint 1083936026 + 1162261467 z. -/
def route1401 : Chain :=
  ⟨⟨9012435922, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9012435922 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 7823321 (mod 8388608): B = 9012465874 (mod 9663676416), clock 30, endpoint 361313210 + 387420489 z. -/
def route1402 : Chain :=
  ⟨⟨9012465874, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9012465874 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 7823501 (mod 8388608): B = 9012673234 (mod 9663676416), clock 30, endpoint 361321523 + 387420489 z. -/
def route1403 : Chain :=
  ⟨⟨9012673234, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9012673234 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 7823506 (mod 8388608): B = 9012678994 (mod 9663676416), clock 30, endpoint 3251895779 + 3486784401 z. -/
def route1404 : Chain :=
  ⟨⟨9012678994, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9012678994 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 7823567 (mod 8388608): B = 9012749266 (mod 9663676416), clock 30, endpoint 40147175 + 43046721 z. -/
def route1405 : Chain :=
  ⟨⟨9012749266, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9012749266 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 7824002 (mod 8388608): B = 9013250386 (mod 9663676416), clock 30, endpoint 1084033982 + 1162261467 z. -/
def route1406 : Chain :=
  ⟨⟨9013250386, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9013250386 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 7824127 (mod 8388608): B = 9013394386 (mod 9663676416), clock 30, endpoint 361350434 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨9013394386, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9013394386 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 7824382 (mod 8388608): B = 9013688146 (mod 9663676416), clock 30, endpoint 1084086632 + 1162261467 z. -/
def route1408 : Chain :=
  ⟨⟨9013688146, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9013688146 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 7824727 (mod 8388608): B = 9014085586 (mod 9663676416), clock 30, endpoint 361378145 + 387420489 z. -/
def route1409 : Chain :=
  ⟨⟨9014085586, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9014085586 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 7824735 (mod 8388608): B = 9014094802 (mod 9663676416), clock 30, endpoint 361378514 + 387420489 z. -/
def route1410 : Chain :=
  ⟨⟨9014094802, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9014094802 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 7824760 (mod 8388608): B = 9014123602 (mod 9663676416), clock 30, endpoint 120459890 + 129140163 z. -/
def route1411 : Chain :=
  ⟨⟨9014123602, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9014123602 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 7825256 (mod 8388608): B = 9014694994 (mod 9663676416), clock 30, endpoint 1084207727 + 1162261467 z. -/
def route1412 : Chain :=
  ⟨⟨9014694994, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9014694994 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 7825746 (mod 8388608): B = 9015259474 (mod 9663676416), clock 30, endpoint 361425206 + 387420489 z. -/
def route1413 : Chain :=
  ⟨⟨9015259474, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9015259474 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 7825784 (mod 8388608): B = 9015303250 (mod 9663676416), clock 30, endpoint 3252842651 + 3486784401 z. -/
def route1414 : Chain :=
  ⟨⟨9015303250, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9015303250 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 7826168 (mod 8388608): B = 9015745618 (mod 9663676416), clock 30, endpoint 1084334087 + 1162261467 z. -/
def route1415 : Chain :=
  ⟨⟨9015745618, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9015745618 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 7826303 (mod 8388608): B = 9015901138 (mod 9663676416), clock 30, endpoint 40161215 + 43046721 z. -/
def route1416 : Chain :=
  ⟨⟨9015901138, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9015901138 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 7826323 (mod 8388608): B = 9015924178 (mod 9663676416), clock 30, endpoint 361451855 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨9015924178, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9015924178 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 7827011 (mod 8388608): B = 9016716754 (mod 9663676416), clock 30, endpoint 1084450886 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨9016716754, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9016716754 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 7827033 (mod 8388608): B = 9016742098 (mod 9663676416), clock 30, endpoint 120494882 + 129140163 z. -/
def route1419 : Chain :=
  ⟨⟨9016742098, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9016742098 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 7827351 (mod 8388608): B = 9017108434 (mod 9663676416), clock 30, endpoint 120499778 + 129140163 z. -/
def route1420 : Chain :=
  ⟨⟨9017108434, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9017108434 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 7828007 (mod 8388608): B = 9017864146 (mod 9663676416), clock 30, endpoint 1084588886 + 1162261467 z. -/
def route1421 : Chain :=
  ⟨⟨9017864146, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9017864146 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 7828819 (mod 8388608): B = 9018799570 (mod 9663676416), clock 30, endpoint 120522377 + 129140163 z. -/
def route1422 : Chain :=
  ⟨⟨9018799570, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9018799570 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 7829313 (mod 8388608): B = 9019368658 (mod 9663676416), clock 30, endpoint 120529982 + 129140163 z. -/
def route1423 : Chain :=
  ⟨⟨9019368658, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9019368658 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 7829381 (mod 8388608): B = 9019446994 (mod 9663676416), clock 30, endpoint 40177010 + 43046721 z. -/
def route1424 : Chain :=
  ⟨⟨9019446994, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9019446994 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 7829769 (mod 8388608): B = 9019893970 (mod 9663676416), clock 30, endpoint 120537002 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨9019893970, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9019893970 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 7830132 (mod 8388608): B = 9020312146 (mod 9663676416), clock 30, endpoint 3254649923 + 3486784401 z. -/
def route1426 : Chain :=
  ⟨⟨9020312146, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9020312146 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 7830232 (mod 8388608): B = 9020427346 (mod 9663676416), clock 30, endpoint 1084897163 + 1162261467 z. -/
def route1427 : Chain :=
  ⟨⟨9020427346, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9020427346 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 7830275 (mod 8388608): B = 9020476882 (mod 9663676416), clock 30, endpoint 1084903121 + 1162261467 z. -/
def route1428 : Chain :=
  ⟨⟨9020476882, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9020476882 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 7830546 (mod 8388608): B = 9020789074 (mod 9663676416), clock 30, endpoint 1084940669 + 1162261467 z. -/
def route1429 : Chain :=
  ⟨⟨9020789074, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9020789074 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 7830871 (mod 8388608): B = 9021163474 (mod 9663676416), clock 30, endpoint 120553967 + 129140163 z. -/
def route1430 : Chain :=
  ⟨⟨9021163474, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9021163474 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 7831458 (mod 8388608): B = 9021839698 (mod 9663676416), clock 30, endpoint 1085067029 + 1162261467 z. -/
def route1431 : Chain :=
  ⟨⟨9021839698, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9021839698 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 7831758 (mod 8388608): B = 9022185298 (mod 9663676416), clock 30, endpoint 361702865 + 387420489 z. -/
def route1432 : Chain :=
  ⟨⟨9022185298, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9022185298 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 7831800 (mod 8388608): B = 9022233682 (mod 9663676416), clock 30, endpoint 1085114414 + 1162261467 z. -/
def route1433 : Chain :=
  ⟨⟨9022233682, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9022233682 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 7831872 (mod 8388608): B = 9022316626 (mod 9663676416), clock 30, endpoint 361708130 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨9022316626, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9022316626 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 7832111 (mod 8388608): B = 9022591954 (mod 9663676416), clock 30, endpoint 1085157506 + 1162261467 z. -/
def route1435 : Chain :=
  ⟨⟨9022591954, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9022591954 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 7832163 (mod 8388608): B = 9022651858 (mod 9663676416), clock 30, endpoint 120573857 + 129140163 z. -/
def route1436 : Chain :=
  ⟨⟨9022651858, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9022651858 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 7832175 (mod 8388608): B = 9022665682 (mod 9663676416), clock 30, endpoint 361722125 + 387420489 z. -/
def route1437 : Chain :=
  ⟨⟨9022665682, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9022665682 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 7832358 (mod 8388608): B = 9022876498 (mod 9663676416), clock 30, endpoint 361730576 + 387420489 z. -/
def route1438 : Chain :=
  ⟨⟨9022876498, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9022876498 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 7832370 (mod 8388608): B = 9022890322 (mod 9663676416), clock 30, endpoint 1085193389 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨9022890322, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9022890322 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 7832583 (mod 8388608): B = 9023135698 (mod 9663676416), clock 30, endpoint 1085222900 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨9023135698, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9023135698 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 7832702 (mod 8388608): B = 9023272786 (mod 9663676416), clock 30, endpoint 120582155 + 129140163 z. -/
def route1441 : Chain :=
  ⟨⟨9023272786, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9023272786 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 7832735 (mod 8388608): B = 9023310802 (mod 9663676416), clock 30, endpoint 1085243960 + 1162261467 z. -/
def route1442 : Chain :=
  ⟨⟨9023310802, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9023310802 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 7834038 (mod 8388608): B = 9024811858 (mod 9663676416), clock 30, endpoint 361808165 + 387420489 z. -/
def route1443 : Chain :=
  ⟨⟨9024811858, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9024811858 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 7834094 (mod 8388608): B = 9024876370 (mod 9663676416), clock 30, endpoint 120603584 + 129140163 z. -/
def route1444 : Chain :=
  ⟨⟨9024876370, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9024876370 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 7834216 (mod 8388608): B = 9025016914 (mod 9663676416), clock 30, endpoint 3256347467 + 3486784401 z. -/
def route1445 : Chain :=
  ⟨⟨9025016914, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9025016914 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 7834512 (mod 8388608): B = 9025357906 (mod 9663676416), clock 30, endpoint 120610019 + 129140163 z. -/
def route1446 : Chain :=
  ⟨⟨9025357906, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9025357906 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 7835370 (mod 8388608): B = 9026346322 (mod 9663676416), clock 30, endpoint 1085609045 + 1162261467 z. -/
def route1447 : Chain :=
  ⟨⟨9026346322, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9026346322 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 7835766 (mod 8388608): B = 9026802514 (mod 9663676416), clock 30, endpoint 120629324 + 129140163 z. -/
def route1448 : Chain :=
  ⟨⟨9026802514, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9026802514 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 7835999 (mod 8388608): B = 9027070930 (mod 9663676416), clock 30, endpoint 361898732 + 387420489 z. -/
def route1449 : Chain :=
  ⟨⟨9027070930, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9027070930 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 7836657 (mod 8388608): B = 9027828946 (mod 9663676416), clock 30, endpoint 9772086260 + 10460353203 z. -/
def route1450 : Chain :=
  ⟨⟨9027828946, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9027828946 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 7836830 (mod 8388608): B = 9028028242 (mod 9663676416), clock 30, endpoint 120645704 + 129140163 z. -/
def route1451 : Chain :=
  ⟨⟨9028028242, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9028028242 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 7836904 (mod 8388608): B = 9028113490 (mod 9663676416), clock 30, endpoint 3257464754 + 3486784401 z. -/
def route1452 : Chain :=
  ⟨⟨9028113490, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9028113490 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 7837398 (mod 8388608): B = 9028682578 (mod 9663676416), clock 30, endpoint 3257670089 + 3486784401 z. -/
def route1453 : Chain :=
  ⟨⟨9028682578, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9028682578 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 7837499 (mod 8388608): B = 9028798930 (mod 9663676416), clock 30, endpoint 40218668 + 43046721 z. -/
def route1454 : Chain :=
  ⟨⟨9028798930, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9028798930 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 7838084 (mod 8388608): B = 9029472850 (mod 9663676416), clock 30, endpoint 120665009 + 129140163 z. -/
def route1455 : Chain :=
  ⟨⟨9029472850, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9029472850 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 7838150 (mod 8388608): B = 9029548882 (mod 9663676416), clock 30, endpoint 361998074 + 387420489 z. -/
def route1456 : Chain :=
  ⟨⟨9029548882, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9029548882 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 7838552 (mod 8388608): B = 9030011986 (mod 9663676416), clock 30, endpoint 362016641 + 387420489 z. -/
def route1457 : Chain :=
  ⟨⟨9030011986, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9030011986 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 7838958 (mod 8388608): B = 9030479698 (mod 9663676416), clock 30, endpoint 120678464 + 129140163 z. -/
def route1458 : Chain :=
  ⟨⟨9030479698, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9030479698 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 7838978 (mod 8388608): B = 9030502738 (mod 9663676416), clock 30, endpoint 3258326825 + 3486784401 z. -/
def route1459 : Chain :=
  ⟨⟨9030502738, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9030502738 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 7839155 (mod 8388608): B = 9030706642 (mod 9663676416), clock 30, endpoint 1086133466 + 1162261467 z. -/
def route1460 : Chain :=
  ⟨⟨9030706642, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9030706642 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 7839763 (mod 8388608): B = 9031407058 (mod 9663676416), clock 30, endpoint 1086217706 + 1162261467 z. -/
def route1461 : Chain :=
  ⟨⟨9031407058, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9031407058 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 7839845 (mod 8388608): B = 9031501522 (mod 9663676416), clock 30, endpoint 362076356 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨9031501522, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9031501522 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 7840103 (mod 8388608): B = 9031798738 (mod 9663676416), clock 30, endpoint 362088272 + 387420489 z. -/
def route1463 : Chain :=
  ⟨⟨9031798738, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9031798738 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 7840115 (mod 8388608): B = 9031812562 (mod 9663676416), clock 30, endpoint 1086266477 + 1162261467 z. -/
def route1464 : Chain :=
  ⟨⟨9031812562, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9031812562 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 7840214 (mod 8388608): B = 9031926610 (mod 9663676416), clock 30, endpoint 1086280193 + 1162261467 z. -/
def route1465 : Chain :=
  ⟨⟨9031926610, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9031926610 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 7840495 (mod 8388608): B = 9032250322 (mod 9663676416), clock 30, endpoint 1086319127 + 1162261467 z. -/
def route1466 : Chain :=
  ⟨⟨9032250322, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9032250322 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 7840622 (mod 8388608): B = 9032396626 (mod 9663676416), clock 30, endpoint 1086336722 + 1162261467 z. -/
def route1467 : Chain :=
  ⟨⟨9032396626, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9032396626 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 7840750 (mod 8388608): B = 9032544082 (mod 9663676416), clock 30, endpoint 3259063370 + 3486784401 z. -/
def route1468 : Chain :=
  ⟨⟨9032544082, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9032544082 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 7840789 (mod 8388608): B = 9032589010 (mod 9663676416), clock 30, endpoint 120706652 + 129140163 z. -/
def route1469 : Chain :=
  ⟨⟨9032589010, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9032589010 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 7840822 (mod 8388608): B = 9032627026 (mod 9663676416), clock 30, endpoint 1086364433 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨9032627026, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9032627026 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 7840978 (mod 8388608): B = 9032806738 (mod 9663676416), clock 30, endpoint 3259158140 + 3486784401 z. -/
def route1471 : Chain :=
  ⟨⟨9032806738, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9032806738 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 7841088 (mod 8388608): B = 9032933458 (mod 9663676416), clock 30, endpoint 1086401288 + 1162261467 z. -/
def route1472 : Chain :=
  ⟨⟨9032933458, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9032933458 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 7841555 (mod 8388608): B = 9033471442 (mod 9663676416), clock 30, endpoint 362155331 + 387420489 z. -/
def route1473 : Chain :=
  ⟨⟨9033471442, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9033471442 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 7841711 (mod 8388608): B = 9033651154 (mod 9663676416), clock 30, endpoint 1086487607 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨9033651154, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9033651154 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 7842034 (mod 8388608): B = 9034023250 (mod 9663676416), clock 30, endpoint 362177453 + 387420489 z. -/
def route1475 : Chain :=
  ⟨⟨9034023250, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9034023250 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 7842129 (mod 8388608): B = 9034132690 (mod 9663676416), clock 30, endpoint 1086545522 + 1162261467 z. -/
def route1476 : Chain :=
  ⟨⟨9034132690, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9034132690 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 7842261 (mod 8388608): B = 9034284754 (mod 9663676416), clock 30, endpoint 1086563810 + 1162261467 z. -/
def route1477 : Chain :=
  ⟨⟨9034284754, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9034284754 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 7842865 (mod 8388608): B = 9034980562 (mod 9663676416), clock 30, endpoint 120738611 + 129140163 z. -/
def route1478 : Chain :=
  ⟨⟨9034980562, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9034980562 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 7843155 (mod 8388608): B = 9035314642 (mod 9663676416), clock 30, endpoint 1086687677 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨9035314642, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9035314642 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 7843511 (mod 8388608): B = 9035724754 (mod 9663676416), clock 30, endpoint 120748556 + 129140163 z. -/
def route1480 : Chain :=
  ⟨⟨9035724754, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9035724754 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 7843695 (mod 8388608): B = 9035936722 (mod 9663676416), clock 30, endpoint 1086762494 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨9035936722, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9035936722 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 7843731 (mod 8388608): B = 9035978194 (mod 9663676416), clock 30, endpoint 40250648 + 43046721 z. -/
def route1482 : Chain :=
  ⟨⟨9035978194, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9035978194 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 7844119 (mod 8388608): B = 9036425170 (mod 9663676416), clock 30, endpoint 120757916 + 129140163 z. -/
def route1483 : Chain :=
  ⟨⟨9036425170, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9036425170 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 7844195 (mod 8388608): B = 9036512722 (mod 9663676416), clock 30, endpoint 120759086 + 129140163 z. -/
def route1484 : Chain :=
  ⟨⟨9036512722, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9036512722 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 7844223 (mod 8388608): B = 9036544978 (mod 9663676416), clock 30, endpoint 120759518 + 129140163 z. -/
def route1485 : Chain :=
  ⟨⟨9036544978, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9036544978 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 7845325 (mod 8388608): B = 9037814482 (mod 9663676416), clock 30, endpoint 362329445 + 387420489 z. -/
def route1486 : Chain :=
  ⟨⟨9037814482, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9037814482 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 7846336 (mod 8388608): B = 9038979154 (mod 9663676416), clock 30, endpoint 362376137 + 387420489 z. -/
def route1487 : Chain :=
  ⟨⟨9038979154, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9038979154 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 7846558 (mod 8388608): B = 9039234898 (mod 9663676416), clock 30, endpoint 1087159169 + 1162261467 z. -/
def route1488 : Chain :=
  ⟨⟨9039234898, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9039234898 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 7846639 (mod 8388608): B = 9039328210 (mod 9663676416), clock 30, endpoint 362390132 + 387420489 z. -/
def route1489 : Chain :=
  ⟨⟨9039328210, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9039328210 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 7846656 (mod 8388608): B = 9039347794 (mod 9663676416), clock 30, endpoint 1087172747 + 1162261467 z. -/
def route1490 : Chain :=
  ⟨⟨9039347794, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9039347794 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 7846708 (mod 8388608): B = 9039407698 (mod 9663676416), clock 30, endpoint 362393318 + 387420489 z. -/
def route1491 : Chain :=
  ⟨⟨9039407698, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9039407698 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 7846967 (mod 8388608): B = 9039706066 (mod 9663676416), clock 30, endpoint 3261647513 + 3486784401 z. -/
def route1492 : Chain :=
  ⟨⟨9039706066, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9039706066 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 7847170 (mod 8388608): B = 9039939922 (mod 9663676416), clock 30, endpoint 3261731888 + 3486784401 z. -/
def route1493 : Chain :=
  ⟨⟨9039939922, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9039939922 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 7847498 (mod 8388608): B = 9040317778 (mod 9663676416), clock 30, endpoint 1087289408 + 1162261467 z. -/
def route1494 : Chain :=
  ⟨⟨9040317778, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9040317778 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 7847544 (mod 8388608): B = 9040370770 (mod 9663676416), clock 30, endpoint 362431928 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨9040370770, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9040370770 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 7847590 (mod 8388608): B = 9040423762 (mod 9663676416), clock 30, endpoint 362434052 + 387420489 z. -/
def route1496 : Chain :=
  ⟨⟨9040423762, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9040423762 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 7847665 (mod 8388608): B = 9040510162 (mod 9663676416), clock 30, endpoint 362437517 + 387420489 z. -/
def route1497 : Chain :=
  ⟨⟨9040510162, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9040510162 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 7847974 (mod 8388608): B = 9040866130 (mod 9663676416), clock 30, endpoint 1087355360 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨9040866130, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9040866130 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 7848349 (mod 8388608): B = 9041298130 (mod 9663676416), clock 30, endpoint 362469107 + 387420489 z. -/
def route1499 : Chain :=
  ⟨⟨9041298130, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9041298130 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 7849363 (mod 8388608): B = 9042466258 (mod 9663676416), clock 30, endpoint 120838646 + 129140163 z. -/
def route1500 : Chain :=
  ⟨⟨9042466258, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9042466258 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 7849849 (mod 8388608): B = 9043026130 (mod 9663676416), clock 30, endpoint 4475783 + 4782969 z. -/
def route1501 : Chain :=
  ⟨⟨9043026130, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9043026130 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 7850007 (mod 8388608): B = 9043208146 (mod 9663676416), clock 30, endpoint 362545679 + 387420489 z. -/
def route1502 : Chain :=
  ⟨⟨9043208146, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9043208146 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 7850186 (mod 8388608): B = 9043414354 (mod 9663676416), clock 30, endpoint 1087661837 + 1162261467 z. -/
def route1503 : Chain :=
  ⟨⟨9043414354, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9043414354 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 7850419 (mod 8388608): B = 9043682770 (mod 9663676416), clock 30, endpoint 1087694120 + 1162261467 z. -/
def route1504 : Chain :=
  ⟨⟨9043682770, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9043682770 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 7851202 (mod 8388608): B = 9044584786 (mod 9663676416), clock 30, endpoint 1087802606 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨9044584786, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9044584786 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 7851414 (mod 8388608): B = 9044829010 (mod 9663676416), clock 30, endpoint 1087831979 + 1162261467 z. -/
def route1506 : Chain :=
  ⟨⟨9044829010, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9044829010 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 7851522 (mod 8388608): B = 9044953426 (mod 9663676416), clock 30, endpoint 120871883 + 129140163 z. -/
def route1507 : Chain :=
  ⟨⟨9044953426, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9044953426 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 7851862 (mod 8388608): B = 9045345106 (mod 9663676416), clock 30, endpoint 3263682152 + 3486784401 z. -/
def route1508 : Chain :=
  ⟨⟨9045345106, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9045345106 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 7852837 (mod 8388608): B = 9046468306 (mod 9663676416), clock 30, endpoint 40297376 + 43046721 z. -/
def route1509 : Chain :=
  ⟨⟨9046468306, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9046468306 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 7853004 (mod 8388608): B = 9046660690 (mod 9663676416), clock 30, endpoint 120894698 + 129140163 z. -/
def route1510 : Chain :=
  ⟨⟨9046660690, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9046660690 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 7853179 (mod 8388608): B = 9046862290 (mod 9663676416), clock 30, endpoint 40299131 + 43046721 z. -/
def route1511 : Chain :=
  ⟨⟨9046862290, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9046862290 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 7853226 (mod 8388608): B = 9046916434 (mod 9663676416), clock 30, endpoint 3264249107 + 3486784401 z. -/
def route1512 : Chain :=
  ⟨⟨9046916434, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9046916434 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 7853720 (mod 8388608): B = 9047485522 (mod 9663676416), clock 30, endpoint 3264454442 + 3486784401 z. -/
def route1513 : Chain :=
  ⟨⟨9047485522, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9047485522 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 7853928 (mod 8388608): B = 9047725138 (mod 9663676416), clock 30, endpoint 362726768 + 387420489 z. -/
def route1514 : Chain :=
  ⟨⟨9047725138, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9047725138 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 7854681 (mod 8388608): B = 9048592594 (mod 9663676416), clock 30, endpoint 362761544 + 387420489 z. -/
def route1515 : Chain :=
  ⟨⟨9048592594, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9048592594 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 7854719 (mod 8388608): B = 9048636370 (mod 9663676416), clock 30, endpoint 362763299 + 387420489 z. -/
def route1516 : Chain :=
  ⟨⟨9048636370, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9048636370 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 7855346 (mod 8388608): B = 9049358674 (mod 9663676416), clock 30, endpoint 1088376770 + 1162261467 z. -/
def route1517 : Chain :=
  ⟨⟨9049358674, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9049358674 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 7855845 (mod 8388608): B = 9049933522 (mod 9663676416), clock 30, endpoint 1088445905 + 1162261467 z. -/
def route1518 : Chain :=
  ⟨⟨9049933522, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9049933522 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 7856084 (mod 8388608): B = 9050208850 (mod 9663676416), clock 30, endpoint 1088479019 + 1162261467 z. -/
def route1519 : Chain :=
  ⟨⟨9050208850, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9050208850 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 7856658 (mod 8388608): B = 9050870098 (mod 9663676416), clock 30, endpoint 3265675643 + 3486784401 z. -/
def route1520 : Chain :=
  ⟨⟨9050870098, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9050870098 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 7857486 (mod 8388608): B = 9051823954 (mod 9663676416), clock 30, endpoint 362891090 + 387420489 z. -/
def route1521 : Chain :=
  ⟨⟨9051823954, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9051823954 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 7857822 (mod 8388608): B = 9052211026 (mod 9663676416), clock 30, endpoint 1088719823 + 1162261467 z. -/
def route1522 : Chain :=
  ⟨⟨9052211026, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9052211026 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 7857974 (mod 8388608): B = 9052386130 (mod 9663676416), clock 30, endpoint 1088740883 + 1162261467 z. -/
def route1523 : Chain :=
  ⟨⟨9052386130, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9052386130 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 7858135 (mod 8388608): B = 9052571602 (mod 9663676416), clock 30, endpoint 3266289569 + 3486784401 z. -/
def route1524 : Chain :=
  ⟨⟨9052571602, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9052571602 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 7858322 (mod 8388608): B = 9052787026 (mod 9663676416), clock 30, endpoint 362929700 + 387420489 z. -/
def route1525 : Chain :=
  ⟨⟨9052787026, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9052787026 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 7858474 (mod 8388608): B = 9052962130 (mod 9663676416), clock 30, endpoint 362936720 + 387420489 z. -/
def route1526 : Chain :=
  ⟨⟨9052962130, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9052962130 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 7859015 (mod 8388608): B = 9053585362 (mod 9663676416), clock 30, endpoint 120987236 + 129140163 z. -/
def route1527 : Chain :=
  ⟨⟨9053585362, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9053585362 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 7859185 (mod 8388608): B = 9053781202 (mod 9663676416), clock 30, endpoint 1088908670 + 1162261467 z. -/
def route1528 : Chain :=
  ⟨⟨9053781202, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9053781202 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 7859379 (mod 8388608): B = 9054004690 (mod 9663676416), clock 30, endpoint 29401259816 + 31381059609 z. -/
def route1529 : Chain :=
  ⟨⟨9054004690, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9054004690 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 7859527 (mod 8388608): B = 9054175186 (mod 9663676416), clock 30, endpoint 1088956055 + 1162261467 z. -/
def route1530 : Chain :=
  ⟨⟨9054175186, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9054175186 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 7859557 (mod 8388608): B = 9054209746 (mod 9663676416), clock 30, endpoint 1088960213 + 1162261467 z. -/
def route1531 : Chain :=
  ⟨⟨9054209746, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9054209746 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 7859615 (mod 8388608): B = 9054276562 (mod 9663676416), clock 30, endpoint 1088968247 + 1162261467 z. -/
def route1532 : Chain :=
  ⟨⟨9054276562, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9054276562 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 7859843 (mod 8388608): B = 9054539218 (mod 9663676416), clock 30, endpoint 1088999837 + 1162261467 z. -/
def route1533 : Chain :=
  ⟨⟨9054539218, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9054539218 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 7859903 (mod 8388608): B = 9054608338 (mod 9663676416), clock 30, endpoint 363002717 + 387420489 z. -/
def route1534 : Chain :=
  ⟨⟨9054608338, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9054608338 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 7859951 (mod 8388608): B = 9054663634 (mod 9663676416), clock 30, endpoint 121001645 + 129140163 z. -/
def route1535 : Chain :=
  ⟨⟨9054663634, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9054663634 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 7860397 (mod 8388608): B = 9055177426 (mod 9663676416), clock 30, endpoint 121008512 + 129140163 z. -/
def route1536 : Chain :=
  ⟨⟨9055177426, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9055177426 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 7860582 (mod 8388608): B = 9055390546 (mod 9663676416), clock 30, endpoint 40337120 + 43046721 z. -/
def route1537 : Chain :=
  ⟨⟨9055390546, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9055390546 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 7861267 (mod 8388608): B = 9056179666 (mod 9663676416), clock 30, endpoint 1089197138 + 1162261467 z. -/
def route1538 : Chain :=
  ⟨⟨9056179666, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9056179666 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 7861445 (mod 8388608): B = 9056384722 (mod 9663676416), clock 30, endpoint 363073934 + 387420489 z. -/
def route1539 : Chain :=
  ⟨⟨9056384722, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9056384722 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 7861512 (mod 8388608): B = 9056461906 (mod 9663676416), clock 30, endpoint 3267693242 + 3486784401 z. -/
def route1540 : Chain :=
  ⟨⟨9056461906, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9056461906 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 7862117 (mod 8388608): B = 9057158866 (mod 9663676416), clock 30, endpoint 121034990 + 129140163 z. -/
def route1541 : Chain :=
  ⟨⟨9057158866, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9057158866 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 7862162 (mod 8388608): B = 9057210706 (mod 9663676416), clock 30, endpoint 1089321140 + 1162261467 z. -/
def route1542 : Chain :=
  ⟨⟨9057210706, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9057210706 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 7862666 (mod 8388608): B = 9057791314 (mod 9663676416), clock 30, endpoint 1089390971 + 1162261467 z. -/
def route1543 : Chain :=
  ⟨⟨9057791314, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9057791314 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 7862818 (mod 8388608): B = 9057966418 (mod 9663676416), clock 30, endpoint 1089412031 + 1162261467 z. -/
def route1544 : Chain :=
  ⟨⟨9057966418, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9057966418 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 7862928 (mod 8388608): B = 9058093138 (mod 9663676416), clock 30, endpoint 363142424 + 387420489 z. -/
def route1545 : Chain :=
  ⟨⟨9058093138, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9058093138 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 7862944 (mod 8388608): B = 9058111570 (mod 9663676416), clock 30, endpoint 1089429488 + 1162261467 z. -/
def route1546 : Chain :=
  ⟨⟨9058111570, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9058111570 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 7863110 (mod 8388608): B = 9058302802 (mod 9663676416), clock 30, endpoint 363150830 + 387420489 z. -/
def route1547 : Chain :=
  ⟨⟨9058302802, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9058302802 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 7863119 (mod 8388608): B = 9058313170 (mod 9663676416), clock 30, endpoint 121050416 + 129140163 z. -/
def route1548 : Chain :=
  ⟨⟨9058313170, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9058313170 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 7863219 (mod 8388608): B = 9058428370 (mod 9663676416), clock 30, endpoint 121051955 + 129140163 z. -/
def route1549 : Chain :=
  ⟨⟨9058428370, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9058428370 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 7863248 (mod 8388608): B = 9058461778 (mod 9663676416), clock 30, endpoint 1089471608 + 1162261467 z. -/
def route1550 : Chain :=
  ⟨⟨9058461778, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9058461778 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 7863350 (mod 8388608): B = 9058579282 (mod 9663676416), clock 30, endpoint 1089485741 + 1162261467 z. -/
def route1551 : Chain :=
  ⟨⟨9058579282, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9058579282 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 7863422 (mod 8388608): B = 9058662226 (mod 9663676416), clock 30, endpoint 363165239 + 387420489 z. -/
def route1552 : Chain :=
  ⟨⟨9058662226, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9058662226 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 7863827 (mod 8388608): B = 9059128786 (mod 9663676416), clock 30, endpoint 121061315 + 129140163 z. -/
def route1553 : Chain :=
  ⟨⟨9059128786, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9059128786 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 7864123 (mod 8388608): B = 9059469778 (mod 9663676416), clock 30, endpoint 40355291 + 43046721 z. -/
def route1554 : Chain :=
  ⟨⟨9059469778, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9059469778 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 7864283 (mod 8388608): B = 9059654098 (mod 9663676416), clock 30, endpoint 121068335 + 129140163 z. -/
def route1555 : Chain :=
  ⟨⟨9059654098, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9059654098 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 7864338 (mod 8388608): B = 9059717458 (mod 9663676416), clock 30, endpoint 1089622631 + 1162261467 z. -/
def route1556 : Chain :=
  ⟨⟨9059717458, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9059717458 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 7864372 (mod 8388608): B = 9059756626 (mod 9663676416), clock 30, endpoint 363209114 + 387420489 z. -/
def route1557 : Chain :=
  ⟨⟨9059756626, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9059756626 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 7864478 (mod 8388608): B = 9059878738 (mod 9663676416), clock 30, endpoint 363214010 + 387420489 z. -/
def route1558 : Chain :=
  ⟨⟨9059878738, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9059878738 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 7864486 (mod 8388608): B = 9059887954 (mod 9663676416), clock 30, endpoint 363214379 + 387420489 z. -/
def route1559 : Chain :=
  ⟨⟨9059887954, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9059887954 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 7865235 (mod 8388608): B = 9060750802 (mod 9663676416), clock 30, endpoint 1089746912 + 1162261467 z. -/
def route1560 : Chain :=
  ⟨⟨9060750802, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9060750802 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 7865392 (mod 8388608): B = 9060931666 (mod 9663676416), clock 30, endpoint 121085408 + 129140163 z. -/
def route1561 : Chain :=
  ⟨⟨9060931666, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9060931666 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 7865436 (mod 8388608): B = 9060982354 (mod 9663676416), clock 30, endpoint 363258254 + 387420489 z. -/
def route1562 : Chain :=
  ⟨⟨9060982354, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9060982354 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 7866175 (mod 8388608): B = 9061833682 (mod 9663676416), clock 30, endpoint 1089877151 + 1162261467 z. -/
def route1563 : Chain :=
  ⟨⟨9061833682, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9061833682 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 7866420 (mod 8388608): B = 9062115922 (mod 9663676416), clock 30, endpoint 1089911096 + 1162261467 z. -/
def route1564 : Chain :=
  ⟨⟨9062115922, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9062115922 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 7866730 (mod 8388608): B = 9062473042 (mod 9663676416), clock 30, endpoint 1089954047 + 1162261467 z. -/
def route1565 : Chain :=
  ⟨⟨9062473042, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9062473042 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 7867072 (mod 8388608): B = 9062867026 (mod 9663676416), clock 30, endpoint 1090001432 + 1162261467 z. -/
def route1566 : Chain :=
  ⟨⟨9062867026, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9062867026 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 7867202 (mod 8388608): B = 9063016786 (mod 9663676416), clock 30, endpoint 121113272 + 129140163 z. -/
def route1567 : Chain :=
  ⟨⟨9063016786, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9063016786 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 7867284 (mod 8388608): B = 9063111250 (mod 9663676416), clock 30, endpoint 1090030805 + 1162261467 z. -/
def route1568 : Chain :=
  ⟨⟨9063111250, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9063111250 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 7867648 (mod 8388608): B = 9063530578 (mod 9663676416), clock 30, endpoint 363360413 + 387420489 z. -/
def route1569 : Chain :=
  ⟨⟨9063530578, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9063530578 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 7867702 (mod 8388608): B = 9063592786 (mod 9663676416), clock 30, endpoint 1090088720 + 1162261467 z. -/
def route1570 : Chain :=
  ⟨⟨9063592786, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9063592786 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 7867771 (mod 8388608): B = 9063672274 (mod 9663676416), clock 30, endpoint 40374011 + 43046721 z. -/
def route1571 : Chain :=
  ⟨⟨9063672274, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9063672274 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 7868502 (mod 8388608): B = 9064514386 (mod 9663676416), clock 30, endpoint 3270598685 + 3486784401 z. -/
def route1572 : Chain :=
  ⟨⟨9064514386, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9064514386 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 7868798 (mod 8388608): B = 9064855378 (mod 9663676416), clock 30, endpoint 121137842 + 129140163 z. -/
def route1573 : Chain :=
  ⟨⟨9064855378, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9064855378 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 7869748 (mod 8388608): B = 9065949778 (mod 9663676416), clock 30, endpoint 121152467 + 129140163 z. -/
def route1574 : Chain :=
  ⟨⟨9065949778, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9065949778 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 7869760 (mod 8388608): B = 9065963602 (mod 9663676416), clock 30, endpoint 363457955 + 387420489 z. -/
def route1575 : Chain :=
  ⟨⟨9065963602, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9065963602 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 7869829 (mod 8388608): B = 9066043090 (mod 9663676416), clock 30, endpoint 363461141 + 387420489 z. -/
def route1576 : Chain :=
  ⟨⟨9066043090, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9066043090 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 7870090 (mod 8388608): B = 9066343762 (mod 9663676416), clock 30, endpoint 121157732 + 129140163 z. -/
def route1577 : Chain :=
  ⟨⟨9066343762, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9066343762 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 7870168 (mod 8388608): B = 9066433618 (mod 9663676416), clock 30, endpoint 1090430390 + 1162261467 z. -/
def route1578 : Chain :=
  ⟨⟨9066433618, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9066433618 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 7870437 (mod 8388608): B = 9066743506 (mod 9663676416), clock 30, endpoint 363489221 + 387420489 z. -/
def route1579 : Chain :=
  ⟨⟨9066743506, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9066743506 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 7870741 (mod 8388608): B = 9067093714 (mod 9663676416), clock 30, endpoint 363503261 + 387420489 z. -/
def route1580 : Chain :=
  ⟨⟨9067093714, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9067093714 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 7870955 (mod 8388608): B = 9067340242 (mod 9663676416), clock 30, endpoint 1090539431 + 1162261467 z. -/
def route1581 : Chain :=
  ⟨⟨9067340242, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9067340242 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 7871498 (mod 8388608): B = 9067965778 (mod 9663676416), clock 30, endpoint 1090614665 + 1162261467 z. -/
def route1582 : Chain :=
  ⟨⟨9067965778, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9067965778 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 7871551 (mod 8388608): B = 9068026834 (mod 9663676416), clock 30, endpoint 1090622009 + 1162261467 z. -/
def route1583 : Chain :=
  ⟨⟨9068026834, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9068026834 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 7871591 (mod 8388608): B = 9068072914 (mod 9663676416), clock 30, endpoint 363542519 + 387420489 z. -/
def route1584 : Chain :=
  ⟨⟨9068072914, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9068072914 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 7871623 (mod 8388608): B = 9068109778 (mod 9663676416), clock 30, endpoint 363543995 + 387420489 z. -/
def route1585 : Chain :=
  ⟨⟨9068109778, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9068109778 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 7871688 (mod 8388608): B = 9068184658 (mod 9663676416), clock 30, endpoint 1090640990 + 1162261467 z. -/
def route1586 : Chain :=
  ⟨⟨9068184658, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9068184658 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 7871857 (mod 8388608): B = 9068379346 (mod 9663676416), clock 30, endpoint 1090664405 + 1162261467 z. -/
def route1587 : Chain :=
  ⟨⟨9068379346, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9068379346 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 7871954 (mod 8388608): B = 9068491090 (mod 9663676416), clock 30, endpoint 1090677845 + 1162261467 z. -/
def route1588 : Chain :=
  ⟨⟨9068491090, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9068491090 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 7872147 (mod 8388608): B = 9068713426 (mod 9663676416), clock 30, endpoint 363568196 + 387420489 z. -/
def route1589 : Chain :=
  ⟨⟨9068713426, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9068713426 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 7872210 (mod 8388608): B = 9068786002 (mod 9663676416), clock 30, endpoint 1090713314 + 1162261467 z. -/
def route1590 : Chain :=
  ⟨⟨9068786002, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9068786002 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 7872235 (mod 8388608): B = 9068814802 (mod 9663676416), clock 30, endpoint 1090716779 + 1162261467 z. -/
def route1591 : Chain :=
  ⟨⟨9068814802, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9068814802 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 7872451 (mod 8388608): B = 9069063634 (mod 9663676416), clock 30, endpoint 363582236 + 387420489 z. -/
def route1592 : Chain :=
  ⟨⟨9069063634, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9069063634 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 7872527 (mod 8388608): B = 9069151186 (mod 9663676416), clock 30, endpoint 363585746 + 387420489 z. -/
def route1593 : Chain :=
  ⟨⟨9069151186, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9069151186 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 7872725 (mod 8388608): B = 9069379282 (mod 9663676416), clock 30, endpoint 363594890 + 387420489 z. -/
def route1594 : Chain :=
  ⟨⟨9069379282, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9069379282 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 7872839 (mod 8388608): B = 9069510610 (mod 9663676416), clock 30, endpoint 363600155 + 387420489 z. -/
def route1595 : Chain :=
  ⟨⟨9069510610, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9069510610 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 7873774 (mod 8388608): B = 9070587730 (mod 9663676416), clock 30, endpoint 363643337 + 387420489 z. -/
def route1596 : Chain :=
  ⟨⟨9070587730, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9070587730 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 7873831 (mod 8388608): B = 9070653394 (mod 9663676416), clock 30, endpoint 1090937909 + 1162261467 z. -/
def route1597 : Chain :=
  ⟨⟨9070653394, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9070653394 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 7873921 (mod 8388608): B = 9070757074 (mod 9663676416), clock 30, endpoint 121216709 + 129140163 z. -/
def route1598 : Chain :=
  ⟨⟨9070757074, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9070757074 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 7874021 (mod 8388608): B = 9070872274 (mod 9663676416), clock 30, endpoint 1090964234 + 1162261467 z. -/
def route1599 : Chain :=
  ⟨⟨9070872274, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9070872274 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 7874610 (mod 8388608): B = 9071550802 (mod 9663676416), clock 30, endpoint 363681947 + 387420489 z. -/
def route1600 : Chain :=
  ⟨⟨9071550802, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9071550802 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 7875154 (mod 8388608): B = 9072177490 (mod 9663676416), clock 30, endpoint 9820090910 + 10460353203 z. -/
def route1601 : Chain :=
  ⟨⟨9072177490, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9072177490 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 7875631 (mod 8388608): B = 9072726994 (mod 9663676416), clock 30, endpoint 121243034 + 129140163 z. -/
def route1602 : Chain :=
  ⟨⟨9072726994, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9072726994 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 7876750 (mod 8388608): B = 9074016082 (mod 9663676416), clock 30, endpoint 9822081080 + 10460353203 z. -/
def route1603 : Chain :=
  ⟨⟨9074016082, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9074016082 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 7876821 (mod 8388608): B = 9074097874 (mod 9663676416), clock 30, endpoint 363784061 + 387420489 z. -/
def route1604 : Chain :=
  ⟨⟨9074097874, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9074097874 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 7877151 (mod 8388608): B = 9074478034 (mod 9663676416), clock 30, endpoint 121266434 + 129140163 z. -/
def route1605 : Chain :=
  ⟨⟨9074478034, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9074478034 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 7877460 (mod 8388608): B = 9074834002 (mod 9663676416), clock 30, endpoint 363813572 + 387420489 z. -/
def route1606 : Chain :=
  ⟨⟨9074834002, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9074834002 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 7877826 (mod 8388608): B = 9075255634 (mod 9663676416), clock 30, endpoint 1091491424 + 1162261467 z. -/
def route1607 : Chain :=
  ⟨⟨9075255634, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9075255634 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 7877954 (mod 8388608): B = 9075403090 (mod 9663676416), clock 30, endpoint 363836387 + 387420489 z. -/
def route1608 : Chain :=
  ⟨⟨9075403090, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9075403090 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 7878046 (mod 8388608): B = 9075509074 (mod 9663676416), clock 30, endpoint 3274565717 + 3486784401 z. -/
def route1609 : Chain :=
  ⟨⟨9075509074, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9075509074 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 7878070 (mod 8388608): B = 9075536722 (mod 9663676416), clock 30, endpoint 1091525231 + 1162261467 z. -/
def route1610 : Chain :=
  ⟨⟨9075536722, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9075536722 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 7878075 (mod 8388608): B = 9075542482 (mod 9663676416), clock 30, endpoint 363841976 + 387420489 z. -/
def route1611 : Chain :=
  ⟨⟨9075542482, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9075542482 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 7879026 (mod 8388608): B = 9076638034 (mod 9663676416), clock 30, endpoint 363885896 + 387420489 z. -/
def route1612 : Chain :=
  ⟨⟨9076638034, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9076638034 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 7879352 (mod 8388608): B = 9077013586 (mod 9663676416), clock 30, endpoint 1091702855 + 1162261467 z. -/
def route1613 : Chain :=
  ⟨⟨9077013586, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9077013586 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 7880094 (mod 8388608): B = 9077868370 (mod 9663676416), clock 30, endpoint 1091805662 + 1162261467 z. -/
def route1614 : Chain :=
  ⟨⟨9077868370, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9077868370 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 7880151 (mod 8388608): B = 9077934034 (mod 9663676416), clock 30, endpoint 9826322024 + 10460353203 z. -/
def route1615 : Chain :=
  ⟨⟨9077934034, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9077934034 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 7880280 (mod 8388608): B = 9078082642 (mod 9663676416), clock 30, endpoint 363943811 + 387420489 z. -/
def route1616 : Chain :=
  ⟨⟨9078082642, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9078082642 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 7880518 (mod 8388608): B = 9078356818 (mod 9663676416), clock 30, endpoint 40439423 + 43046721 z. -/
def route1617 : Chain :=
  ⟨⟨9078356818, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9078356818 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 7880634 (mod 8388608): B = 9078490450 (mod 9663676416), clock 30, endpoint 1091880479 + 1162261467 z. -/
def route1618 : Chain :=
  ⟨⟨9078490450, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9078490450 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 7880850 (mod 8388608): B = 9078739282 (mod 9663676416), clock 30, endpoint 363970136 + 387420489 z. -/
def route1619 : Chain :=
  ⟨⟨9078739282, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9078739282 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 7880896 (mod 8388608): B = 9078792274 (mod 9663676416), clock 30, endpoint 3275750339 + 3486784401 z. -/
def route1620 : Chain :=
  ⟨⟨9078792274, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9078792274 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 7881220 (mod 8388608): B = 9079165522 (mod 9663676416), clock 30, endpoint 363987224 + 387420489 z. -/
def route1621 : Chain :=
  ⟨⟨9079165522, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9079165522 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 7881454 (mod 8388608): B = 9079435090 (mod 9663676416), clock 30, endpoint 1091994092 + 1162261467 z. -/
def route1622 : Chain :=
  ⟨⟨9079435090, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9079435090 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 7882225 (mod 8388608): B = 9080323282 (mod 9663676416), clock 30, endpoint 1092100916 + 1162261467 z. -/
def route1623 : Chain :=
  ⟨⟨9080323282, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9080323282 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 7882496 (mod 8388608): B = 9080635474 (mod 9663676416), clock 30, endpoint 1092138464 + 1162261467 z. -/
def route1624 : Chain :=
  ⟨⟨9080635474, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9080635474 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 7882623 (mod 8388608): B = 9080781778 (mod 9663676416), clock 30, endpoint 121350674 + 129140163 z. -/
def route1625 : Chain :=
  ⟨⟨9080781778, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9080781778 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 7882904 (mod 8388608): B = 9081105490 (mod 9663676416), clock 30, endpoint 1092194993 + 1162261467 z. -/
def route1626 : Chain :=
  ⟨⟨9081105490, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9081105490 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 7884286 (mod 8388608): B = 9082697554 (mod 9663676416), clock 30, endpoint 3277159418 + 3486784401 z. -/
def route1627 : Chain :=
  ⟨⟨9082697554, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9082697554 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 7884504 (mod 8388608): B = 9082948690 (mod 9663676416), clock 30, endpoint 3277250030 + 3486784401 z. -/
def route1628 : Chain :=
  ⟨⟨9082948690, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9082948690 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 7884554 (mod 8388608): B = 9083006290 (mod 9663676416), clock 30, endpoint 121380401 + 129140163 z. -/
def route1629 : Chain :=
  ⟨⟨9083006290, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9083006290 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 7885464 (mod 8388608): B = 9084054610 (mod 9663676416), clock 30, endpoint 3277649063 + 3486784401 z. -/
def route1630 : Chain :=
  ⟨⟨9084054610, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9084054610 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 7885713 (mod 8388608): B = 9084341458 (mod 9663676416), clock 30, endpoint 364194731 + 387420489 z. -/
def route1631 : Chain :=
  ⟨⟨9084341458, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9084341458 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 7886383 (mod 8388608): B = 9085113298 (mod 9663676416), clock 30, endpoint 364225673 + 387420489 z. -/
def route1632 : Chain :=
  ⟨⟨9085113298, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9085113298 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 7886635 (mod 8388608): B = 9085403602 (mod 9663676416), clock 30, endpoint 1092711932 + 1162261467 z. -/
def route1633 : Chain :=
  ⟨⟨9085403602, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9085403602 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 7887091 (mod 8388608): B = 9085928914 (mod 9663676416), clock 30, endpoint 1092775112 + 1162261467 z. -/
def route1634 : Chain :=
  ⟨⟨9085928914, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9085928914 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 7887599 (mod 8388608): B = 9086514130 (mod 9663676416), clock 30, endpoint 364281833 + 387420489 z. -/
def route1635 : Chain :=
  ⟨⟨9086514130, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9086514130 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 7888042 (mod 8388608): B = 9087024466 (mod 9663676416), clock 30, endpoint 1092906875 + 1162261467 z. -/
def route1636 : Chain :=
  ⟨⟨9087024466, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9087024466 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 7888149 (mod 8388608): B = 9087147730 (mod 9663676416), clock 30, endpoint 40478582 + 43046721 z. -/
def route1637 : Chain :=
  ⟨⟨9087147730, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9087147730 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 7888285 (mod 8388608): B = 9087304402 (mod 9663676416), clock 30, endpoint 121437839 + 129140163 z. -/
def route1638 : Chain :=
  ⟨⟨9087304402, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9087304402 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 7888295 (mod 8388608): B = 9087315922 (mod 9663676416), clock 30, endpoint 1092941930 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨9087315922, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9087315922 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 7888465 (mod 8388608): B = 9087511762 (mod 9663676416), clock 30, endpoint 1092965483 + 1162261467 z. -/
def route1640 : Chain :=
  ⟨⟨9087511762, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9087511762 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 7889088 (mod 8388608): B = 9088229458 (mod 9663676416), clock 30, endpoint 3279155402 + 3486784401 z. -/
def route1641 : Chain :=
  ⟨⟨9088229458, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9088229458 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 7889302 (mod 8388608): B = 9088475986 (mod 9663676416), clock 30, endpoint 364360484 + 387420489 z. -/
def route1642 : Chain :=
  ⟨⟨9088475986, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9088475986 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 7889338 (mod 8388608): B = 9088517458 (mod 9663676416), clock 30, endpoint 3279259316 + 3486784401 z. -/
def route1643 : Chain :=
  ⟨⟨9088517458, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9088517458 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 7889534 (mod 8388608): B = 9088743250 (mod 9663676416), clock 30, endpoint 1093113596 + 1162261467 z. -/
def route1644 : Chain :=
  ⟨⟨9088743250, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9088743250 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 7889876 (mod 8388608): B = 9089137234 (mod 9663676416), clock 30, endpoint 1093160981 + 1162261467 z. -/
def route1645 : Chain :=
  ⟨⟨9089137234, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9089137234 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 7890019 (mod 8388608): B = 9089301970 (mod 9663676416), clock 30, endpoint 121464533 + 129140163 z. -/
def route1646 : Chain :=
  ⟨⟨9089301970, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9089301970 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 7890451 (mod 8388608): B = 9089799634 (mod 9663676416), clock 30, endpoint 121471184 + 129140163 z. -/
def route1647 : Chain :=
  ⟨⟨9089799634, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9089799634 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 7890665 (mod 8388608): B = 9090046162 (mod 9663676416), clock 30, endpoint 121474478 + 129140163 z. -/
def route1648 : Chain :=
  ⟨⟨9090046162, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9090046162 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 7890779 (mod 8388608): B = 9090177490 (mod 9663676416), clock 30, endpoint 121476233 + 129140163 z. -/
def route1649 : Chain :=
  ⟨⟨9090177490, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9090177490 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 7890931 (mod 8388608): B = 9090352594 (mod 9663676416), clock 30, endpoint 121478573 + 129140163 z. -/
def route1650 : Chain :=
  ⟨⟨9090352594, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9090352594 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 7890986 (mod 8388608): B = 9090415954 (mod 9663676416), clock 30, endpoint 9839832959 + 10460353203 z. -/
def route1651 : Chain :=
  ⟨⟨9090415954, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9090415954 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 7892038 (mod 8388608): B = 9091627858 (mod 9663676416), clock 30, endpoint 364486844 + 387420489 z. -/
def route1652 : Chain :=
  ⟨⟨9091627858, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9091627858 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 7892389 (mod 8388608): B = 9092032210 (mod 9663676416), clock 30, endpoint 121501019 + 129140163 z. -/
def route1653 : Chain :=
  ⟨⟨9092032210, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9092032210 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 7892435 (mod 8388608): B = 9092085202 (mod 9663676416), clock 30, endpoint 1093515536 + 1162261467 z. -/
def route1654 : Chain :=
  ⟨⟨9092085202, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9092085202 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 7892731 (mod 8388608): B = 9092426194 (mod 9663676416), clock 30, endpoint 121506284 + 129140163 z. -/
def route1655 : Chain :=
  ⟨⟨9092426194, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9092426194 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 7892755 (mod 8388608): B = 9092453842 (mod 9663676416), clock 30, endpoint 121506653 + 129140163 z. -/
def route1656 : Chain :=
  ⟨⟨9092453842, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9092453842 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 7893176 (mod 8388608): B = 9092938834 (mod 9663676416), clock 30, endpoint 3280854608 + 3486784401 z. -/
def route1657 : Chain :=
  ⟨⟨9092938834, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9092938834 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 7893399 (mod 8388608): B = 9093195730 (mod 9663676416), clock 30, endpoint 3280947302 + 3486784401 z. -/
def route1658 : Chain :=
  ⟨⟨9093195730, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9093195730 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 7893667 (mod 8388608): B = 9093504466 (mod 9663676416), clock 30, endpoint 121520693 + 129140163 z. -/
def route1659 : Chain :=
  ⟨⟨9093504466, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9093504466 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 7893696 (mod 8388608): B = 9093537874 (mod 9663676416), clock 30, endpoint 1093690250 + 1162261467 z. -/
def route1660 : Chain :=
  ⟨⟨9093537874, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9093537874 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 7893733 (mod 8388608): B = 9093580498 (mod 9663676416), clock 30, endpoint 364565126 + 387420489 z. -/
def route1661 : Chain :=
  ⟨⟨9093580498, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9093580498 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 7894629 (mod 8388608): B = 9094612690 (mod 9663676416), clock 30, endpoint 1093819520 + 1162261467 z. -/
def route1662 : Chain :=
  ⟨⟨9094612690, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9094612690 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 7894783 (mod 8388608): B = 9094790098 (mod 9663676416), clock 30, endpoint 121537874 + 129140163 z. -/
def route1663 : Chain :=
  ⟨⟨9094790098, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9094790098 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 7894900 (mod 8388608): B = 9094924882 (mod 9663676416), clock 30, endpoint 1093857068 + 1162261467 z. -/
def route1664 : Chain :=
  ⟨⟨9094924882, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9094924882 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 7894970 (mod 8388608): B = 9095005522 (mod 9663676416), clock 30, endpoint 3281600297 + 3486784401 z. -/
def route1665 : Chain :=
  ⟨⟨9095005522, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9095005522 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 7895086 (mod 8388608): B = 9095139154 (mod 9663676416), clock 30, endpoint 364627613 + 387420489 z. -/
def route1666 : Chain :=
  ⟨⟨9095139154, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9095139154 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 7895491 (mod 8388608): B = 9095605714 (mod 9663676416), clock 30, endpoint 121548773 + 129140163 z. -/
def route1667 : Chain :=
  ⟨⟨9095605714, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9095605714 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 7895694 (mod 8388608): B = 9095839570 (mod 9663676416), clock 30, endpoint 364655693 + 387420489 z. -/
def route1668 : Chain :=
  ⟨⟨9095839570, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9095839570 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 7896515 (mod 8388608): B = 9096785362 (mod 9663676416), clock 30, endpoint 3282242492 + 3486784401 z. -/
def route1669 : Chain :=
  ⟨⟨9096785362, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9096785362 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 7896517 (mod 8388608): B = 9096787666 (mod 9663676416), clock 30, endpoint 121564568 + 129140163 z. -/
def route1670 : Chain :=
  ⟨⟨9096787666, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9096787666 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 7896519 (mod 8388608): B = 9096789970 (mod 9663676416), clock 30, endpoint 1094081384 + 1162261467 z. -/
def route1671 : Chain :=
  ⟨⟨9096789970, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9096789970 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 7896747 (mod 8388608): B = 9097052626 (mod 9663676416), clock 30, endpoint 1094112974 + 1162261467 z. -/
def route1672 : Chain :=
  ⟨⟨9097052626, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9097052626 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 7897055 (mod 8388608): B = 9097407442 (mod 9663676416), clock 30, endpoint 3282466943 + 3486784401 z. -/
def route1673 : Chain :=
  ⟨⟨9097407442, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9097407442 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 7897127 (mod 8388608): B = 9097490386 (mod 9663676416), clock 30, endpoint 1094165624 + 1162261467 z. -/
def route1674 : Chain :=
  ⟨⟨9097490386, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9097490386 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 7897491 (mod 8388608): B = 9097909714 (mod 9663676416), clock 30, endpoint 1094216060 + 1162261467 z. -/
def route1675 : Chain :=
  ⟨⟨9097909714, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9097909714 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 7897541 (mod 8388608): B = 9097967314 (mod 9663676416), clock 30, endpoint 3282668957 + 3486784401 z. -/
def route1676 : Chain :=
  ⟨⟨9097967314, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9097967314 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 7897710 (mod 8388608): B = 9098162002 (mod 9663676416), clock 30, endpoint 9848217593 + 10460353203 z. -/
def route1677 : Chain :=
  ⟨⟨9098162002, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9098162002 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 7898035 (mod 8388608): B = 9098536402 (mod 9663676416), clock 30, endpoint 364763810 + 387420489 z. -/
def route1678 : Chain :=
  ⟨⟨9098536402, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9098536402 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 7898263 (mod 8388608): B = 9098799058 (mod 9663676416), clock 30, endpoint 364774340 + 387420489 z. -/
def route1679 : Chain :=
  ⟨⟨9098799058, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9098799058 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 7898448 (mod 8388608): B = 9099012178 (mod 9663676416), clock 30, endpoint 121594295 + 129140163 z. -/
def route1680 : Chain :=
  ⟨⟨9099012178, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9099012178 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 7898790 (mod 8388608): B = 9099406162 (mod 9663676416), clock 30, endpoint 121599560 + 129140163 z. -/
def route1681 : Chain :=
  ⟨⟨9099406162, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9099406162 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 7898797 (mod 8388608): B = 9099414226 (mod 9663676416), clock 30, endpoint 121599668 + 129140163 z. -/
def route1682 : Chain :=
  ⟨⟨9099414226, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9099414226 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 7898866 (mod 8388608): B = 9099493714 (mod 9663676416), clock 30, endpoint 121600730 + 129140163 z. -/
def route1683 : Chain :=
  ⟨⟨9099493714, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9099493714 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 7899151 (mod 8388608): B = 9099822034 (mod 9663676416), clock 30, endpoint 364815353 + 387420489 z. -/
def route1684 : Chain :=
  ⟨⟨9099822034, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9099822034 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 7899320 (mod 8388608): B = 9100016722 (mod 9663676416), clock 30, endpoint 3283408406 + 3486784401 z. -/
def route1685 : Chain :=
  ⟨⟨9100016722, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9100016722 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 7899426 (mod 8388608): B = 9100138834 (mod 9663676416), clock 30, endpoint 364828052 + 387420489 z. -/
def route1686 : Chain :=
  ⟨⟨9100138834, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9100138834 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 7899567 (mod 8388608): B = 9100301266 (mod 9663676416), clock 30, endpoint 9850533221 + 10460353203 z. -/
def route1687 : Chain :=
  ⟨⟨9100301266, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9100301266 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 7899702 (mod 8388608): B = 9100456786 (mod 9663676416), clock 30, endpoint 121613600 + 129140163 z. -/
def route1688 : Chain :=
  ⟨⟨9100456786, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9100456786 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 7899992 (mod 8388608): B = 9100790866 (mod 9663676416), clock 30, endpoint 1094562578 + 1162261467 z. -/
def route1689 : Chain :=
  ⟨⟨9100790866, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9100790866 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 7900398 (mod 8388608): B = 9101258578 (mod 9663676416), clock 30, endpoint 364872944 + 387420489 z. -/
def route1690 : Chain :=
  ⟨⟨9101258578, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9101258578 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 7900574 (mod 8388608): B = 9101461330 (mod 9663676416), clock 30, endpoint 3283929641 + 3486784401 z. -/
def route1691 : Chain :=
  ⟨⟨9101461330, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9101461330 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 7900906 (mod 8388608): B = 9101843794 (mod 9663676416), clock 30, endpoint 3284067638 + 3486784401 z. -/
def route1692 : Chain :=
  ⟨⟨9101843794, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9101843794 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 7901491 (mod 8388608): B = 9102517714 (mod 9663676416), clock 30, endpoint 3284310797 + 3486784401 z. -/
def route1693 : Chain :=
  ⟨⟨9102517714, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9102517714 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 7902229 (mod 8388608): B = 9103367890 (mod 9663676416), clock 30, endpoint 364957508 + 387420489 z. -/
def route1694 : Chain :=
  ⟨⟨9103367890, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9103367890 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 7902648 (mod 8388608): B = 9103850578 (mod 9663676416), clock 30, endpoint 3284791712 + 3486784401 z. -/
def route1695 : Chain :=
  ⟨⟨9103850578, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9103850578 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 7903333 (mod 8388608): B = 9104639698 (mod 9663676416), clock 30, endpoint 3285076439 + 3486784401 z. -/
def route1696 : Chain :=
  ⟨⟨9104639698, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9104639698 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 7903466 (mod 8388608): B = 9104792914 (mod 9663676416), clock 30, endpoint 1095043907 + 1162261467 z. -/
def route1697 : Chain :=
  ⟨⟨9104792914, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9104792914 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 7903998 (mod 8388608): B = 9105405778 (mod 9663676416), clock 30, endpoint 1095117617 + 1162261467 z. -/
def route1698 : Chain :=
  ⟨⟨9105405778, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9105405778 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 7904074 (mod 8388608): B = 9105493330 (mod 9663676416), clock 30, endpoint 1095128147 + 1162261467 z. -/
def route1699 : Chain :=
  ⟨⟨9105493330, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9105493330 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 7904115 (mod 8388608): B = 9105540562 (mod 9663676416), clock 30, endpoint 365044610 + 387420489 z. -/
def route1700 : Chain :=
  ⟨⟨9105540562, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9105540562 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 7904262 (mod 8388608): B = 9105709906 (mod 9663676416), clock 30, endpoint 121683800 + 129140163 z. -/
def route1701 : Chain :=
  ⟨⟨9105709906, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9105709906 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 7904583 (mod 8388608): B = 9106079698 (mod 9663676416), clock 30, endpoint 1095198671 + 1162261467 z. -/
def route1702 : Chain :=
  ⟨⟨9106079698, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9106079698 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 7904623 (mod 8388608): B = 9106125778 (mod 9663676416), clock 30, endpoint 365068073 + 387420489 z. -/
def route1703 : Chain :=
  ⟨⟨9106125778, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9106125778 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 7904730 (mod 8388608): B = 9106249042 (mod 9663676416), clock 30, endpoint 3285657110 + 3486784401 z. -/
def route1704 : Chain :=
  ⟨⟨9106249042, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9106249042 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 7904807 (mod 8388608): B = 9106337746 (mod 9663676416), clock 30, endpoint 365076569 + 387420489 z. -/
def route1705 : Chain :=
  ⟨⟨9106337746, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9106337746 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 7904872 (mod 8388608): B = 9106412626 (mod 9663676416), clock 30, endpoint 1095238712 + 1162261467 z. -/
def route1706 : Chain :=
  ⟨⟨9106412626, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9106412626 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 7905111 (mod 8388608): B = 9106687954 (mod 9663676416), clock 30, endpoint 365090609 + 387420489 z. -/
def route1707 : Chain :=
  ⟨⟨9106687954, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9106687954 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 7905343 (mod 8388608): B = 9106955218 (mod 9663676416), clock 30, endpoint 1095303971 + 1162261467 z. -/
def route1708 : Chain :=
  ⟨⟨9106955218, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9106955218 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 7905495 (mod 8388608): B = 9107130322 (mod 9663676416), clock 30, endpoint 1095325031 + 1162261467 z. -/
def route1709 : Chain :=
  ⟨⟨9107130322, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9107130322 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 7907789 (mod 8388608): B = 9109773010 (mod 9663676416), clock 30, endpoint 121738097 + 129140163 z. -/
def route1710 : Chain :=
  ⟨⟨9109773010, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9109773010 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 7907795 (mod 8388608): B = 9109779922 (mod 9663676416), clock 30, endpoint 1095643700 + 1162261467 z. -/
def route1711 : Chain :=
  ⟨⟨9109779922, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9109779922 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 7908319 (mod 8388608): B = 9110383570 (mod 9663676416), clock 30, endpoint 3287148905 + 3486784401 z. -/
def route1712 : Chain :=
  ⟨⟨9110383570, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9110383570 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 7908549 (mod 8388608): B = 9110648530 (mod 9663676416), clock 30, endpoint 121749797 + 129140163 z. -/
def route1713 : Chain :=
  ⟨⟨9110648530, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9110648530 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 7908775 (mod 8388608): B = 9110908882 (mod 9663676416), clock 30, endpoint 3287338445 + 3486784401 z. -/
def route1714 : Chain :=
  ⟨⟨9110908882, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9110908882 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 7908794 (mod 8388608): B = 9110930770 (mod 9663676416), clock 30, endpoint 1095782114 + 1162261467 z. -/
def route1715 : Chain :=
  ⟨⟨9110930770, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9110930770 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 7908815 (mod 8388608): B = 9110954962 (mod 9663676416), clock 30, endpoint 121753892 + 129140163 z. -/
def route1716 : Chain :=
  ⟨⟨9110954962, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9110954962 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 7908896 (mod 8388608): B = 9111048274 (mod 9663676416), clock 30, endpoint 365265416 + 387420489 z. -/
def route1717 : Chain :=
  ⟨⟨9111048274, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9111048274 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 7909352 (mod 8388608): B = 9111573586 (mod 9663676416), clock 30, endpoint 365286476 + 387420489 z. -/
def route1718 : Chain :=
  ⟨⟨9111573586, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9111573586 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 7909499 (mod 8388608): B = 9111742930 (mod 9663676416), clock 30, endpoint 121764422 + 129140163 z. -/
def route1719 : Chain :=
  ⟨⟨9111742930, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9111742930 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 7909618 (mod 8388608): B = 9111880018 (mod 9663676416), clock 30, endpoint 365298761 + 387420489 z. -/
def route1720 : Chain :=
  ⟨⟨9111880018, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9111880018 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 7909718 (mod 8388608): B = 9111995218 (mod 9663676416), clock 30, endpoint 1095910136 + 1162261467 z. -/
def route1721 : Chain :=
  ⟨⟨9111995218, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9111995218 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 7909967 (mod 8388608): B = 9112282066 (mod 9663676416), clock 30, endpoint 365314880 + 387420489 z. -/
def route1722 : Chain :=
  ⟨⟨9112282066, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9112282066 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 7910101 (mod 8388608): B = 9112436434 (mod 9663676416), clock 30, endpoint 1095963203 + 1162261467 z. -/
def route1723 : Chain :=
  ⟨⟨9112436434, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9112436434 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 7910440 (mod 8388608): B = 9112826962 (mod 9663676416), clock 30, endpoint 1096010171 + 1162261467 z. -/
def route1724 : Chain :=
  ⟨⟨9112826962, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9112826962 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 7910456 (mod 8388608): B = 9112845394 (mod 9663676416), clock 30, endpoint 1096012388 + 1162261467 z. -/
def route1725 : Chain :=
  ⟨⟨9112845394, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9112845394 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 7910504 (mod 8388608): B = 9112900690 (mod 9663676416), clock 30, endpoint 1096019039 + 1162261467 z. -/
def route1726 : Chain :=
  ⟨⟨9112900690, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9112900690 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 7910606 (mod 8388608): B = 9113018194 (mod 9663676416), clock 30, endpoint 365344391 + 387420489 z. -/
def route1727 : Chain :=
  ⟨⟨9113018194, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9113018194 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 7910840 (mod 8388608): B = 9113287762 (mod 9663676416), clock 30, endpoint 3288196775 + 3486784401 z. -/
def route1728 : Chain :=
  ⟨⟨9113287762, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9113287762 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 7911298 (mod 8388608): B = 9113815378 (mod 9663676416), clock 30, endpoint 365376350 + 387420489 z. -/
def route1729 : Chain :=
  ⟨⟨9113815378, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9113815378 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 7911336 (mod 8388608): B = 9113859154 (mod 9663676416), clock 30, endpoint 365378105 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨9113859154, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9113859154 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 7911374 (mod 8388608): B = 9113902930 (mod 9663676416), clock 30, endpoint 365379860 + 387420489 z. -/
def route1731 : Chain :=
  ⟨⟨9113902930, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9113902930 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 7911551 (mod 8388608): B = 9114106834 (mod 9663676416), clock 30, endpoint 121796012 + 129140163 z. -/
def route1732 : Chain :=
  ⟨⟨9114106834, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9114106834 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 7911860 (mod 8388608): B = 9114462802 (mod 9663676416), clock 30, endpoint 365402306 + 387420489 z. -/
def route1733 : Chain :=
  ⟨⟨9114462802, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9114462802 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 7911966 (mod 8388608): B = 9114584914 (mod 9663676416), clock 30, endpoint 1096221602 + 1162261467 z. -/
def route1734 : Chain :=
  ⟨⟨9114584914, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9114584914 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 7911974 (mod 8388608): B = 9114594130 (mod 9663676416), clock 30, endpoint 365407571 + 387420489 z. -/
def route1735 : Chain :=
  ⟨⟨9114594130, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9114594130 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 7911982 (mod 8388608): B = 9114603346 (mod 9663676416), clock 30, endpoint 365407940 + 387420489 z. -/
def route1736 : Chain :=
  ⟨⟨9114603346, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9114603346 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 7912286 (mod 8388608): B = 9114953554 (mod 9663676416), clock 30, endpoint 365421980 + 387420489 z. -/
def route1737 : Chain :=
  ⟨⟨9114953554, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9114953554 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 7912325 (mod 8388608): B = 9114998482 (mod 9663676416), clock 30, endpoint 121807928 + 129140163 z. -/
def route1738 : Chain :=
  ⟨⟨9114998482, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9114998482 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 7913342 (mod 8388608): B = 9116170066 (mod 9663676416), clock 30, endpoint 365470751 + 387420489 z. -/
def route1739 : Chain :=
  ⟨⟨9116170066, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9116170066 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 7913351 (mod 8388608): B = 9116180434 (mod 9663676416), clock 30, endpoint 121823723 + 129140163 z. -/
def route1740 : Chain :=
  ⟨⟨9116180434, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9116180434 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 7913490 (mod 8388608): B = 9116340562 (mod 9663676416), clock 30, endpoint 3289298267 + 3486784401 z. -/
def route1741 : Chain :=
  ⟨⟨9116340562, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9116340562 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 7913605 (mod 8388608): B = 9116473042 (mod 9663676416), clock 30, endpoint 1096448690 + 1162261467 z. -/
def route1742 : Chain :=
  ⟨⟨9116473042, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9116473042 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 7913791 (mod 8388608): B = 9116687314 (mod 9663676416), clock 30, endpoint 365491487 + 387420489 z. -/
def route1743 : Chain :=
  ⟨⟨9116687314, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9116687314 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 7913894 (mod 8388608): B = 9116805970 (mod 9663676416), clock 30, endpoint 1096488731 + 1162261467 z. -/
def route1744 : Chain :=
  ⟨⟨9116805970, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9116805970 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 7914355 (mod 8388608): B = 9117337042 (mod 9663676416), clock 30, endpoint 1096552604 + 1162261467 z. -/
def route1745 : Chain :=
  ⟨⟨9117337042, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9117337042 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 7914743 (mod 8388608): B = 9117784018 (mod 9663676416), clock 30, endpoint 121845152 + 129140163 z. -/
def route1746 : Chain :=
  ⟨⟨9117784018, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9117784018 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 7914910 (mod 8388608): B = 9117976402 (mod 9663676416), clock 30, endpoint 1096629500 + 1162261467 z. -/
def route1747 : Chain :=
  ⟨⟨9117976402, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9117976402 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 7914962 (mod 8388608): B = 9118036306 (mod 9663676416), clock 30, endpoint 29609191028 + 31381059609 z. -/
def route1748 : Chain :=
  ⟨⟨9118036306, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9118036306 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 7915214 (mod 8388608): B = 9118326610 (mod 9663676416), clock 30, endpoint 1096671620 + 1162261467 z. -/
def route1749 : Chain :=
  ⟨⟨9118326610, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9118326610 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 7915518 (mod 8388608): B = 9118676818 (mod 9663676416), clock 30, endpoint 1096713740 + 1162261467 z. -/
def route1750 : Chain :=
  ⟨⟨9118676818, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9118676818 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 7915540 (mod 8388608): B = 9118702162 (mod 9663676416), clock 30, endpoint 1096716788 + 1162261467 z. -/
def route1751 : Chain :=
  ⟨⟨9118702162, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9118702162 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 7915950 (mod 8388608): B = 9119174482 (mod 9663676416), clock 30, endpoint 3290320784 + 3486784401 z. -/
def route1752 : Chain :=
  ⟨⟨9119174482, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9119174482 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 7916101 (mod 8388608): B = 9119348434 (mod 9663676416), clock 30, endpoint 121866059 + 129140163 z. -/
def route1753 : Chain :=
  ⟨⟨9119348434, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9119348434 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 7916178 (mod 8388608): B = 9119437138 (mod 9663676416), clock 30, endpoint 3290415554 + 3486784401 z. -/
def route1754 : Chain :=
  ⟨⟨9119437138, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9119437138 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 7916596 (mod 8388608): B = 9119918674 (mod 9663676416), clock 30, endpoint 3290589299 + 3486784401 z. -/
def route1755 : Chain :=
  ⟨⟨9119918674, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9119918674 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 7916738 (mod 8388608): B = 9120082258 (mod 9663676416), clock 30, endpoint 3290648321 + 3486784401 z. -/
def route1756 : Chain :=
  ⟨⟨9120082258, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9120082258 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 7916750 (mod 8388608): B = 9120096082 (mod 9663676416), clock 30, endpoint 121876049 + 129140163 z. -/
def route1757 : Chain :=
  ⟨⟨9120096082, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9120096082 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 7917470 (mod 8388608): B = 9120925522 (mod 9663676416), clock 30, endpoint 3290952584 + 3486784401 z. -/
def route1758 : Chain :=
  ⟨⟨9120925522, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9120925522 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 7917477 (mod 8388608): B = 9120933586 (mod 9663676416), clock 30, endpoint 365661722 + 387420489 z. -/
def route1759 : Chain :=
  ⟨⟨9120933586, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9120933586 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 7918283 (mod 8388608): B = 9121862098 (mod 9663676416), clock 30, endpoint 365698946 + 387420489 z. -/
def route1760 : Chain :=
  ⟨⟨9121862098, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9121862098 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 7918787 (mod 8388608): B = 9122442706 (mod 9663676416), clock 30, endpoint 40635803 + 43046721 z. -/
def route1761 : Chain :=
  ⟨⟨9122442706, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9122442706 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 7918810 (mod 8388608): B = 9122469202 (mod 9663676416), clock 30, endpoint 9874528685 + 10460353203 z. -/
def route1762 : Chain :=
  ⟨⟨9122469202, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9122469202 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 7919081 (mod 8388608): B = 9122781394 (mod 9663676416), clock 30, endpoint 365735801 + 387420489 z. -/
def route1763 : Chain :=
  ⟨⟨9122781394, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9122781394 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 7919347 (mod 8388608): B = 9123087826 (mod 9663676416), clock 30, endpoint 365748086 + 387420489 z. -/
def route1764 : Chain :=
  ⟨⟨9123087826, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9123087826 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 7919526 (mod 8388608): B = 9123294034 (mod 9663676416), clock 30, endpoint 1097269058 + 1162261467 z. -/
def route1765 : Chain :=
  ⟨⟨9123294034, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9123294034 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 7919602 (mod 8388608): B = 9123381586 (mod 9663676416), clock 30, endpoint 1097279588 + 1162261467 z. -/
def route1766 : Chain :=
  ⟨⟨9123381586, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9123381586 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 7919640 (mod 8388608): B = 9123425362 (mod 9663676416), clock 30, endpoint 1097284853 + 1162261467 z. -/
def route1767 : Chain :=
  ⟨⟨9123425362, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9123425362 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 7919719 (mod 8388608): B = 9123516370 (mod 9663676416), clock 30, endpoint 365765267 + 387420489 z. -/
def route1768 : Chain :=
  ⟨⟨9123516370, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9123516370 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 7920020 (mod 8388608): B = 9123863122 (mod 9663676416), clock 30, endpoint 1097337503 + 1162261467 z. -/
def route1769 : Chain :=
  ⟨⟨9123863122, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9123863122 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 7920403 (mod 8388608): B = 9124304338 (mod 9663676416), clock 30, endpoint 365796857 + 387420489 z. -/
def route1770 : Chain :=
  ⟨⟨9124304338, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9124304338 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 7920405 (mod 8388608): B = 9124306642 (mod 9663676416), clock 30, endpoint 121932317 + 129140163 z. -/
def route1771 : Chain :=
  ⟨⟨9124306642, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9124306642 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 7920632 (mod 8388608): B = 9124568146 (mod 9663676416), clock 30, endpoint 3292266890 + 3486784401 z. -/
def route1772 : Chain :=
  ⟨⟨9124568146, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9124568146 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 7920670 (mod 8388608): B = 9124611922 (mod 9663676416), clock 30, endpoint 3292282685 + 3486784401 z. -/
def route1773 : Chain :=
  ⟨⟨9124611922, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9124611922 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 7920778 (mod 8388608): B = 9124736338 (mod 9663676416), clock 30, endpoint 121938059 + 129140163 z. -/
def route1774 : Chain :=
  ⟨⟨9124736338, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9124736338 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 7920985 (mod 8388608): B = 9124974802 (mod 9663676416), clock 30, endpoint 1097471207 + 1162261467 z. -/
def route1775 : Chain :=
  ⟨⟨9124974802, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9124974802 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 7921095 (mod 8388608): B = 9125101522 (mod 9663676416), clock 30, endpoint 365828816 + 387420489 z. -/
def route1776 : Chain :=
  ⟨⟨9125101522, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9125101522 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 7921171 (mod 8388608): B = 9125189074 (mod 9663676416), clock 30, endpoint 365832326 + 387420489 z. -/
def route1777 : Chain :=
  ⟨⟨9125189074, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9125189074 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 7921198 (mod 8388608): B = 9125220178 (mod 9663676416), clock 30, endpoint 1097500718 + 1162261467 z. -/
def route1778 : Chain :=
  ⟨⟨9125220178, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9125220178 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 7921317 (mod 8388608): B = 9125357266 (mod 9663676416), clock 30, endpoint 121946357 + 129140163 z. -/
def route1779 : Chain :=
  ⟨⟨9125357266, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9125357266 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 7921416 (mod 8388608): B = 9125471314 (mod 9663676416), clock 30, endpoint 1097530922 + 1162261467 z. -/
def route1780 : Chain :=
  ⟨⟨9125471314, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9125471314 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 7923033 (mod 8388608): B = 9127334098 (mod 9663676416), clock 30, endpoint 365918321 + 387420489 z. -/
def route1781 : Chain :=
  ⟨⟨9127334098, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9127334098 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 7923367 (mod 8388608): B = 9127718866 (mod 9663676416), clock 30, endpoint 9880211135 + 10460353203 z. -/
def route1782 : Chain :=
  ⟨⟨9127718866, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9127718866 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 7923448 (mod 8388608): B = 9127812178 (mod 9663676416), clock 30, endpoint 9880312142 + 10460353203 z. -/
def route1783 : Chain :=
  ⟨⟨9127812178, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9127812178 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 7923881 (mod 8388608): B = 9128310994 (mod 9663676416), clock 30, endpoint 1097872454 + 1162261467 z. -/
def route1784 : Chain :=
  ⟨⟨9128310994, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9128310994 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 7924252 (mod 8388608): B = 9128738386 (mod 9663676416), clock 30, endpoint 40663847 + 43046721 z. -/
def route1785 : Chain :=
  ⟨⟨9128738386, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9128738386 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 7924659 (mod 8388608): B = 9129207250 (mod 9663676416), clock 30, endpoint 365993417 + 387420489 z. -/
def route1786 : Chain :=
  ⟨⟨9129207250, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9129207250 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 7924709 (mod 8388608): B = 9129264850 (mod 9663676416), clock 30, endpoint 1097987177 + 1162261467 z. -/
def route1787 : Chain :=
  ⟨⟨9129264850, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9129264850 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 7924849 (mod 8388608): B = 9129426130 (mod 9663676416), clock 30, endpoint 1098006572 + 1162261467 z. -/
def route1788 : Chain :=
  ⟨⟨9129426130, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9129426130 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 7925421 (mod 8388608): B = 9130085074 (mod 9663676416), clock 30, endpoint 122009537 + 129140163 z. -/
def route1789 : Chain :=
  ⟨⟨9130085074, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9130085074 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 7925514 (mod 8388608): B = 9130192210 (mod 9663676416), clock 30, endpoint 1098098714 + 1162261467 z. -/
def route1790 : Chain :=
  ⟨⟨9130192210, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9130192210 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 7925609 (mod 8388608): B = 9130301650 (mod 9663676416), clock 30, endpoint 1098111872 + 1162261467 z. -/
def route1791 : Chain :=
  ⟨⟨9130301650, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9130301650 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 7925673 (mod 8388608): B = 9130375378 (mod 9663676416), clock 30, endpoint 122013416 + 129140163 z. -/
def route1792 : Chain :=
  ⟨⟨9130375378, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9130375378 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 7925901 (mod 8388608): B = 9130638034 (mod 9663676416), clock 30, endpoint 122016926 + 129140163 z. -/
def route1793 : Chain :=
  ⟨⟨9130638034, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9130638034 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 7926222 (mod 8388608): B = 9131007826 (mod 9663676416), clock 30, endpoint 1098196805 + 1162261467 z. -/
def route1794 : Chain :=
  ⟨⟨9131007826, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9131007826 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 7926440 (mod 8388608): B = 9131258962 (mod 9663676416), clock 30, endpoint 122025224 + 129140163 z. -/
def route1795 : Chain :=
  ⟨⟨9131258962, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9131258962 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23Q
